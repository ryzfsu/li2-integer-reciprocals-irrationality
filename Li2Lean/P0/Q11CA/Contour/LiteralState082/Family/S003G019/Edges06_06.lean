/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S003G019.Coordinates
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
def q11EdgeS003G019082P06U : Rat := ((1732085671872523299681 : Rat) / 1272530280062142845000)
def q11EdgeS003G019082P06LogArgument : Rat := ((3147809576798444568574119850388220134701761 : Rat) / 1619333313675035703899554933184694025000000)
def q11EdgeS003G019082P06AtanArgument : Rat := ((577361890624174433227 : Rat) / 128101002725000000000)
theorem q11EdgeS003G019082P06U_exact : q11EdgeS003G019082X - pinnedEdge 6 = q11EdgeS003G019082P06U := by
  have hBridge1 : q11EdgeS003G019082X = N3.frac (3004615951934666144681) (1272530280062142845000) := rfl
  have hBridge2 : pinnedEdge 6 = N3.frac (32) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1272530280062142845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1272530280062142845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((3004615951934666144681 : Int) * 32 - (32 : Int) * 1272530280062142845000) * (1272530280062142845000 : Int) = (1732085671872523299681 : Int) * 1272530280062142845000 * 32 := rfl
  have hBridge7 : (q11EdgeS003G019082X - pinnedEdge 6) = N3.frac (1732085671872523299681) (1272530280062142845000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS003G019082P06U = N3.frac (1732085671872523299681) (1272530280062142845000) := rfl
  have hInt9 : (1272530280062142845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1272530280062142845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1732085671872523299681 : Int) * 1272530280062142845000 = (1732085671872523299681 : Int) * 1272530280062142845000 := rfl
  have hBridge12 : (q11EdgeS003G019082X - pinnedEdge 6) = q11EdgeS003G019082P06U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS003G019082P06LogArgument_exact : q11EdgeS003G019082P06U ^ 2 + q11EdgeS003G019082Y ^ 2 = q11EdgeS003G019082P06LogArgument := by
  have hBridge1 : q11EdgeS003G019082P06U = N3.frac (1732085671872523299681) (1272530280062142845000) := rfl
  have hInt2 : (1272530280062142845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1272530280062142845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1619333313675035703899554933184694025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1732085671872523299681 : Int) * (1732085671872523299681 : Int) * (1619333313675035703899554933184694025000000 : Int) = (3000120774706090451743494850388220134701761 : Int) * 1272530280062142845000 * 1272530280062142845000 := rfl
  have hBridge6 : (q11EdgeS003G019082P06U * q11EdgeS003G019082P06U) = N3.frac (3000120774706090451743494850388220134701761) (1619333313675035703899554933184694025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G019082P06U ^ 2) = (q11EdgeS003G019082P06U * q11EdgeS003G019082P06U) := pow_two q11EdgeS003G019082P06U
  have hBridge8 : (q11EdgeS003G019082P06U ^ 2) = N3.frac (3000120774706090451743494850388220134701761) (1619333313675035703899554933184694025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G019082Y = N3.frac (76860601635000000) (254506056012428569) := rfl
  have hInt10 : (254506056012428569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (254506056012428569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (64773332547001428155982197327387761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (76860601635000000 : Int) * (76860601635000000 : Int) * (64773332547001428155982197327387761 : Int) = (5907552083694164673225000000000000 : Int) * 254506056012428569 * 254506056012428569 := rfl
  have hBridge14 : (q11EdgeS003G019082Y * q11EdgeS003G019082Y) = N3.frac (5907552083694164673225000000000000) (64773332547001428155982197327387761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS003G019082Y ^ 2) = (q11EdgeS003G019082Y * q11EdgeS003G019082Y) := pow_two q11EdgeS003G019082Y
  have hBridge16 : (q11EdgeS003G019082Y ^ 2) = N3.frac (5907552083694164673225000000000000) (64773332547001428155982197327387761) := hBridge15.trans hBridge14
  have hInt17 : (1619333313675035703899554933184694025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (64773332547001428155982197327387761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1619333313675035703899554933184694025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((3000120774706090451743494850388220134701761 : Int) * 64773332547001428155982197327387761 + (5907552083694164673225000000000000 : Int) * 1619333313675035703899554933184694025000000) * (1619333313675035703899554933184694025000000 : Int) = (3147809576798444568574119850388220134701761 : Int) * 1619333313675035703899554933184694025000000 * 64773332547001428155982197327387761 := rfl
  have hBridge21 : ((q11EdgeS003G019082P06U ^ 2) + (q11EdgeS003G019082Y ^ 2)) = N3.frac (3147809576798444568574119850388220134701761) (1619333313675035703899554933184694025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS003G019082P06LogArgument = N3.frac (3147809576798444568574119850388220134701761) (1619333313675035703899554933184694025000000) := rfl
  have hInt23 : (1619333313675035703899554933184694025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1619333313675035703899554933184694025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3147809576798444568574119850388220134701761 : Int) * 1619333313675035703899554933184694025000000 = (3147809576798444568574119850388220134701761 : Int) * 1619333313675035703899554933184694025000000 := rfl
  have hBridge26 : ((q11EdgeS003G019082P06U ^ 2) + (q11EdgeS003G019082Y ^ 2)) = q11EdgeS003G019082P06LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS003G019082P06AtanArgument_exact : q11EdgeS003G019082P06U / q11EdgeS003G019082Y = q11EdgeS003G019082P06AtanArgument := by
  have hBridge1 : q11EdgeS003G019082P06U = N3.frac (1732085671872523299681) (1272530280062142845000) := rfl
  have hBridge2 : q11EdgeS003G019082Y = N3.frac (76860601635000000) (254506056012428569) := rfl
  have hInt3 : (1272530280062142845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (254506056012428569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (128101002725000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (76860601635000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1732085671872523299681 : Int) * 254506056012428569 * (128101002725000000000 : Int) = (577361890624174433227 : Int) * 1272530280062142845000 * (76860601635000000 : Int) := rfl
  have hBridge8 : (q11EdgeS003G019082P06U / q11EdgeS003G019082Y) = N3.frac (577361890624174433227) (128101002725000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS003G019082P06AtanArgument = N3.frac (577361890624174433227) (128101002725000000000) := rfl
  have hInt10 : (128101002725000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (128101002725000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (577361890624174433227 : Int) * 128101002725000000000 = (577361890624174433227 : Int) * 128101002725000000000 := rfl
  have hBridge13 : (q11EdgeS003G019082P06U / q11EdgeS003G019082Y) = q11EdgeS003G019082P06AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS003G019082P06LogK : Int := 1
def q11EdgeS003G019082P06LogDown : Rat := ((267166524835 : Rat) / 274877906944)
def q11EdgeS003G019082P06LogUp : Rat := ((1068666099341 : Rat) / 1099511627776)
def q11EdgeS003G019082P06LogY : Rat := ((-7711382109 : Rat) / 542044431779)
theorem q11EdgeS003G019082P06LogK_exact : logRed q11EdgeS003G019082P06LogArgument = q11EdgeS003G019082P06LogK := by
  have hBridge1 : q11EdgeS003G019082P06LogArgument = N3.frac (3147809576798444568574119850388220134701761) (1619333313675035703899554933184694025000000) := rfl
  have hInt2 : (1619333313675035703899554933184694025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (614978722998236908546217866917020654779841 : Int) * 3147809576798444568574119850388220134701761 + (-1195452410836776834330084385497562397372546 : Int) * 1619333313675035703899554933184694025000000 = 1 := rfl
  have hBridge4 : q11EdgeS003G019082P06LogArgument.num = (3147809576798444568574119850388220134701761 : Int) ∧ q11EdgeS003G019082P06LogArgument.den = (1619333313675035703899554933184694025000000 : Nat) := N3.canonical hInt2 (614978722998236908546217866917020654779841) (-1195452410836776834330084385497562397372546) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 141 ≤ 3147809576798444568574119850388220134701761 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (3147809576798444568574119850388220134701761 : Nat) < 2 ^ (141 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 3147809576798444568574119850388220134701761 = 141 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 140 ≤ 1619333313675035703899554933184694025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (1619333313675035703899554933184694025000000 : Nat) < 2 ^ (140 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 1619333313675035703899554933184694025000000 = 140 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (1619333313675035703899554933184694025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (3238666627350071407799109866369388050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3147809576798444568574119850388220134701761 : Int) * 1 * (3238666627350071407799109866369388050000000 : Int) = (3147809576798444568574119850388220134701761 : Int) * 1619333313675035703899554933184694025000000 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS003G019082P06LogArgument / pow2z (1 : Int)) = N3.frac (3147809576798444568574119850388220134701761) (3238666627350071407799109866369388050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (3238666627350071407799109866369388050000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3238666627350071407799109866369388049999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (3147809576798444568574119850388220134701761 : Int) * 3 ≤ (4 : Int) * 3238666627350071407799109866369388050000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3511237779004951925474079914312891795894717 rfl
  have hBridge42 : (q11EdgeS003G019082P06LogArgument / pow2z (1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (3238666627350071407799109866369388050000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3238666627350071407799109866369388049999999 rfl
  have hInt45 : (2 : Int) * 3238666627350071407799109866369388050000000 ≤ (3147809576798444568574119850388220134701761 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2966095475695190890124139818425884304105283 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS003G019082P06LogArgument / pow2z (1 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (141 : Int) - 140 = 1 := rfl
  have he : (Nat.log2 q11EdgeS003G019082P06LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS003G019082P06LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 3147809576798444568574119850388220134701761 : Int) - (Nat.log2 1619333313675035703899554933184694025000000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS003G019082P06LogArgument (1) he hBridge42 hBridge46
theorem q11EdgeS003G019082P06LogDown_exact : rdn (q11EdgeS003G019082P06LogArgument / pow2z q11EdgeS003G019082P06LogK) = q11EdgeS003G019082P06LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G019082P06LogK = pow2z (1 : Int) := by simp only [q11EdgeS003G019082P06LogK]
  have hBridge8 : pow2z q11EdgeS003G019082P06LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G019082P06LogArgument = N3.frac (3147809576798444568574119850388220134701761) (1619333313675035703899554933184694025000000) := rfl
  have hInt10 : (1619333313675035703899554933184694025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3238666627350071407799109866369388050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3147809576798444568574119850388220134701761 : Int) * 1 * (3238666627350071407799109866369388050000000 : Int) = (3147809576798444568574119850388220134701761 : Int) * 1619333313675035703899554933184694025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS003G019082P06LogArgument / pow2z q11EdgeS003G019082P06LogK) = N3.frac (3147809576798444568574119850388220134701761) (3238666627350071407799109866369388050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (3238666627350071407799109866369388050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1068666099340 : Int) * 3238666627350071407799109866369388050000000 ≤ (3147809576798444568574119850388220134701761 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1705298214699376789782930865042334403713536 rfl
  have hInt18 : (3147809576798444568574119850388220134701761 : Int) * 1099511627776 < ((1068666099340 : Int)+1) * 3238666627350071407799109866369388050000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1533368412650694618016179001327053646286463 rfl
  have hBridge19 : (rdn (q11EdgeS003G019082P06LogArgument / pow2z q11EdgeS003G019082P06LogK)) = N3.frac (1068666099340) 1099511627776 := root129_rdn_cert (1068666099340 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G019082P06LogDown = N3.frac (267166524835) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1068666099340 : Int) * 274877906944 = (267166524835 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS003G019082P06LogArgument / pow2z q11EdgeS003G019082P06LogK)) = q11EdgeS003G019082P06LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G019082P06LogUp_exact : rup (q11EdgeS003G019082P06LogArgument / pow2z q11EdgeS003G019082P06LogK) = q11EdgeS003G019082P06LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G019082P06LogK = pow2z (1 : Int) := by simp only [q11EdgeS003G019082P06LogK]
  have hBridge8 : pow2z q11EdgeS003G019082P06LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G019082P06LogArgument = N3.frac (3147809576798444568574119850388220134701761) (1619333313675035703899554933184694025000000) := rfl
  have hInt10 : (1619333313675035703899554933184694025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3238666627350071407799109866369388050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3147809576798444568574119850388220134701761 : Int) * 1 * (3238666627350071407799109866369388050000000 : Int) = (3147809576798444568574119850388220134701761 : Int) * 1619333313675035703899554933184694025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS003G019082P06LogArgument / pow2z q11EdgeS003G019082P06LogK) = N3.frac (3147809576798444568574119850388220134701761) (3238666627350071407799109866369388050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (3238666627350071407799109866369388050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1068666099341 : Int)-1) * 3238666627350071407799109866369388050000000 < (3147809576798444568574119850388220134701761 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1705298214699376789782930865042334403713535 rfl
  have hInt18 : (3147809576798444568574119850388220134701761 : Int) * 1099511627776 ≤ (1068666099341 : Int) * 3238666627350071407799109866369388050000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1533368412650694618016179001327053646286464 rfl
  have hBridge19 : (rup (q11EdgeS003G019082P06LogArgument / pow2z q11EdgeS003G019082P06LogK)) = N3.frac (1068666099341) 1099511627776 := root129_rup_cert (1068666099341 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G019082P06LogUp = N3.frac (1068666099341) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1068666099341 : Int) * 1099511627776 = (1068666099341 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS003G019082P06LogArgument / pow2z q11EdgeS003G019082P06LogK)) = q11EdgeS003G019082P06LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G019082P06LogY_exact : logCoordinate q11EdgeS003G019082P06LogDown = q11EdgeS003G019082P06LogY := by
  have hBridge1 : q11EdgeS003G019082P06LogDown = N3.frac (267166524835) (274877906944) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((267166524835 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (-7711382109 : Int) * 274877906944 * 1 := rfl
  have hBridge7 : (q11EdgeS003G019082P06LogDown - (1 : Rat)) = N3.frac (-7711382109) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((267166524835 : Int) * 1 + (1 : Int) * 274877906944) * (274877906944 : Int) = (542044431779 : Int) * 274877906944 * 1 := rfl
  have hBridge13 : (q11EdgeS003G019082P06LogDown + (1 : Rat)) = N3.frac (542044431779) (274877906944) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (542044431779 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (542044431779 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-7711382109 : Int) * 274877906944 * (542044431779 : Int) = (-7711382109 : Int) * 274877906944 * (542044431779 : Int) := rfl
  have hBridge19 : ((q11EdgeS003G019082P06LogDown - (1 : Rat)) / (q11EdgeS003G019082P06LogDown + (1 : Rat))) = N3.frac (-7711382109) (542044431779) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS003G019082P06LogDown = ((q11EdgeS003G019082P06LogDown - (1 : Rat)) / (q11EdgeS003G019082P06LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS003G019082P06LogDown = N3.frac (-7711382109) (542044431779) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS003G019082P06LogY = N3.frac (-7711382109) (542044431779) := rfl
  have hInt23 : (542044431779 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (542044431779 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-7711382109 : Int) * 542044431779 = (-7711382109 : Int) * 542044431779 := rfl
  have hBridge26 : logCoordinate q11EdgeS003G019082P06LogDown = q11EdgeS003G019082P06LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS003G019082P06LogH0 : Rat := ((843021994905497552226864384499381519286598046309613077547885477189585803262264596898593582597429726730008477778072289772 : Rat) / 842965118025562584754598075775944495135698377496475176654087096698063416547170513143577528951379236152838603639337777385)
def q11EdgeS003G019082P06LogH1 : Rat := ((2869409766758464692300416984109854847228316401635839219541433954167839893046556934293540616194881 : Rat) / 8607183930845130453642894466732556398692876936583454415333755350747546386528040517557489861049955)
def q11EdgeS003G019082P06LogH2 : Rat := ((1953272516653438002646787236665556157435050116244470934206694654787538272 : Rat) / 9764950679614937651161051244108326237941416521056587026524642304955698585)
def q11EdgeS003G019082P06LogH3 : Rat := ((949730982460624933927155219243977985208867763431 : Rat) / 6647070345523532695021155603035646464829645916637)
def q11EdgeS003G019082P06LogH4 : Rat := ((3232469014975087883744180 : Rat) / 29087404436239279525379259)
def q11EdgeS003G019082P06LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G019082P06LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G019082P06LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G019082P06LogP1 : Rat := ((59465414031005287881 : Rat) / 293812166022618985104841)
def q11EdgeS003G019082P06LogP2 : Rat := ((3536135465878880561027023344583685470161 : Rat) / 86325588902903022013261761078385019023761635281)
def q11EdgeS003G019082P06LogP3 : Rat := ((210277759548209404523812952845991161948233141752298640418841 : Rat) / 25363508258740097795223509724956691527120562392354771497466603389495321)
def q11EdgeS003G019082P06LogP4 : Rat := ((12504254033046447668465939184881747008379364575807785483478613604845067621365921 : Rat) / 7452107299433013379777397806694854024842317694011648844444809827487053148509125989227263948961)
def q11EdgeS003G019082P06LogP5 : Rat := ((743570643223974687866422215933003316966837432494357066131019755194491536087504235759656287047703401 : Rat) / 2189519787079383337024930066950505182170645136354480978322304147267697185836806527645655919354231782215165204258020201)
def q11EdgeS003G019082P06LogP6 : Rat := ((44216736160614571392517250927608976985302925045458681925920912728217912086842734828012534843529558395198629527907783281 : Rat) / 643307551191177147646305908475859408615214994736773403630152794291502754923591171145186626113223970918610757320346440934419596235731080893041)
theorem q11EdgeS003G019082P06LogH6_exact : hsum (q11EdgeS003G019082P06LogY ^ 2) 6 0 = q11EdgeS003G019082P06LogH6 := by
  have hBridge1 : q11EdgeS003G019082P06LogY = N3.frac (-7711382109) (542044431779) := rfl
  have hInt2 : (542044431779 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (542044431779 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (293812166022618985104841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-7711382109 : Int) * (-7711382109 : Int) * (293812166022618985104841 : Int) = (59465414031005287881 : Int) * 542044431779 * 542044431779 := rfl
  have hBridge6 : (q11EdgeS003G019082P06LogY * q11EdgeS003G019082P06LogY) = N3.frac (59465414031005287881) (293812166022618985104841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G019082P06LogY ^ 2) = (q11EdgeS003G019082P06LogY * q11EdgeS003G019082P06LogY) := pow_two q11EdgeS003G019082P06LogY
  have hBridge8 : (q11EdgeS003G019082P06LogY ^ 2) = N3.frac (59465414031005287881) (293812166022618985104841) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G019082P06LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS003G019082P06LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS003G019082P06LogH5_exact : hsum (q11EdgeS003G019082P06LogY ^ 2) 5 1 = q11EdgeS003G019082P06LogH5 := by
  have hBridge1 : q11EdgeS003G019082P06LogY = N3.frac (-7711382109) (542044431779) := rfl
  have hInt2 : (542044431779 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (542044431779 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (293812166022618985104841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-7711382109 : Int) * (-7711382109 : Int) * (293812166022618985104841 : Int) = (59465414031005287881 : Int) * 542044431779 * 542044431779 := rfl
  have hBridge6 : (q11EdgeS003G019082P06LogY * q11EdgeS003G019082P06LogY) = N3.frac (59465414031005287881) (293812166022618985104841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G019082P06LogY ^ 2) = (q11EdgeS003G019082P06LogY * q11EdgeS003G019082P06LogY) := pow_two q11EdgeS003G019082P06LogY
  have hBridge8 : (q11EdgeS003G019082P06LogY ^ 2) = N3.frac (59465414031005287881) (293812166022618985104841) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G019082P06LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G019082P06LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (293812166022618985104841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (59465414031005287881 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 293812166022618985104841 * 1 := rfl
  have hBridge23 : ((q11EdgeS003G019082P06LogY ^ 2) * q11EdgeS003G019082P06LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G019082P06LogY ^ 2) * q11EdgeS003G019082P06LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G019082P06LogY ^ 2) * q11EdgeS003G019082P06LogH6)) = q11EdgeS003G019082P06LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G019082P06LogY ^ 2) 5 0 q11EdgeS003G019082P06LogH6 q11EdgeS003G019082P06LogH5 q11EdgeS003G019082P06LogH6_exact hBridge32
theorem q11EdgeS003G019082P06LogH4_exact : hsum (q11EdgeS003G019082P06LogY ^ 2) 4 2 = q11EdgeS003G019082P06LogH4 := by
  have hBridge1 : q11EdgeS003G019082P06LogY = N3.frac (-7711382109) (542044431779) := rfl
  have hInt2 : (542044431779 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (542044431779 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (293812166022618985104841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-7711382109 : Int) * (-7711382109 : Int) * (293812166022618985104841 : Int) = (59465414031005287881 : Int) * 542044431779 * 542044431779 := rfl
  have hBridge6 : (q11EdgeS003G019082P06LogY * q11EdgeS003G019082P06LogY) = N3.frac (59465414031005287881) (293812166022618985104841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G019082P06LogY ^ 2) = (q11EdgeS003G019082P06LogY * q11EdgeS003G019082P06LogY) := pow_two q11EdgeS003G019082P06LogY
  have hBridge8 : (q11EdgeS003G019082P06LogY ^ 2) = N3.frac (59465414031005287881) (293812166022618985104841) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G019082P06LogH4 = N3.frac (3232469014975087883744180) (29087404436239279525379259) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G019082P06LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (293812166022618985104841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3231933826248808836153251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (59465414031005287881 : Int) * (1 : Int) * (3231933826248808836153251 : Int) = (59465414031005287881 : Int) * 293812166022618985104841 * 11 := rfl
  have hBridge23 : ((q11EdgeS003G019082P06LogY ^ 2) * q11EdgeS003G019082P06LogH5) = N3.frac (59465414031005287881) (3231933826248808836153251) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3231933826248808836153251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (29087404436239279525379259 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3231933826248808836153251 + (59465414031005287881 : Int) * 9) * (29087404436239279525379259 : Int) = (3232469014975087883744180 : Int) * 9 * 3231933826248808836153251 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G019082P06LogY ^ 2) * q11EdgeS003G019082P06LogH5)) = N3.frac (3232469014975087883744180) (29087404436239279525379259) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (29087404436239279525379259 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (29087404436239279525379259 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3232469014975087883744180 : Int) * 29087404436239279525379259 = (3232469014975087883744180 : Int) * 29087404436239279525379259 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G019082P06LogY ^ 2) * q11EdgeS003G019082P06LogH5)) = q11EdgeS003G019082P06LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G019082P06LogY ^ 2) 4 1 q11EdgeS003G019082P06LogH5 q11EdgeS003G019082P06LogH4 q11EdgeS003G019082P06LogH5_exact hBridge32
theorem q11EdgeS003G019082P06LogH3_exact : hsum (q11EdgeS003G019082P06LogY ^ 2) 3 3 = q11EdgeS003G019082P06LogH3 := by
  have hBridge1 : q11EdgeS003G019082P06LogY = N3.frac (-7711382109) (542044431779) := rfl
  have hInt2 : (542044431779 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (542044431779 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (293812166022618985104841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-7711382109 : Int) * (-7711382109 : Int) * (293812166022618985104841 : Int) = (59465414031005287881 : Int) * 542044431779 * 542044431779 := rfl
  have hBridge6 : (q11EdgeS003G019082P06LogY * q11EdgeS003G019082P06LogY) = N3.frac (59465414031005287881) (293812166022618985104841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G019082P06LogY ^ 2) = (q11EdgeS003G019082P06LogY * q11EdgeS003G019082P06LogY) := pow_two q11EdgeS003G019082P06LogY
  have hBridge8 : (q11EdgeS003G019082P06LogY ^ 2) = N3.frac (59465414031005287881) (293812166022618985104841) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G019082P06LogH3 = N3.frac (949730982460624933927155219243977985208867763431) (6647070345523532695021155603035646464829645916637) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G019082P06LogH4 = N3.frac (3232469014975087883744180) (29087404436239279525379259) := rfl
  have hInt19 : (293812166022618985104841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (29087404436239279525379259 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (949581477931933242145879371862235209261377988091 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (59465414031005287881 : Int) * (3232469014975087883744180 : Int) * (949581477931933242145879371862235209261377988091 : Int) = (21357789813098825896549625963253706784253620 : Int) * 293812166022618985104841 * 29087404436239279525379259 := rfl
  have hBridge23 : ((q11EdgeS003G019082P06LogY ^ 2) * q11EdgeS003G019082P06LogH4) = N3.frac (21357789813098825896549625963253706784253620) (949581477931933242145879371862235209261377988091) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (949581477931933242145879371862235209261377988091 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (6647070345523532695021155603035646464829645916637 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 949581477931933242145879371862235209261377988091 + (21357789813098825896549625963253706784253620 : Int) * 7) * (6647070345523532695021155603035646464829645916637 : Int) = (949730982460624933927155219243977985208867763431 : Int) * 7 * 949581477931933242145879371862235209261377988091 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G019082P06LogY ^ 2) * q11EdgeS003G019082P06LogH4)) = N3.frac (949730982460624933927155219243977985208867763431) (6647070345523532695021155603035646464829645916637) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (6647070345523532695021155603035646464829645916637 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (6647070345523532695021155603035646464829645916637 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (949730982460624933927155219243977985208867763431 : Int) * 6647070345523532695021155603035646464829645916637 = (949730982460624933927155219243977985208867763431 : Int) * 6647070345523532695021155603035646464829645916637 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G019082P06LogY ^ 2) * q11EdgeS003G019082P06LogH4)) = q11EdgeS003G019082P06LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G019082P06LogY ^ 2) 3 2 q11EdgeS003G019082P06LogH4 q11EdgeS003G019082P06LogH3 q11EdgeS003G019082P06LogH4_exact hBridge32
theorem q11EdgeS003G019082P06LogH2_exact : hsum (q11EdgeS003G019082P06LogY ^ 2) 2 4 = q11EdgeS003G019082P06LogH2 := by
  have hBridge1 : q11EdgeS003G019082P06LogY = N3.frac (-7711382109) (542044431779) := rfl
  have hInt2 : (542044431779 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (542044431779 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (293812166022618985104841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-7711382109 : Int) * (-7711382109 : Int) * (293812166022618985104841 : Int) = (59465414031005287881 : Int) * 542044431779 * 542044431779 := rfl
  have hBridge6 : (q11EdgeS003G019082P06LogY * q11EdgeS003G019082P06LogY) = N3.frac (59465414031005287881) (293812166022618985104841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G019082P06LogY ^ 2) = (q11EdgeS003G019082P06LogY * q11EdgeS003G019082P06LogY) := pow_two q11EdgeS003G019082P06LogY
  have hBridge8 : (q11EdgeS003G019082P06LogY ^ 2) = N3.frac (59465414031005287881) (293812166022618985104841) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G019082P06LogH2 = N3.frac (1953272516653438002646787236665556157435050116244470934206694654787538272) (9764950679614937651161051244108326237941416521056587026524642304955698585) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G019082P06LogH3 = N3.frac (949730982460624933927155219243977985208867763431) (6647070345523532695021155603035646464829645916637) := rfl
  have hInt19 : (293812166022618985104841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (6647070345523532695021155603035646464829645916637 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1952990135922987530232210248821665247588283304211317405304928460991139717 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (59465414031005287881 : Int) * (949730982460624933927155219243977985208867763431 : Int) * (1952990135922987530232210248821665247588283304211317405304928460991139717 : Int) = (56476146090094482915397568778181969353362406630705780353238759279711 : Int) * 293812166022618985104841 * 6647070345523532695021155603035646464829645916637 := rfl
  have hBridge23 : ((q11EdgeS003G019082P06LogY ^ 2) * q11EdgeS003G019082P06LogH3) = N3.frac (56476146090094482915397568778181969353362406630705780353238759279711) (1952990135922987530232210248821665247588283304211317405304928460991139717) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1952990135922987530232210248821665247588283304211317405304928460991139717 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (9764950679614937651161051244108326237941416521056587026524642304955698585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1952990135922987530232210248821665247588283304211317405304928460991139717 + (56476146090094482915397568778181969353362406630705780353238759279711 : Int) * 5) * (9764950679614937651161051244108326237941416521056587026524642304955698585 : Int) = (1953272516653438002646787236665556157435050116244470934206694654787538272 : Int) * 5 * 1952990135922987530232210248821665247588283304211317405304928460991139717 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G019082P06LogY ^ 2) * q11EdgeS003G019082P06LogH3)) = N3.frac (1953272516653438002646787236665556157435050116244470934206694654787538272) (9764950679614937651161051244108326237941416521056587026524642304955698585) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (9764950679614937651161051244108326237941416521056587026524642304955698585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (9764950679614937651161051244108326237941416521056587026524642304955698585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1953272516653438002646787236665556157435050116244470934206694654787538272 : Int) * 9764950679614937651161051244108326237941416521056587026524642304955698585 = (1953272516653438002646787236665556157435050116244470934206694654787538272 : Int) * 9764950679614937651161051244108326237941416521056587026524642304955698585 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G019082P06LogY ^ 2) * q11EdgeS003G019082P06LogH3)) = q11EdgeS003G019082P06LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G019082P06LogY ^ 2) 2 3 q11EdgeS003G019082P06LogH3 q11EdgeS003G019082P06LogH2 q11EdgeS003G019082P06LogH3_exact hBridge32
theorem q11EdgeS003G019082P06LogH1_exact : hsum (q11EdgeS003G019082P06LogY ^ 2) 1 5 = q11EdgeS003G019082P06LogH1 := by
  have hBridge1 : q11EdgeS003G019082P06LogY = N3.frac (-7711382109) (542044431779) := rfl
  have hInt2 : (542044431779 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (542044431779 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (293812166022618985104841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-7711382109 : Int) * (-7711382109 : Int) * (293812166022618985104841 : Int) = (59465414031005287881 : Int) * 542044431779 * 542044431779 := rfl
  have hBridge6 : (q11EdgeS003G019082P06LogY * q11EdgeS003G019082P06LogY) = N3.frac (59465414031005287881) (293812166022618985104841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G019082P06LogY ^ 2) = (q11EdgeS003G019082P06LogY * q11EdgeS003G019082P06LogY) := pow_two q11EdgeS003G019082P06LogY
  have hBridge8 : (q11EdgeS003G019082P06LogY ^ 2) = N3.frac (59465414031005287881) (293812166022618985104841) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G019082P06LogH1 = N3.frac (2869409766758464692300416984109854847228316401635839219541433954167839893046556934293540616194881) (8607183930845130453642894466732556398692876936583454415333755350747546386528040517557489861049955) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G019082P06LogH2 = N3.frac (1953272516653438002646787236665556157435050116244470934206694654787538272) (9764950679614937651161051244108326237941416521056587026524642304955698585) := rfl
  have hInt19 : (293812166022618985104841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (9764950679614937651161051244108326237941416521056587026524642304955698585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2869061310281710151214298155577518799564292312194484805111251783582515462176013505852496620349985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (59465414031005287881 : Int) * (1953272516653438002646787236665556157435050116244470934206694654787538272 : Int) * (2869061310281710151214298155577518799564292312194484805111251783582515462176013505852496620349985 : Int) = (116152158918180362039609510778682554674696480451471476727390195108143623514476147014665281632 : Int) * 293812166022618985104841 * 9764950679614937651161051244108326237941416521056587026524642304955698585 := rfl
  have hBridge23 : ((q11EdgeS003G019082P06LogY ^ 2) * q11EdgeS003G019082P06LogH2) = N3.frac (116152158918180362039609510778682554674696480451471476727390195108143623514476147014665281632) (2869061310281710151214298155577518799564292312194484805111251783582515462176013505852496620349985) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2869061310281710151214298155577518799564292312194484805111251783582515462176013505852496620349985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (8607183930845130453642894466732556398692876936583454415333755350747546386528040517557489861049955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2869061310281710151214298155577518799564292312194484805111251783582515462176013505852496620349985 + (116152158918180362039609510778682554674696480451471476727390195108143623514476147014665281632 : Int) * 3) * (8607183930845130453642894466732556398692876936583454415333755350747546386528040517557489861049955 : Int) = (2869409766758464692300416984109854847228316401635839219541433954167839893046556934293540616194881 : Int) * 3 * 2869061310281710151214298155577518799564292312194484805111251783582515462176013505852496620349985 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G019082P06LogY ^ 2) * q11EdgeS003G019082P06LogH2)) = N3.frac (2869409766758464692300416984109854847228316401635839219541433954167839893046556934293540616194881) (8607183930845130453642894466732556398692876936583454415333755350747546386528040517557489861049955) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (8607183930845130453642894466732556398692876936583454415333755350747546386528040517557489861049955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8607183930845130453642894466732556398692876936583454415333755350747546386528040517557489861049955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2869409766758464692300416984109854847228316401635839219541433954167839893046556934293540616194881 : Int) * 8607183930845130453642894466732556398692876936583454415333755350747546386528040517557489861049955 = (2869409766758464692300416984109854847228316401635839219541433954167839893046556934293540616194881 : Int) * 8607183930845130453642894466732556398692876936583454415333755350747546386528040517557489861049955 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G019082P06LogY ^ 2) * q11EdgeS003G019082P06LogH2)) = q11EdgeS003G019082P06LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G019082P06LogY ^ 2) 1 4 q11EdgeS003G019082P06LogH2 q11EdgeS003G019082P06LogH1 q11EdgeS003G019082P06LogH2_exact hBridge32
theorem q11EdgeS003G019082P06LogH0_exact : hsum (q11EdgeS003G019082P06LogY ^ 2) 0 6 = q11EdgeS003G019082P06LogH0 := by
  have hBridge1 : q11EdgeS003G019082P06LogY = N3.frac (-7711382109) (542044431779) := rfl
  have hInt2 : (542044431779 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (542044431779 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (293812166022618985104841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-7711382109 : Int) * (-7711382109 : Int) * (293812166022618985104841 : Int) = (59465414031005287881 : Int) * 542044431779 * 542044431779 := rfl
  have hBridge6 : (q11EdgeS003G019082P06LogY * q11EdgeS003G019082P06LogY) = N3.frac (59465414031005287881) (293812166022618985104841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G019082P06LogY ^ 2) = (q11EdgeS003G019082P06LogY * q11EdgeS003G019082P06LogY) := pow_two q11EdgeS003G019082P06LogY
  have hBridge8 : (q11EdgeS003G019082P06LogY ^ 2) = N3.frac (59465414031005287881) (293812166022618985104841) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G019082P06LogH0 = N3.frac (843021994905497552226864384499381519286598046309613077547885477189585803262264596898593582597429726730008477778072289772) (842965118025562584754598075775944495135698377496475176654087096698063416547170513143577528951379236152838603639337777385) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G019082P06LogH1 = N3.frac (2869409766758464692300416984109854847228316401635839219541433954167839893046556934293540616194881) (8607183930845130453642894466732556398692876936583454415333755350747546386528040517557489861049955) := rfl
  have hInt19 : (293812166022618985104841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (8607183930845130453642894466732556398692876936583454415333755350747546386528040517557489861049955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (842965118025562584754598075775944495135698377496475176654087096698063416547170513143577528951379236152838603639337777385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (59465414031005287881 : Int) * (2869409766758464692300416984109854847228316401635839219541433954167839893046556934293540616194881 : Int) * (842965118025562584754598075775944495135698377496475176654087096698063416547170513143577528951379236152838603639337777385 : Int) = (56876879934967472266308723437024150899668813137900893798380491522386715094083755016053646050490577169874138734512387 : Int) * 293812166022618985104841 * 8607183930845130453642894466732556398692876936583454415333755350747546386528040517557489861049955 := rfl
  have hBridge23 : ((q11EdgeS003G019082P06LogY ^ 2) * q11EdgeS003G019082P06LogH1) = N3.frac (56876879934967472266308723437024150899668813137900893798380491522386715094083755016053646050490577169874138734512387) (842965118025562584754598075775944495135698377496475176654087096698063416547170513143577528951379236152838603639337777385) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (842965118025562584754598075775944495135698377496475176654087096698063416547170513143577528951379236152838603639337777385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (842965118025562584754598075775944495135698377496475176654087096698063416547170513143577528951379236152838603639337777385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 842965118025562584754598075775944495135698377496475176654087096698063416547170513143577528951379236152838603639337777385 + (56876879934967472266308723437024150899668813137900893798380491522386715094083755016053646050490577169874138734512387 : Int) * 1) * (842965118025562584754598075775944495135698377496475176654087096698063416547170513143577528951379236152838603639337777385 : Int) = (843021994905497552226864384499381519286598046309613077547885477189585803262264596898593582597429726730008477778072289772 : Int) * 1 * 842965118025562584754598075775944495135698377496475176654087096698063416547170513143577528951379236152838603639337777385 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G019082P06LogY ^ 2) * q11EdgeS003G019082P06LogH1)) = N3.frac (843021994905497552226864384499381519286598046309613077547885477189585803262264596898593582597429726730008477778072289772) (842965118025562584754598075775944495135698377496475176654087096698063416547170513143577528951379236152838603639337777385) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (842965118025562584754598075775944495135698377496475176654087096698063416547170513143577528951379236152838603639337777385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (842965118025562584754598075775944495135698377496475176654087096698063416547170513143577528951379236152838603639337777385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (843021994905497552226864384499381519286598046309613077547885477189585803262264596898593582597429726730008477778072289772 : Int) * 842965118025562584754598075775944495135698377496475176654087096698063416547170513143577528951379236152838603639337777385 = (843021994905497552226864384499381519286598046309613077547885477189585803262264596898593582597429726730008477778072289772 : Int) * 842965118025562584754598075775944495135698377496475176654087096698063416547170513143577528951379236152838603639337777385 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G019082P06LogY ^ 2) * q11EdgeS003G019082P06LogH1)) = q11EdgeS003G019082P06LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G019082P06LogY ^ 2) 0 5 q11EdgeS003G019082P06LogH1 q11EdgeS003G019082P06LogH0 q11EdgeS003G019082P06LogH1_exact hBridge32
theorem q11EdgeS003G019082P06LogP0_exact : (q11EdgeS003G019082P06LogY ^ 2) ^ (0 : Nat) = q11EdgeS003G019082P06LogP0 := by
  have hBridge1 : q11EdgeS003G019082P06LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G019082P06LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS003G019082P06LogP1_exact : (q11EdgeS003G019082P06LogY ^ 2) ^ (1 : Nat) = q11EdgeS003G019082P06LogP1 := by
  have hBridge1 : q11EdgeS003G019082P06LogP1 = N3.frac (59465414031005287881) (293812166022618985104841) := rfl
  have hBridge2 : q11EdgeS003G019082P06LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G019082P06LogY = N3.frac (-7711382109) (542044431779) := rfl
  have hInt4 : (542044431779 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (542044431779 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (293812166022618985104841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-7711382109 : Int) * (-7711382109 : Int) * (293812166022618985104841 : Int) = (59465414031005287881 : Int) * 542044431779 * 542044431779 := rfl
  have hBridge8 : (q11EdgeS003G019082P06LogY * q11EdgeS003G019082P06LogY) = N3.frac (59465414031005287881) (293812166022618985104841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G019082P06LogY ^ 2) = (q11EdgeS003G019082P06LogY * q11EdgeS003G019082P06LogY) := pow_two q11EdgeS003G019082P06LogY
  have hBridge10 : (q11EdgeS003G019082P06LogY ^ 2) = N3.frac (59465414031005287881) (293812166022618985104841) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (293812166022618985104841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (293812166022618985104841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (59465414031005287881 : Int) * (293812166022618985104841 : Int) = (59465414031005287881 : Int) * 1 * 293812166022618985104841 := rfl
  have hBridge15 : (q11EdgeS003G019082P06LogP0 * (q11EdgeS003G019082P06LogY ^ 2)) = N3.frac (59465414031005287881) (293812166022618985104841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (293812166022618985104841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (293812166022618985104841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (59465414031005287881 : Int) * 293812166022618985104841 = (59465414031005287881 : Int) * 293812166022618985104841 := rfl
  have hBridge19 : (q11EdgeS003G019082P06LogP0 * (q11EdgeS003G019082P06LogY ^ 2)) = q11EdgeS003G019082P06LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G019082P06LogY ^ 2) 0 q11EdgeS003G019082P06LogP0 q11EdgeS003G019082P06LogP1 q11EdgeS003G019082P06LogP0_exact hBridge19
theorem q11EdgeS003G019082P06LogP2_exact : (q11EdgeS003G019082P06LogY ^ 2) ^ (2 : Nat) = q11EdgeS003G019082P06LogP2 := by
  have hBridge1 : q11EdgeS003G019082P06LogP2 = N3.frac (3536135465878880561027023344583685470161) (86325588902903022013261761078385019023761635281) := rfl
  have hBridge2 : q11EdgeS003G019082P06LogP1 = N3.frac (59465414031005287881) (293812166022618985104841) := rfl
  have hBridge3 : q11EdgeS003G019082P06LogY = N3.frac (-7711382109) (542044431779) := rfl
  have hInt4 : (542044431779 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (542044431779 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (293812166022618985104841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-7711382109 : Int) * (-7711382109 : Int) * (293812166022618985104841 : Int) = (59465414031005287881 : Int) * 542044431779 * 542044431779 := rfl
  have hBridge8 : (q11EdgeS003G019082P06LogY * q11EdgeS003G019082P06LogY) = N3.frac (59465414031005287881) (293812166022618985104841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G019082P06LogY ^ 2) = (q11EdgeS003G019082P06LogY * q11EdgeS003G019082P06LogY) := pow_two q11EdgeS003G019082P06LogY
  have hBridge10 : (q11EdgeS003G019082P06LogY ^ 2) = N3.frac (59465414031005287881) (293812166022618985104841) := hBridge9.trans hBridge8
  have hInt11 : (293812166022618985104841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (293812166022618985104841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (86325588902903022013261761078385019023761635281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (59465414031005287881 : Int) * (59465414031005287881 : Int) * (86325588902903022013261761078385019023761635281 : Int) = (3536135465878880561027023344583685470161 : Int) * 293812166022618985104841 * 293812166022618985104841 := rfl
  have hBridge15 : (q11EdgeS003G019082P06LogP1 * (q11EdgeS003G019082P06LogY ^ 2)) = N3.frac (3536135465878880561027023344583685470161) (86325588902903022013261761078385019023761635281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (86325588902903022013261761078385019023761635281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (86325588902903022013261761078385019023761635281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3536135465878880561027023344583685470161 : Int) * 86325588902903022013261761078385019023761635281 = (3536135465878880561027023344583685470161 : Int) * 86325588902903022013261761078385019023761635281 := rfl
  have hBridge19 : (q11EdgeS003G019082P06LogP1 * (q11EdgeS003G019082P06LogY ^ 2)) = q11EdgeS003G019082P06LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G019082P06LogY ^ 2) 1 q11EdgeS003G019082P06LogP1 q11EdgeS003G019082P06LogP2 q11EdgeS003G019082P06LogP1_exact hBridge19
theorem q11EdgeS003G019082P06LogP3_exact : (q11EdgeS003G019082P06LogY ^ 2) ^ (3 : Nat) = q11EdgeS003G019082P06LogP3 := by
  have hBridge1 : q11EdgeS003G019082P06LogP3 = N3.frac (210277759548209404523812952845991161948233141752298640418841) (25363508258740097795223509724956691527120562392354771497466603389495321) := rfl
  have hBridge2 : q11EdgeS003G019082P06LogP2 = N3.frac (3536135465878880561027023344583685470161) (86325588902903022013261761078385019023761635281) := rfl
  have hBridge3 : q11EdgeS003G019082P06LogY = N3.frac (-7711382109) (542044431779) := rfl
  have hInt4 : (542044431779 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (542044431779 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (293812166022618985104841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-7711382109 : Int) * (-7711382109 : Int) * (293812166022618985104841 : Int) = (59465414031005287881 : Int) * 542044431779 * 542044431779 := rfl
  have hBridge8 : (q11EdgeS003G019082P06LogY * q11EdgeS003G019082P06LogY) = N3.frac (59465414031005287881) (293812166022618985104841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G019082P06LogY ^ 2) = (q11EdgeS003G019082P06LogY * q11EdgeS003G019082P06LogY) := pow_two q11EdgeS003G019082P06LogY
  have hBridge10 : (q11EdgeS003G019082P06LogY ^ 2) = N3.frac (59465414031005287881) (293812166022618985104841) := hBridge9.trans hBridge8
  have hInt11 : (86325588902903022013261761078385019023761635281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (293812166022618985104841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (25363508258740097795223509724956691527120562392354771497466603389495321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3536135465878880561027023344583685470161 : Int) * (59465414031005287881 : Int) * (25363508258740097795223509724956691527120562392354771497466603389495321 : Int) = (210277759548209404523812952845991161948233141752298640418841 : Int) * 86325588902903022013261761078385019023761635281 * 293812166022618985104841 := rfl
  have hBridge15 : (q11EdgeS003G019082P06LogP2 * (q11EdgeS003G019082P06LogY ^ 2)) = N3.frac (210277759548209404523812952845991161948233141752298640418841) (25363508258740097795223509724956691527120562392354771497466603389495321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (25363508258740097795223509724956691527120562392354771497466603389495321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (25363508258740097795223509724956691527120562392354771497466603389495321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (210277759548209404523812952845991161948233141752298640418841 : Int) * 25363508258740097795223509724956691527120562392354771497466603389495321 = (210277759548209404523812952845991161948233141752298640418841 : Int) * 25363508258740097795223509724956691527120562392354771497466603389495321 := rfl
  have hBridge19 : (q11EdgeS003G019082P06LogP2 * (q11EdgeS003G019082P06LogY ^ 2)) = q11EdgeS003G019082P06LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G019082P06LogY ^ 2) 2 q11EdgeS003G019082P06LogP2 q11EdgeS003G019082P06LogP3 q11EdgeS003G019082P06LogP2_exact hBridge19
theorem q11EdgeS003G019082P06LogP4_exact : (q11EdgeS003G019082P06LogY ^ 2) ^ (4 : Nat) = q11EdgeS003G019082P06LogP4 := by
  have hBridge1 : q11EdgeS003G019082P06LogP4 = N3.frac (12504254033046447668465939184881747008379364575807785483478613604845067621365921) (7452107299433013379777397806694854024842317694011648844444809827487053148509125989227263948961) := rfl
  have hBridge2 : q11EdgeS003G019082P06LogP3 = N3.frac (210277759548209404523812952845991161948233141752298640418841) (25363508258740097795223509724956691527120562392354771497466603389495321) := rfl
  have hBridge3 : q11EdgeS003G019082P06LogY = N3.frac (-7711382109) (542044431779) := rfl
  have hInt4 : (542044431779 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (542044431779 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (293812166022618985104841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-7711382109 : Int) * (-7711382109 : Int) * (293812166022618985104841 : Int) = (59465414031005287881 : Int) * 542044431779 * 542044431779 := rfl
  have hBridge8 : (q11EdgeS003G019082P06LogY * q11EdgeS003G019082P06LogY) = N3.frac (59465414031005287881) (293812166022618985104841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G019082P06LogY ^ 2) = (q11EdgeS003G019082P06LogY * q11EdgeS003G019082P06LogY) := pow_two q11EdgeS003G019082P06LogY
  have hBridge10 : (q11EdgeS003G019082P06LogY ^ 2) = N3.frac (59465414031005287881) (293812166022618985104841) := hBridge9.trans hBridge8
  have hInt11 : (25363508258740097795223509724956691527120562392354771497466603389495321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (293812166022618985104841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (7452107299433013379777397806694854024842317694011648844444809827487053148509125989227263948961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (210277759548209404523812952845991161948233141752298640418841 : Int) * (59465414031005287881 : Int) * (7452107299433013379777397806694854024842317694011648844444809827487053148509125989227263948961 : Int) = (12504254033046447668465939184881747008379364575807785483478613604845067621365921 : Int) * 25363508258740097795223509724956691527120562392354771497466603389495321 * 293812166022618985104841 := rfl
  have hBridge15 : (q11EdgeS003G019082P06LogP3 * (q11EdgeS003G019082P06LogY ^ 2)) = N3.frac (12504254033046447668465939184881747008379364575807785483478613604845067621365921) (7452107299433013379777397806694854024842317694011648844444809827487053148509125989227263948961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (7452107299433013379777397806694854024842317694011648844444809827487053148509125989227263948961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (7452107299433013379777397806694854024842317694011648844444809827487053148509125989227263948961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (12504254033046447668465939184881747008379364575807785483478613604845067621365921 : Int) * 7452107299433013379777397806694854024842317694011648844444809827487053148509125989227263948961 = (12504254033046447668465939184881747008379364575807785483478613604845067621365921 : Int) * 7452107299433013379777397806694854024842317694011648844444809827487053148509125989227263948961 := rfl
  have hBridge19 : (q11EdgeS003G019082P06LogP3 * (q11EdgeS003G019082P06LogY ^ 2)) = q11EdgeS003G019082P06LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G019082P06LogY ^ 2) 3 q11EdgeS003G019082P06LogP3 q11EdgeS003G019082P06LogP4 q11EdgeS003G019082P06LogP3_exact hBridge19
theorem q11EdgeS003G019082P06LogP5_exact : (q11EdgeS003G019082P06LogY ^ 2) ^ (5 : Nat) = q11EdgeS003G019082P06LogP5 := by
  have hBridge1 : q11EdgeS003G019082P06LogP5 = N3.frac (743570643223974687866422215933003316966837432494357066131019755194491536087504235759656287047703401) (2189519787079383337024930066950505182170645136354480978322304147267697185836806527645655919354231782215165204258020201) := rfl
  have hBridge2 : q11EdgeS003G019082P06LogP4 = N3.frac (12504254033046447668465939184881747008379364575807785483478613604845067621365921) (7452107299433013379777397806694854024842317694011648844444809827487053148509125989227263948961) := rfl
  have hBridge3 : q11EdgeS003G019082P06LogY = N3.frac (-7711382109) (542044431779) := rfl
  have hInt4 : (542044431779 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (542044431779 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (293812166022618985104841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-7711382109 : Int) * (-7711382109 : Int) * (293812166022618985104841 : Int) = (59465414031005287881 : Int) * 542044431779 * 542044431779 := rfl
  have hBridge8 : (q11EdgeS003G019082P06LogY * q11EdgeS003G019082P06LogY) = N3.frac (59465414031005287881) (293812166022618985104841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G019082P06LogY ^ 2) = (q11EdgeS003G019082P06LogY * q11EdgeS003G019082P06LogY) := pow_two q11EdgeS003G019082P06LogY
  have hBridge10 : (q11EdgeS003G019082P06LogY ^ 2) = N3.frac (59465414031005287881) (293812166022618985104841) := hBridge9.trans hBridge8
  have hInt11 : (7452107299433013379777397806694854024842317694011648844444809827487053148509125989227263948961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (293812166022618985104841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2189519787079383337024930066950505182170645136354480978322304147267697185836806527645655919354231782215165204258020201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (12504254033046447668465939184881747008379364575807785483478613604845067621365921 : Int) * (59465414031005287881 : Int) * (2189519787079383337024930066950505182170645136354480978322304147267697185836806527645655919354231782215165204258020201 : Int) = (743570643223974687866422215933003316966837432494357066131019755194491536087504235759656287047703401 : Int) * 7452107299433013379777397806694854024842317694011648844444809827487053148509125989227263948961 * 293812166022618985104841 := rfl
  have hBridge15 : (q11EdgeS003G019082P06LogP4 * (q11EdgeS003G019082P06LogY ^ 2)) = N3.frac (743570643223974687866422215933003316966837432494357066131019755194491536087504235759656287047703401) (2189519787079383337024930066950505182170645136354480978322304147267697185836806527645655919354231782215165204258020201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2189519787079383337024930066950505182170645136354480978322304147267697185836806527645655919354231782215165204258020201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2189519787079383337024930066950505182170645136354480978322304147267697185836806527645655919354231782215165204258020201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (743570643223974687866422215933003316966837432494357066131019755194491536087504235759656287047703401 : Int) * 2189519787079383337024930066950505182170645136354480978322304147267697185836806527645655919354231782215165204258020201 = (743570643223974687866422215933003316966837432494357066131019755194491536087504235759656287047703401 : Int) * 2189519787079383337024930066950505182170645136354480978322304147267697185836806527645655919354231782215165204258020201 := rfl
  have hBridge19 : (q11EdgeS003G019082P06LogP4 * (q11EdgeS003G019082P06LogY ^ 2)) = q11EdgeS003G019082P06LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G019082P06LogY ^ 2) 4 q11EdgeS003G019082P06LogP4 q11EdgeS003G019082P06LogP5 q11EdgeS003G019082P06LogP4_exact hBridge19
theorem q11EdgeS003G019082P06LogP6_exact : (q11EdgeS003G019082P06LogY ^ 2) ^ (6 : Nat) = q11EdgeS003G019082P06LogP6 := by
  have hBridge1 : q11EdgeS003G019082P06LogP6 = N3.frac (44216736160614571392517250927608976985302925045458681925920912728217912086842734828012534843529558395198629527907783281) (643307551191177147646305908475859408615214994736773403630152794291502754923591171145186626113223970918610757320346440934419596235731080893041) := rfl
  have hBridge2 : q11EdgeS003G019082P06LogP5 = N3.frac (743570643223974687866422215933003316966837432494357066131019755194491536087504235759656287047703401) (2189519787079383337024930066950505182170645136354480978322304147267697185836806527645655919354231782215165204258020201) := rfl
  have hBridge3 : q11EdgeS003G019082P06LogY = N3.frac (-7711382109) (542044431779) := rfl
  have hInt4 : (542044431779 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (542044431779 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (293812166022618985104841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-7711382109 : Int) * (-7711382109 : Int) * (293812166022618985104841 : Int) = (59465414031005287881 : Int) * 542044431779 * 542044431779 := rfl
  have hBridge8 : (q11EdgeS003G019082P06LogY * q11EdgeS003G019082P06LogY) = N3.frac (59465414031005287881) (293812166022618985104841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G019082P06LogY ^ 2) = (q11EdgeS003G019082P06LogY * q11EdgeS003G019082P06LogY) := pow_two q11EdgeS003G019082P06LogY
  have hBridge10 : (q11EdgeS003G019082P06LogY ^ 2) = N3.frac (59465414031005287881) (293812166022618985104841) := hBridge9.trans hBridge8
  have hInt11 : (2189519787079383337024930066950505182170645136354480978322304147267697185836806527645655919354231782215165204258020201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (293812166022618985104841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (643307551191177147646305908475859408615214994736773403630152794291502754923591171145186626113223970918610757320346440934419596235731080893041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (743570643223974687866422215933003316966837432494357066131019755194491536087504235759656287047703401 : Int) * (59465414031005287881 : Int) * (643307551191177147646305908475859408615214994736773403630152794291502754923591171145186626113223970918610757320346440934419596235731080893041 : Int) = (44216736160614571392517250927608976985302925045458681925920912728217912086842734828012534843529558395198629527907783281 : Int) * 2189519787079383337024930066950505182170645136354480978322304147267697185836806527645655919354231782215165204258020201 * 293812166022618985104841 := rfl
  have hBridge15 : (q11EdgeS003G019082P06LogP5 * (q11EdgeS003G019082P06LogY ^ 2)) = N3.frac (44216736160614571392517250927608976985302925045458681925920912728217912086842734828012534843529558395198629527907783281) (643307551191177147646305908475859408615214994736773403630152794291502754923591171145186626113223970918610757320346440934419596235731080893041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (643307551191177147646305908475859408615214994736773403630152794291502754923591171145186626113223970918610757320346440934419596235731080893041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (643307551191177147646305908475859408615214994736773403630152794291502754923591171145186626113223970918610757320346440934419596235731080893041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (44216736160614571392517250927608976985302925045458681925920912728217912086842734828012534843529558395198629527907783281 : Int) * 643307551191177147646305908475859408615214994736773403630152794291502754923591171145186626113223970918610757320346440934419596235731080893041 = (44216736160614571392517250927608976985302925045458681925920912728217912086842734828012534843529558395198629527907783281 : Int) * 643307551191177147646305908475859408615214994736773403630152794291502754923591171145186626113223970918610757320346440934419596235731080893041 := rfl
  have hBridge19 : (q11EdgeS003G019082P06LogP5 * (q11EdgeS003G019082P06LogY ^ 2)) = q11EdgeS003G019082P06LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G019082P06LogY ^ 2) 5 q11EdgeS003G019082P06LogP5 q11EdgeS003G019082P06LogP6 q11EdgeS003G019082P06LogP5_exact hBridge19
def q11EdgeS003G019082P06LogPositive : QI := ⟨((182709230587 : Rat) / 274877906944), ((730836922351 : Rat) / 1099511627776)⟩
theorem q11EdgeS003G019082P06LogPositive_exact : logPos q11EdgeS003G019082P06LogArgument q11EdgeS003G019082P06LogK = q11EdgeS003G019082P06LogPositive := by
  refine q11LogPos082_exact q11EdgeS003G019082P06LogArgument q11EdgeS003G019082P06LogK q11EdgeS003G019082P06LogDown q11EdgeS003G019082P06LogUp q11EdgeS003G019082P06LogY q11EdgeS003G019082P06LogH0 q11EdgeS003G019082P06LogP6 q11EdgeS003G019082P06LogPositive
    q11EdgeS003G019082P06LogDown_exact q11EdgeS003G019082P06LogUp_exact q11EdgeS003G019082P06LogY_exact q11EdgeS003G019082P06LogH0_exact q11EdgeS003G019082P06LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G019082P06LogDown = N3.frac (267166524835) (274877906944) := rfl
  have hBridge5 : q11EdgeS003G019082P06LogUp = N3.frac (1068666099341) (1099511627776) := rfl
  have hBridge6 : q11EdgeS003G019082P06LogY = N3.frac (-7711382109) (542044431779) := rfl
  have hBridge7 : q11EdgeS003G019082P06LogH0 = N3.frac (843021994905497552226864384499381519286598046309613077547885477189585803262264596898593582597429726730008477778072289772) (842965118025562584754598075775944495135698377496475176654087096698063416547170513143577528951379236152838603639337777385) := rfl
  have hBridge8 : q11EdgeS003G019082P06LogP6 = N3.frac (44216736160614571392517250927608976985302925045458681925920912728217912086842734828012534843529558395198629527907783281) (643307551191177147646305908475859408615214994736773403630152794291502754923591171145186626113223970918610757320346440934419596235731080893041) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt11 : (0 : Int) * 274877906944 < (267166524835 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 267166524834 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS003G019082P06LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (542044431779 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 542044431778 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-7711382109 : Int) * 1 < (0 : Int) * 542044431779 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7711382108 rfl
  have hBridge16 : q11EdgeS003G019082P06LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS003G019082P06LogY) = N3.frac (7711382109) (542044431779) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-7711382109) (542044431779))
  have hInt18 : (542044431779 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (842965118025562584754598075775944495135698377496475176654087096698063416547170513143577528951379236152838603639337777385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (456924548409683741650108642141498618382872656528409127704843286767677611752018426947134332723683279778804454907580646994501121517915 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-7711382109 : Int) * (843021994905497552226864384499381519286598046309613077547885477189585803262264596898593582597429726730008477778072289772 : Int) * (456924548409683741650108642141498618382872656528409127704843286767677611752018426947134332723683279778804454907580646994501121517915 : Int) = (-6500864729007742969985535123797827569391910617786303760915193659580699564397021047347911440104033344090546448956150727856464489148 : Int) * 542044431779 * 842965118025562584754598075775944495135698377496475176654087096698063416547170513143577528951379236152838603639337777385 := rfl
  have hBridge22 : (q11EdgeS003G019082P06LogY * q11EdgeS003G019082P06LogH0) = N3.frac (-6500864729007742969985535123797827569391910617786303760915193659580699564397021047347911440104033344090546448956150727856464489148) (456924548409683741650108642141498618382872656528409127704843286767677611752018426947134332723683279778804454907580646994501121517915) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (456924548409683741650108642141498618382872656528409127704843286767677611752018426947134332723683279778804454907580646994501121517915 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (456924548409683741650108642141498618382872656528409127704843286767677611752018426947134332723683279778804454907580646994501121517915 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-6500864729007742969985535123797827569391910617786303760915193659580699564397021047347911440104033344090546448956150727856464489148 : Int) * (456924548409683741650108642141498618382872656528409127704843286767677611752018426947134332723683279778804454907580646994501121517915 : Int) = (-13001729458015485939971070247595655138783821235572607521830387319161399128794042094695822880208066688181092897912301455712928978296 : Int) * 1 * 456924548409683741650108642141498618382872656528409127704843286767677611752018426947134332723683279778804454907580646994501121517915 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS003G019082P06LogY * q11EdgeS003G019082P06LogH0)) = N3.frac (-13001729458015485939971070247595655138783821235572607521830387319161399128794042094695822880208066688181092897912301455712928978296) (456924548409683741650108642141498618382872656528409127704843286767677611752018426947134332723683279778804454907580646994501121517915) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (542044431779 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (643307551191177147646305908475859408615214994736773403630152794291502754923591171145186626113223970918610757320346440934419596235731080893041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (348701276044561571594071873428207593081525189076014815246585987252686685680571070925493825462452610634340388607784051251722455844759461079317892720349939 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (7711382109 : Int) * (44216736160614571392517250927608976985302925045458681925920912728217912086842734828012534843529558395198629527907783281 : Int) * (348701276044561571594071873428207593081525189076014815246585987252686685680571070925493825462452610634340388607784051251722455844759461079317892720349939 : Int) = (340972148147336556280960745277027519272257732140918091502268189761329986719813919649367053220132951021405463242827196194952719629 : Int) * 542044431779 * 643307551191177147646305908475859408615214994736773403630152794291502754923591171145186626113223970918610757320346440934419596235731080893041 := rfl
  have hBridge32 : ((-q11EdgeS003G019082P06LogY) * q11EdgeS003G019082P06LogP6) = N3.frac (340972148147336556280960745277027519272257732140918091502268189761329986719813919649367053220132951021405463242827196194952719629) (348701276044561571594071873428207593081525189076014815246585987252686685680571070925493825462452610634340388607784051251722455844759461079317892720349939) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (542044431779 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (542044431779 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (293812166022618985104841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-7711382109 : Int) * (-7711382109 : Int) * (293812166022618985104841 : Int) = (59465414031005287881 : Int) * 542044431779 * 542044431779 := rfl
  have hBridge37 : (q11EdgeS003G019082P06LogY * q11EdgeS003G019082P06LogY) = N3.frac (59465414031005287881) (293812166022618985104841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS003G019082P06LogY ^ 2) = (q11EdgeS003G019082P06LogY * q11EdgeS003G019082P06LogY) := pow_two q11EdgeS003G019082P06LogY
  have hBridge39 : (q11EdgeS003G019082P06LogY ^ 2) = N3.frac (59465414031005287881) (293812166022618985104841) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (293812166022618985104841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (293812166022618985104841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 293812166022618985104841 - (59465414031005287881 : Int) * 1) * (293812166022618985104841 : Int) = (293752700608587979816960 : Int) * 1 * 293812166022618985104841 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS003G019082P06LogY ^ 2)) = N3.frac (293752700608587979816960) (293812166022618985104841) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (348701276044561571594071873428207593081525189076014815246585987252686685680571070925493825462452610634340388607784051251722455844759461079317892720349939 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (293812166022618985104841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (348630701479750891172072832080966167340363919709704512968830730278888770278218896578968604736947830785532593609726046802272246270411887394672567218339840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (293752700608587979816960 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (340972148147336556280960745277027519272257732140918091502268189761329986719813919649367053220132951021405463242827196194952719629 : Int) * 293812166022618985104841 * (348630701479750891172072832080966167340363919709704512968830730278888770278218896578968604736947830785532593609726046802272246270411887394672567218339840 : Int) = (340972148147336556280960745277027519272257732140918091502268189761329986719813919649367053220132951021405463242827196194952719629 : Int) * 348701276044561571594071873428207593081525189076014815246585987252686685680571070925493825462452610634340388607784051251722455844759461079317892720349939 * (293752700608587979816960 : Int) := rfl
  have hBridge50 : (((-q11EdgeS003G019082P06LogY) * q11EdgeS003G019082P06LogP6) / ((1 : Rat) - (q11EdgeS003G019082P06LogY ^ 2))) = N3.frac (340972148147336556280960745277027519272257732140918091502268189761329986719813919649367053220132951021405463242827196194952719629) (348630701479750891172072832080966167340363919709704512968830730278888770278218896578968604736947830785532593609726046802272246270411887394672567218339840) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (348630701479750891172072832080966167340363919709704512968830730278888770278218896578968604736947830785532593609726046802272246270411887394672567218339840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (174315350739875445586036416040483083670181959854852256484415365139444385139109448289484302368473915392766296804863023401136123135205943697336283609169920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (340972148147336556280960745277027519272257732140918091502268189761329986719813919649367053220132951021405463242827196194952719629 : Int) * (174315350739875445586036416040483083670181959854852256484415365139444385139109448289484302368473915392766296804863023401136123135205943697336283609169920 : Int) = (340972148147336556280960745277027519272257732140918091502268189761329986719813919649367053220132951021405463242827196194952719629 : Int) * 1 * 348630701479750891172072832080966167340363919709704512968830730278888770278218896578968604736947830785532593609726046802272246270411887394672567218339840 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS003G019082P06LogY) * q11EdgeS003G019082P06LogP6) / ((1 : Rat) - (q11EdgeS003G019082P06LogY ^ 2)))) = N3.frac (340972148147336556280960745277027519272257732140918091502268189761329986719813919649367053220132951021405463242827196194952719629) (174315350739875445586036416040483083670181959854852256484415365139444385139109448289484302368473915392766296804863023401136123135205943697336283609169920) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge61 : (q11EdgeS003G019082P06LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS003G019082P06LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge62 : (q11EdgeS003G019082P06LogK : Rat) = N3.frac (1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS003G019082P06LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((1068666099341 : Int) * 274877906944 - (267166524835 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge71 : (q11EdgeS003G019082P06LogUp - q11EdgeS003G019082P06LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1068666099340 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (267166524835 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 274877906944 * (1068666099340 : Int) = (1 : Int) * 1099511627776 * (267166524835 : Int) := rfl
  have hBridge77 : ((q11EdgeS003G019082P06LogUp - q11EdgeS003G019082P06LogDown) / q11EdgeS003G019082P06LogDown) = N3.frac (1) (1068666099340) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (456924548409683741650108642141498618382872656528409127704843286767677611752018426947134332723683279778804454907580646994501121517915 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (174315350739875445586036416040483083670181959854852256484415365139444385139109448289484302368473915392766296804863023401136123135205943697336283609169920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (273924122591232843063771510920759131481714508343339260189795573790555462361457704454903903721887581331489894979070465344642479212466482952957017100124160 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-13001729458015485939971070247595655138783821235572607521830387319161399128794042094695822880208066688181092897912301455712928978296 : Int) * 174315350739875445586036416040483083670181959854852256484415365139444385139109448289484302368473915392766296804863023401136123135205943697336283609169920 - (340972148147336556280960745277027519272257732140918091502268189761329986719813919649367053220132951021405463242827196194952719629 : Int) * 456924548409683741650108642141498618382872656528409127704843286767677611752018426947134332723683279778804454907580646994501121517915) * (273924122591232843063771510920759131481714508343339260189795573790555462361457704454903903721887581331489894979070465344642479212466482952957017100124160 : Int) = (-7794475797702616125834908556337155119193864211448590862455248105280658116697084593069169983232874498452795930236079780673502674569207396881636888748601 : Int) * 456924548409683741650108642141498618382872656528409127704843286767677611752018426947134332723683279778804454907580646994501121517915 * 174315350739875445586036416040483083670181959854852256484415365139444385139109448289484302368473915392766296804863023401136123135205943697336283609169920 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS003G019082P06LogY * q11EdgeS003G019082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS003G019082P06LogY) * q11EdgeS003G019082P06LogP6) / ((1 : Rat) - (q11EdgeS003G019082P06LogY ^ 2))))) = N3.frac (-7794475797702616125834908556337155119193864211448590862455248105280658116697084593069169983232874498452795930236079780673502674569207396881636888748601) (273924122591232843063771510920759131481714508343339260189795573790555462361457704454903903721887581331489894979070465344642479212466482952957017100124160) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS003G019082P06LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (273924122591232843063771510920759131481714508343339260189795573790555462361457704454903903721887581331489894979070465344642479212466482952957017100124160 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (26123440035937580400826598255229867122813654741605688113193089846663995968004007764330282566250570424221982477099463018860099717375419898315145216000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-7794475797702616125834908556337155119193864211448590862455248105280658116697084593069169983232874498452795930236079780673502674569207396881636888748601 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 273924122591232843063771510920759131481714508343339260189795573790555462361457704454903903721887581331489894979070465344642479212466482952957017100124160) * (26123440035937580400826598255229867122813654741605688113193089846663995968004007764330282566250570424221982477099463018860099717375419898315145216000000000000000000000 : Int) = (17364049669625019965012453892093885543071731115139036671958632351122257610785779749241527544855567214111670457549441755668411861058479754671585794091178030881803783447 : Int) * 273924122591232843063771510920759131481714508343339260189795573790555462361457704454903903721887581331489894979070465344642479212466482952957017100124160 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS003G019082P06LogY * q11EdgeS003G019082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS003G019082P06LogY) * q11EdgeS003G019082P06LogP6) / ((1 : Rat) - (q11EdgeS003G019082P06LogY ^ 2))))) + ((q11EdgeS003G019082P06LogK : Rat) * L2.lo)) = N3.frac (17364049669625019965012453892093885543071731115139036671958632351122257610785779749241527544855567214111670457549441755668411861058479754671585794091178030881803783447) (26123440035937580400826598255229867122813654741605688113193089846663995968004007764330282566250570424221982477099463018860099717375419898315145216000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (456924548409683741650108642141498618382872656528409127704843286767677611752018426947134332723683279778804454907580646994501121517915 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (174315350739875445586036416040483083670181959854852256484415365139444385139109448289484302368473915392766296804863023401136123135205943697336283609169920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (1917468858138629901446400576445313920372001558403374821328569016533888236530203931184327326053213069320429264853493257412497354487265380670699119700869120 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-13001729458015485939971070247595655138783821235572607521830387319161399128794042094695822880208066688181092897912301455712928978296 : Int) * 174315350739875445586036416040483083670181959854852256484415365139444385139109448289484302368473915392766296804863023401136123135205943697336283609169920 + (340972148147336556280960745277027519272257732140918091502268189761329986719813919649367053220132951021405463242827196194952719629 : Int) * 456924548409683741650108642141498618382872656528409127704843286767677611752018426947134332723683279778804454907580646994501121517915) * (1917468858138629901446400576445313920372001558403374821328569016533888236530203931184327326053213069320429264853493257412497354487265380670699119700869120 : Int) = (-54561330583918312880836858507100844430118868343744041431762747066857506618866542251309440622922285582937285436481715539792047801793109579855169261408369 : Int) * 456924548409683741650108642141498618382872656528409127704843286767677611752018426947134332723683279778804454907580646994501121517915 * 174315350739875445586036416040483083670181959854852256484415365139444385139109448289484302368473915392766296804863023401136123135205943697336283609169920 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS003G019082P06LogY * q11EdgeS003G019082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS003G019082P06LogY) * q11EdgeS003G019082P06LogP6) / ((1 : Rat) - (q11EdgeS003G019082P06LogY ^ 2))))) = N3.frac (-54561330583918312880836858507100844430118868343744041431762747066857506618866542251309440622922285582937285436481715539792047801793109579855169261408369) (1917468858138629901446400576445313920372001558403374821328569016533888236530203931184327326053213069320429264853493257412497354487265380670699119700869120) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (1917468858138629901446400576445313920372001558403374821328569016533888236530203931184327326053213069320429264853493257412497354487265380670699119700869120 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1068666099340 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (1917468858138629901446400576445313920372001558403374821328569016533888236530203931184327326053213069320429264853493257412497354487265380670699119700869120 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-54561330583918312880836858507100844430118868343744041431762747066857506618866542251309440622922285582937285436481715539792047801793109579855169261408369 : Int) * 1068666099340 + (1 : Int) * 1917468858138629901446400576445313920372001558403374821328569016533888236530203931184327326053213069320429264853493257412497354487265380670699119700869120) * (1917468858138629901446400576445313920372001558403374821328569016533888236530203931184327326053213069320429264853493257412497354487265380670699119700869120 : Int) = (-54561330582124049116577054639589868710946567570821872319696773948320190543463273778307105166257319109824597627282187998939782127439826828993668184281201 : Int) * 1917468858138629901446400576445313920372001558403374821328569016533888236530203931184327326053213069320429264853493257412497354487265380670699119700869120 * 1068666099340 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS003G019082P06LogY * q11EdgeS003G019082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS003G019082P06LogY) * q11EdgeS003G019082P06LogP6) / ((1 : Rat) - (q11EdgeS003G019082P06LogY ^ 2))))) + ((q11EdgeS003G019082P06LogUp - q11EdgeS003G019082P06LogDown) / q11EdgeS003G019082P06LogDown)) = N3.frac (-54561330582124049116577054639589868710946567570821872319696773948320190543463273778307105166257319109824597627282187998939782127439826828993668184281201) (1917468858138629901446400576445313920372001558403374821328569016533888236530203931184327326053213069320429264853493257412497354487265380670699119700869120) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS003G019082P06LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (1917468858138629901446400576445313920372001558403374821328569016533888236530203931184327326053213069320429264853493257412497354487265380670699119700869120 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (182864080251563062805786187786609069859695583191239816792351628926647971776028054350311977963753992969553877339696241132020698021627939288206016512000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-54561330582124049116577054639589868710946567570821872319696773948320190543463273778307105166257319109824597627282187998939782127439826828993668184281201 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 1917468858138629901446400576445313920372001558403374821328569016533888236530203931184327326053213069320429264853493257412497354487265380670699119700869120) * (182864080251563062805786187786609069859695583191239816792351628926647971776028054350311977963753992969553877339696241132020698021627939288206016512000000000000000000000 : Int) = (121548347687546254082154054048332740395516941956608363518844662254502664456258446925502667621051406250747149327192213461162415538109404650974863012809071352421281719391 : Int) * 1917468858138629901446400576445313920372001558403374821328569016533888236530203931184327326053213069320429264853493257412497354487265380670699119700869120 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS003G019082P06LogY * q11EdgeS003G019082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS003G019082P06LogY) * q11EdgeS003G019082P06LogP6) / ((1 : Rat) - (q11EdgeS003G019082P06LogY ^ 2))))) + ((q11EdgeS003G019082P06LogUp - q11EdgeS003G019082P06LogDown) / q11EdgeS003G019082P06LogDown)) + ((q11EdgeS003G019082P06LogK : Rat) * L2.hi)) = N3.frac (121548347687546254082154054048332740395516941956608363518844662254502664456258446925502667621051406250747149327192213461162415538109404650974863012809071352421281719391) (182864080251563062805786187786609069859695583191239816792351628926647971776028054350311977963753992969553877339696241132020698021627939288206016512000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (26123440035937580400826598255229867122813654741605688113193089846663995968004007764330282566250570424221982477099463018860099717375419898315145216000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (730836922348 : Int) * 26123440035937580400826598255229867122813654741605688113193089846663995968004007764330282566250570424221982477099463018860099717375419898315145216000000000000000000000 ≤ (17364049669625019965012453892093885543071731115139036671958632351122257610785779749241527544855567214111670457549441755668411861058479754671585794091178030881803783447 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 25572948493426442937872067153311667871751599328988751920605397903547231509329248125119259765873876688120470187922443634158122798056596498293032128262474596846374223872 rfl
  have hInt115 : (17364049669625019965012453892093885543071731115139036671958632351122257610785779749241527544855567214111670457549441755668411861058479754671585794091178030881803783447 : Int) * 1099511627776 < ((730836922348 : Int)+1) * 26123440035937580400826598255229867122813654741605688113193089846663995968004007764330282566250570424221982477099463018860099717375419898315145216000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 550491542511137462954531101918199251062055412616936192587691943116764458674759639211022800376693736101512289177019384701976919318823400022113087737525403153625776127 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS003G019082P06LogY * q11EdgeS003G019082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS003G019082P06LogY) * q11EdgeS003G019082P06LogP6) / ((1 : Rat) - (q11EdgeS003G019082P06LogY ^ 2))))) + ((q11EdgeS003G019082P06LogK : Rat) * L2.lo))) = N3.frac (730836922348) 1099511627776 := root129_rdn_cert (730836922348 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (182864080251563062805786187786609069859695583191239816792351628926647971776028054350311977963753992969553877339696241132020698021627939288206016512000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((730836922351 : Int)-1) * 182864080251563062805786187786609069859695583191239816792351628926647971776028054350311977963753992969553877339696241132020698021627939288206016512000000000000000000000 < (121548347687546254082154054048332740395516941956608363518844662254502664456258446925502667621051406250747149327192213461162415538109404650974863012809071352421281719391 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1424671239955544975282812293596576322072947440316342576532986967856180968605945681533136940566405479847489525659486793489583202502016088955737799653222191870473404415 rfl
  have hInt119 : (121548347687546254082154054048332740395516941956608363518844662254502664456258446925502667621051406250747149327192213461162415538109404650974863012809071352421281719391 : Int) * 1099511627776 ≤ (730836922351 : Int) * 182864080251563062805786187786609069859695583191239816792351628926647971776028054350311977963753992969553877339696241132020698021627939288206016512000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 181439409011607517830503375493012493537622635750923474215818641958791790807422108668778841023187587489706387814036754338531114819125923199250278712346777808129526595584 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS003G019082P06LogY * q11EdgeS003G019082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS003G019082P06LogY) * q11EdgeS003G019082P06LogP6) / ((1 : Rat) - (q11EdgeS003G019082P06LogY ^ 2))))) + ((q11EdgeS003G019082P06LogUp - q11EdgeS003G019082P06LogDown) / q11EdgeS003G019082P06LogDown)) + ((q11EdgeS003G019082P06LogK : Rat) * L2.hi))) = N3.frac (730836922351) 1099511627776 := root129_rup_cert (730836922351 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS003G019082P06LogPositive.lo = N3.frac (182709230587) (274877906944) := rfl
  have hBridge122 : q11EdgeS003G019082P06LogPositive.hi = N3.frac (730836922351) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (730836922348 : Int) * 274877906944 = (182709230587 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS003G019082P06LogY * q11EdgeS003G019082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS003G019082P06LogY) * q11EdgeS003G019082P06LogP6) / ((1 : Rat) - (q11EdgeS003G019082P06LogY ^ 2))))) + ((q11EdgeS003G019082P06LogK : Rat) * L2.lo))) = q11EdgeS003G019082P06LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (730836922351 : Int) * 1099511627776 = (730836922351 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS003G019082P06LogY * q11EdgeS003G019082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS003G019082P06LogY) * q11EdgeS003G019082P06LogP6) / ((1 : Rat) - (q11EdgeS003G019082P06LogY ^ 2))))) + ((q11EdgeS003G019082P06LogUp - q11EdgeS003G019082P06LogDown) / q11EdgeS003G019082P06LogDown)) + ((q11EdgeS003G019082P06LogK : Rat) * L2.hi))) = q11EdgeS003G019082P06LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS003G019082P06LogValue : QI := ⟨((182709230587 : Rat) / 274877906944), ((730836922351 : Rat) / 1099511627776)⟩
theorem q11EdgeS003G019082P06LogValue_exact : logI q11EdgeS003G019082P06LogArgument = q11EdgeS003G019082P06LogValue := by
  refine q11LogI082_exact q11EdgeS003G019082P06LogArgument q11EdgeS003G019082P06LogK q11EdgeS003G019082P06LogPositive q11EdgeS003G019082P06LogValue q11EdgeS003G019082P06LogK_exact q11EdgeS003G019082P06LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G019082P06LogArgument = N3.frac (3147809576798444568574119850388220134701761) (1619333313675035703899554933184694025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1619333313675035703899554933184694025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1619333313675035703899554933184694024999999 rfl
  have hInt7 : (0 : Int) * 1619333313675035703899554933184694025000000 < (3147809576798444568574119850388220134701761 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3147809576798444568574119850388220134701760 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS003G019082P06LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G019082P06LogPositive.lo = N3.frac (182709230587) (274877906944) := rfl
  have hBridge10 : q11EdgeS003G019082P06LogPositive.hi = N3.frac (730836922351) (1099511627776) := rfl
  have hBridge11 : q11EdgeS003G019082P06LogValue.lo = N3.frac (182709230587) (274877906944) := rfl
  have hBridge12 : q11EdgeS003G019082P06LogValue.hi = N3.frac (730836922351) (1099511627776) := rfl
  have hInt13 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (182709230587 : Int) * 274877906944 = (182709230587 : Int) * 274877906944 := rfl
  have hBridge16 : q11EdgeS003G019082P06LogPositive.lo = q11EdgeS003G019082P06LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (730836922351 : Int) * 1099511627776 = (730836922351 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS003G019082P06LogPositive.hi = q11EdgeS003G019082P06LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS003G019082P06AtanMagnitude : Rat := ((577361890624174433227 : Rat) / 128101002725000000000)
def q11EdgeS003G019082P06AtanReduced : Rat := ((128101002725000000000 : Rat) / 577361890624174433227)
def q11EdgeS003G019082P06AtanRatio : Rat := ((-64957879724174433227 : Rat) / 2437548565221697732908)
def q11EdgeS003G019082P06AtanDown : Rat := ((-7325181649 : Rat) / 274877906944)
def q11EdgeS003G019082P06AtanUp : Rat := ((-29300726595 : Rat) / 1099511627776)
def q11EdgeS003G019082P06AtanIndex : Nat := 1
theorem q11EdgeS003G019082P06AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS003G019082P06AtanArgument = q11EdgeS003G019082P06AtanMagnitude := by
  have hBridge1 : q11EdgeS003G019082P06AtanArgument = N3.frac (577361890624174433227) (128101002725000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (128101002725000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 128101002724999999999 rfl
  have hInt5 : (0 : Int) * 128101002725000000000 ≤ (577361890624174433227 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 577361890624174433227 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS003G019082P06AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS003G019082P06AtanMagnitude = N3.frac (577361890624174433227) (128101002725000000000) := rfl
  have hInt8 : (128101002725000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (128101002725000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (577361890624174433227 : Int) * 128101002725000000000 = (577361890624174433227 : Int) * 128101002725000000000 := rfl
  have hBridge11 : q11EdgeS003G019082P06AtanArgument = q11EdgeS003G019082P06AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS003G019082P06AtanReduced_exact : q11AtanPArg082 q11EdgeS003G019082P06AtanMagnitude = q11EdgeS003G019082P06AtanReduced := by
  have hBridge1 : q11EdgeS003G019082P06AtanMagnitude = N3.frac (577361890624174433227) (128101002725000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (128101002725000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 128101002724999999999 rfl
  have hInt5 : (1 : Int) * 128101002725000000000 < (577361890624174433227 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 449260887899174433226 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS003G019082P06AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (128101002725000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (577361890624174433227 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (577361890624174433227 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 128101002725000000000 * (577361890624174433227 : Int) = (128101002725000000000 : Int) * 1 * (577361890624174433227 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS003G019082P06AtanMagnitude) = N3.frac (128101002725000000000) (577361890624174433227) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS003G019082P06AtanReduced = N3.frac (128101002725000000000) (577361890624174433227) := rfl
  have hInt14 : (577361890624174433227 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (577361890624174433227 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (128101002725000000000 : Int) * 577361890624174433227 = (128101002725000000000 : Int) * 577361890624174433227 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS003G019082P06AtanMagnitude) = q11EdgeS003G019082P06AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS003G019082P06AtanIndex_exact : atIdx q11EdgeS003G019082P06AtanReduced = q11EdgeS003G019082P06AtanIndex := by
  have hBridge1 : q11EdgeS003G019082P06AtanReduced = N3.frac (128101002725000000000) (577361890624174433227) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (577361890624174433227 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 577361890624174433226 rfl
  have hInt12 : (1 : Int) * 577361890624174433227 ≤ (128101002725000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 447446131175825566773 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS003G019082P06AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (577361890624174433227 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 577361890624174433226 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (128101002725000000000 : Int) * 8 < (3 : Int) * 577361890624174433227 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 707277650072523299680 rfl
  have hBridge25 : q11EdgeS003G019082P06AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS003G019082P06AtanIndex]
theorem q11EdgeS003G019082P06AtanRatio_exact : (q11EdgeS003G019082P06AtanReduced - (q11EdgeS003G019082P06AtanIndex : Rat) / 4) / (1 + q11EdgeS003G019082P06AtanReduced * ((q11EdgeS003G019082P06AtanIndex : Rat) / 4)) = q11EdgeS003G019082P06AtanRatio := by
  have hBridge1 : q11EdgeS003G019082P06AtanReduced = N3.frac (128101002725000000000) (577361890624174433227) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS003G019082P06AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS003G019082P06AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS003G019082P06AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS003G019082P06AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (577361890624174433227 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2309447562496697732908 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((128101002725000000000 : Int) * 4 - (1 : Int) * 577361890624174433227) * (2309447562496697732908 : Int) = (-64957879724174433227 : Int) * 577361890624174433227 * 4 := rfl
  have hBridge16 : (q11EdgeS003G019082P06AtanReduced - ((q11EdgeS003G019082P06AtanIndex : Rat) / (4 : Rat))) = N3.frac (-64957879724174433227) (2309447562496697732908) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (577361890624174433227 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (577361890624174433227 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (128101002725000000000 : Int) * (1 : Int) * (577361890624174433227 : Int) = (32025250681250000000 : Int) * 577361890624174433227 * 4 := rfl
  have hBridge22 : (q11EdgeS003G019082P06AtanReduced * ((q11EdgeS003G019082P06AtanIndex : Rat) / (4 : Rat))) = N3.frac (32025250681250000000) (577361890624174433227) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (577361890624174433227 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (577361890624174433227 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 577361890624174433227 + (32025250681250000000 : Int) * 1) * (577361890624174433227 : Int) = (609387141305424433227 : Int) * 1 * 577361890624174433227 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS003G019082P06AtanReduced * ((q11EdgeS003G019082P06AtanIndex : Rat) / (4 : Rat)))) = N3.frac (609387141305424433227) (577361890624174433227) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2309447562496697732908 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (577361890624174433227 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2437548565221697732908 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (609387141305424433227 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-64957879724174433227 : Int) * 577361890624174433227 * (2437548565221697732908 : Int) = (-64957879724174433227 : Int) * 2309447562496697732908 * (609387141305424433227 : Int) := rfl
  have hBridge33 : ((q11EdgeS003G019082P06AtanReduced - ((q11EdgeS003G019082P06AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G019082P06AtanReduced * ((q11EdgeS003G019082P06AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-64957879724174433227) (2437548565221697732908) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS003G019082P06AtanRatio = N3.frac (-64957879724174433227) (2437548565221697732908) := rfl
  have hInt35 : (2437548565221697732908 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (2437548565221697732908 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-64957879724174433227 : Int) * 2437548565221697732908 = (-64957879724174433227 : Int) * 2437548565221697732908 := rfl
  have hBridge38 : ((q11EdgeS003G019082P06AtanReduced - ((q11EdgeS003G019082P06AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G019082P06AtanReduced * ((q11EdgeS003G019082P06AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS003G019082P06AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS003G019082P06AtanDown_exact : rdn q11EdgeS003G019082P06AtanRatio = q11EdgeS003G019082P06AtanDown := by
  have hBridge1 : q11EdgeS003G019082P06AtanRatio = N3.frac (-64957879724174433227) (2437548565221697732908) := rfl
  have hInt2 : 0 < (2437548565221697732908 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-29300726596 : Int) * 2437548565221697732908 ≤ (-64957879724174433227 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1628382423709349508016 rfl
  have hInt4 : (-64957879724174433227 : Int) * 1099511627776 < ((-29300726596 : Int)+1) * 2437548565221697732908 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 809166141512348224891 rfl
  have hBridge5 : (rdn q11EdgeS003G019082P06AtanRatio) = N3.frac (-29300726596) 1099511627776 := root129_rdn_cert (-29300726596 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G019082P06AtanDown = N3.frac (-7325181649) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-29300726596 : Int) * 274877906944 = (-7325181649 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS003G019082P06AtanRatio) = q11EdgeS003G019082P06AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS003G019082P06AtanUp_exact : rup q11EdgeS003G019082P06AtanRatio = q11EdgeS003G019082P06AtanUp := by
  have hBridge1 : q11EdgeS003G019082P06AtanRatio = N3.frac (-64957879724174433227) (2437548565221697732908) := rfl
  have hInt2 : 0 < (2437548565221697732908 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-29300726595 : Int)-1) * 2437548565221697732908 < (-64957879724174433227 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1628382423709349508015 rfl
  have hInt4 : (-64957879724174433227 : Int) * 1099511627776 ≤ (-29300726595 : Int) * 2437548565221697732908 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 809166141512348224892 rfl
  have hBridge5 : (rup q11EdgeS003G019082P06AtanRatio) = N3.frac (-29300726595) 1099511627776 := root129_rup_cert (-29300726595 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G019082P06AtanUp = N3.frac (-29300726595) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-29300726595 : Int) * 1099511627776 = (-29300726595 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS003G019082P06AtanRatio) = q11EdgeS003G019082P06AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS003G019082P06AtanH0 : Rat := ((8530977891836816330628603138119603507852635876790479578513926191808021978581838142950541951203497942377597845621077093 : Rat) / (3465 * 2 ^ 380))
def q11EdgeS003G019082P06AtanH1 : Rat := ((37628392801846708479635816639833541344099475959590333965685327930888617194978664498247323100347 : Rat) / (3465 * 2 ^ 304))
def q11EdgeS003G019082P06AtanH2 : Rat := ((298780336695310303909274523225382039912170833906913698493332628634154533 : Rat) / (3465 * 2 ^ 228))
def q11EdgeS003G019082P06AtanH3 : Rat := ((564878086180261155914232096432040248169914826495 : Rat) / (693 * 2 ^ 152))
def q11EdgeS003G019082P06AtanH4 : Rat := ((830653576409339940377687 : Rat) / (99 * 2 ^ 76))
def q11EdgeS003G019082P06AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G019082P06AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G019082P06AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G019082P06AtanP1 : Rat := ((53658286190846359201 : Rat) / (1 * 2 ^ 76))
def q11EdgeS003G019082P06AtanP2 : Rat := ((2879211676938773084554311792277117358401 : Rat) / (1 * 2 ^ 152))
def q11EdgeS003G019082P06AtanP3 : Rat := ((154493564165207356572888100862261087774914197800229500997601 : Rat) / (1 * 2 ^ 228))
def q11EdgeS003G019082P06AtanP4 : Rat := ((8289859880620581829207914441221142889635247033561550260503923159511148285276801 : Rat) / (1 * 2 ^ 304))
def q11EdgeS003G019082P06AtanP5 : Rat := ((444819673956354613780915965121201547180279957998572717718951336373619657449559602438997583358196001 : Rat) / (1 * 2 ^ 380))
def q11EdgeS003G019082P06AtanP6 : Rat := ((23868261368469042659222087616605770280558373520240060047097560358327650541249293607891257307474609949663499854207755201 : Rat) / (1 * 2 ^ 456))
theorem q11EdgeS003G019082P06AtanH6_exact : hsum (-q11EdgeS003G019082P06AtanDown ^ 2) 6 0 = q11EdgeS003G019082P06AtanH6 := by
  have hBridge1 : q11EdgeS003G019082P06AtanDown = N3.frac (-7325181649) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-7325181649 : Int) * (-7325181649 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (53658286190846359201 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS003G019082P06AtanDown * q11EdgeS003G019082P06AtanDown) = N3.frac (53658286190846359201) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G019082P06AtanDown ^ 2) = (q11EdgeS003G019082P06AtanDown * q11EdgeS003G019082P06AtanDown) := pow_two q11EdgeS003G019082P06AtanDown
  have hBridge8 : (q11EdgeS003G019082P06AtanDown ^ 2) = N3.frac (53658286190846359201) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G019082P06AtanDown ^ 2)) = N3.frac (-53658286190846359201) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (53658286190846359201) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G019082P06AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS003G019082P06AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS003G019082P06AtanH5_exact : hsum (-q11EdgeS003G019082P06AtanDown ^ 2) 5 1 = q11EdgeS003G019082P06AtanH5 := by
  have hBridge1 : q11EdgeS003G019082P06AtanDown = N3.frac (-7325181649) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-7325181649 : Int) * (-7325181649 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (53658286190846359201 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS003G019082P06AtanDown * q11EdgeS003G019082P06AtanDown) = N3.frac (53658286190846359201) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G019082P06AtanDown ^ 2) = (q11EdgeS003G019082P06AtanDown * q11EdgeS003G019082P06AtanDown) := pow_two q11EdgeS003G019082P06AtanDown
  have hBridge8 : (q11EdgeS003G019082P06AtanDown ^ 2) = N3.frac (53658286190846359201) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G019082P06AtanDown ^ 2)) = N3.frac (-53658286190846359201) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (53658286190846359201) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G019082P06AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G019082P06AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-53658286190846359201 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS003G019082P06AtanDown ^ 2)) * q11EdgeS003G019082P06AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G019082P06AtanDown ^ 2)) * q11EdgeS003G019082P06AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G019082P06AtanDown ^ 2)) * q11EdgeS003G019082P06AtanH6)) = q11EdgeS003G019082P06AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G019082P06AtanDown ^ 2) 5 0 q11EdgeS003G019082P06AtanH6 q11EdgeS003G019082P06AtanH5 q11EdgeS003G019082P06AtanH6_exact hBridge33
private theorem root158SharedFracBridge_93aaade0b65a948e : q11EdgeS003G019082P06AtanH4 = N3.frac (830653576409339940377687) (((99 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS003G019082P06AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G019082P06AtanH4_exact : hsum (-q11EdgeS003G019082P06AtanDown ^ 2) 4 2 = q11EdgeS003G019082P06AtanH4 := by
  have hBridge1 : q11EdgeS003G019082P06AtanDown = N3.frac (-7325181649) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-7325181649 : Int) * (-7325181649 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (53658286190846359201 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS003G019082P06AtanDown * q11EdgeS003G019082P06AtanDown) = N3.frac (53658286190846359201) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G019082P06AtanDown ^ 2) = (q11EdgeS003G019082P06AtanDown * q11EdgeS003G019082P06AtanDown) := pow_two q11EdgeS003G019082P06AtanDown
  have hBridge8 : (q11EdgeS003G019082P06AtanDown ^ 2) = N3.frac (53658286190846359201) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G019082P06AtanDown ^ 2)) = N3.frac (-53658286190846359201) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (53658286190846359201) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G019082P06AtanH4 = N3.frac (830653576409339940377687) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_93aaade0b65a948e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G019082P06AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-53658286190846359201 : Int) * (1 : Int) * (((11 * 2 ^ 76 : Nat) : Int) : Int) = (-53658286190846359201 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS003G019082P06AtanDown ^ 2)) * q11EdgeS003G019082P06AtanH5) = N3.frac (-53658286190846359201) (((11 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 76 : Nat) : Int) + (-53658286190846359201 : Int) * 9) * (((99 * 2 ^ 76 : Nat) : Int) : Int) = (830653576409339940377687 : Int) * 9 * ((11 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G019082P06AtanDown ^ 2)) * q11EdgeS003G019082P06AtanH5)) = N3.frac (830653576409339940377687) (((99 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (830653576409339940377687 : Int) * ((99 * 2 ^ 76 : Nat) : Int) = (830653576409339940377687 : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G019082P06AtanDown ^ 2)) * q11EdgeS003G019082P06AtanH5)) = q11EdgeS003G019082P06AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G019082P06AtanDown ^ 2) 4 1 q11EdgeS003G019082P06AtanH5 q11EdgeS003G019082P06AtanH4 q11EdgeS003G019082P06AtanH5_exact hBridge33
private theorem root158SharedFracBridge_989a1492ab502e95 : q11EdgeS003G019082P06AtanH3 = N3.frac (564878086180261155914232096432040248169914826495) (((693 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS003G019082P06AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G019082P06AtanH3_exact : hsum (-q11EdgeS003G019082P06AtanDown ^ 2) 3 3 = q11EdgeS003G019082P06AtanH3 := by
  have hBridge1 : q11EdgeS003G019082P06AtanDown = N3.frac (-7325181649) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-7325181649 : Int) * (-7325181649 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (53658286190846359201 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS003G019082P06AtanDown * q11EdgeS003G019082P06AtanDown) = N3.frac (53658286190846359201) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G019082P06AtanDown ^ 2) = (q11EdgeS003G019082P06AtanDown * q11EdgeS003G019082P06AtanDown) := pow_two q11EdgeS003G019082P06AtanDown
  have hBridge8 : (q11EdgeS003G019082P06AtanDown ^ 2) = N3.frac (53658286190846359201) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G019082P06AtanDown ^ 2)) = N3.frac (-53658286190846359201) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (53658286190846359201) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G019082P06AtanH3 = N3.frac (564878086180261155914232096432040248169914826495) (((693 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_989a1492ab502e95
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G019082P06AtanH4 = N3.frac (830653576409339940377687) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_93aaade0b65a948e
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-53658286190846359201 : Int) * (830653576409339940377687 : Int) * (((99 * 2 ^ 152 : Nat) : Int) : Int) = (-44571447328422426407021067137117976807548087 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G019082P06AtanDown ^ 2)) * q11EdgeS003G019082P06AtanH4) = N3.frac (-44571447328422426407021067137117976807548087) (((99 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 152 : Nat) : Int) + (-44571447328422426407021067137117976807548087 : Int) * 7) * (((693 * 2 ^ 152 : Nat) : Int) : Int) = (564878086180261155914232096432040248169914826495 : Int) * 7 * ((99 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G019082P06AtanDown ^ 2)) * q11EdgeS003G019082P06AtanH4)) = N3.frac (564878086180261155914232096432040248169914826495) (((693 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (564878086180261155914232096432040248169914826495 : Int) * ((693 * 2 ^ 152 : Nat) : Int) = (564878086180261155914232096432040248169914826495 : Int) * ((693 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G019082P06AtanDown ^ 2)) * q11EdgeS003G019082P06AtanH4)) = q11EdgeS003G019082P06AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G019082P06AtanDown ^ 2) 3 2 q11EdgeS003G019082P06AtanH4 q11EdgeS003G019082P06AtanH3 q11EdgeS003G019082P06AtanH4_exact hBridge33
private theorem root158SharedFracBridge_108fa548c2947f70 : q11EdgeS003G019082P06AtanH2 = N3.frac (298780336695310303909274523225382039912170833906913698493332628634154533) (((3465 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS003G019082P06AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G019082P06AtanH2_exact : hsum (-q11EdgeS003G019082P06AtanDown ^ 2) 2 4 = q11EdgeS003G019082P06AtanH2 := by
  have hBridge1 : q11EdgeS003G019082P06AtanDown = N3.frac (-7325181649) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-7325181649 : Int) * (-7325181649 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (53658286190846359201 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS003G019082P06AtanDown * q11EdgeS003G019082P06AtanDown) = N3.frac (53658286190846359201) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G019082P06AtanDown ^ 2) = (q11EdgeS003G019082P06AtanDown * q11EdgeS003G019082P06AtanDown) := pow_two q11EdgeS003G019082P06AtanDown
  have hBridge8 : (q11EdgeS003G019082P06AtanDown ^ 2) = N3.frac (53658286190846359201) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G019082P06AtanDown ^ 2)) = N3.frac (-53658286190846359201) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (53658286190846359201) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G019082P06AtanH2 = N3.frac (298780336695310303909274523225382039912170833906913698493332628634154533) (((3465 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_108fa548c2947f70
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G019082P06AtanH3 = N3.frac (564878086180261155914232096432040248169914826495) (((693 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_989a1492ab502e95
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-53658286190846359201 : Int) * (564878086180261155914232096432040248169914826495 : Int) * (((693 * 2 ^ 228 : Nat) : Int) : Int) = (-30310390011198026798668011898324999423564690043233835428840361830495 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((693 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G019082P06AtanDown ^ 2)) * q11EdgeS003G019082P06AtanH3) = N3.frac (-30310390011198026798668011898324999423564690043233835428840361830495) (((693 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 228 : Nat) : Int) + (-30310390011198026798668011898324999423564690043233835428840361830495 : Int) * 5) * (((3465 * 2 ^ 228 : Nat) : Int) : Int) = (298780336695310303909274523225382039912170833906913698493332628634154533 : Int) * 5 * ((693 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G019082P06AtanDown ^ 2)) * q11EdgeS003G019082P06AtanH3)) = N3.frac (298780336695310303909274523225382039912170833906913698493332628634154533) (((3465 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (298780336695310303909274523225382039912170833906913698493332628634154533 : Int) * ((3465 * 2 ^ 228 : Nat) : Int) = (298780336695310303909274523225382039912170833906913698493332628634154533 : Int) * ((3465 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G019082P06AtanDown ^ 2)) * q11EdgeS003G019082P06AtanH3)) = q11EdgeS003G019082P06AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G019082P06AtanDown ^ 2) 2 3 q11EdgeS003G019082P06AtanH3 q11EdgeS003G019082P06AtanH2 q11EdgeS003G019082P06AtanH3_exact hBridge33
private theorem root158SharedFracBridge_1b348547c9fc699c : q11EdgeS003G019082P06AtanH1 = N3.frac (37628392801846708479635816639833541344099475959590333965685327930888617194978664498247323100347) (((3465 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS003G019082P06AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G019082P06AtanH1_exact : hsum (-q11EdgeS003G019082P06AtanDown ^ 2) 1 5 = q11EdgeS003G019082P06AtanH1 := by
  have hBridge1 : q11EdgeS003G019082P06AtanDown = N3.frac (-7325181649) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-7325181649 : Int) * (-7325181649 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (53658286190846359201 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS003G019082P06AtanDown * q11EdgeS003G019082P06AtanDown) = N3.frac (53658286190846359201) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G019082P06AtanDown ^ 2) = (q11EdgeS003G019082P06AtanDown * q11EdgeS003G019082P06AtanDown) := pow_two q11EdgeS003G019082P06AtanDown
  have hBridge8 : (q11EdgeS003G019082P06AtanDown ^ 2) = N3.frac (53658286190846359201) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G019082P06AtanDown ^ 2)) = N3.frac (-53658286190846359201) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (53658286190846359201) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G019082P06AtanH1 = N3.frac (37628392801846708479635816639833541344099475959590333965685327930888617194978664498247323100347) (((3465 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_1b348547c9fc699c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G019082P06AtanH2 = N3.frac (298780336695310303909274523225382039912170833906913698493332628634154533) (((3465 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_108fa548c2947f70
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-53658286190846359201 : Int) * (298780336695310303909274523225382039912170833906913698493332628634154533 : Int) * (((3465 * 2 ^ 304 : Nat) : Int) : Int) = (-16032040814594394605059681971767072131659955356167946070547573180349224647797832021860408133 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((3465 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G019082P06AtanDown ^ 2)) * q11EdgeS003G019082P06AtanH2) = N3.frac (-16032040814594394605059681971767072131659955356167946070547573180349224647797832021860408133) (((3465 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 304 : Nat) : Int) + (-16032040814594394605059681971767072131659955356167946070547573180349224647797832021860408133 : Int) * 3) * (((3465 * 2 ^ 304 : Nat) : Int) : Int) = (37628392801846708479635816639833541344099475959590333965685327930888617194978664498247323100347 : Int) * 3 * ((3465 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G019082P06AtanDown ^ 2)) * q11EdgeS003G019082P06AtanH2)) = N3.frac (37628392801846708479635816639833541344099475959590333965685327930888617194978664498247323100347) (((3465 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (37628392801846708479635816639833541344099475959590333965685327930888617194978664498247323100347 : Int) * ((3465 * 2 ^ 304 : Nat) : Int) = (37628392801846708479635816639833541344099475959590333965685327930888617194978664498247323100347 : Int) * ((3465 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G019082P06AtanDown ^ 2)) * q11EdgeS003G019082P06AtanH2)) = q11EdgeS003G019082P06AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G019082P06AtanDown ^ 2) 1 4 q11EdgeS003G019082P06AtanH2 q11EdgeS003G019082P06AtanH1 q11EdgeS003G019082P06AtanH2_exact hBridge33
private theorem root158SharedFracBridge_48f4238994ceab17 : q11EdgeS003G019082P06AtanH0 = N3.frac (8530977891836816330628603138119603507852635876790479578513926191808021978581838142950541951203497942377597845621077093) (((3465 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS003G019082P06AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G019082P06AtanH0_exact : hsum (-q11EdgeS003G019082P06AtanDown ^ 2) 0 6 = q11EdgeS003G019082P06AtanH0 := by
  have hBridge1 : q11EdgeS003G019082P06AtanDown = N3.frac (-7325181649) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-7325181649 : Int) * (-7325181649 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (53658286190846359201 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS003G019082P06AtanDown * q11EdgeS003G019082P06AtanDown) = N3.frac (53658286190846359201) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G019082P06AtanDown ^ 2) = (q11EdgeS003G019082P06AtanDown * q11EdgeS003G019082P06AtanDown) := pow_two q11EdgeS003G019082P06AtanDown
  have hBridge8 : (q11EdgeS003G019082P06AtanDown ^ 2) = N3.frac (53658286190846359201) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G019082P06AtanDown ^ 2)) = N3.frac (-53658286190846359201) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (53658286190846359201) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G019082P06AtanH0 = N3.frac (8530977891836816330628603138119603507852635876790479578513926191808021978581838142950541951203497942377597845621077093) (((3465 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_48f4238994ceab17
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G019082P06AtanH1 = N3.frac (37628392801846708479635816639833541344099475959590333965685327930888617194978664498247323100347) (((3465 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_1b348547c9fc699c
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-53658286190846359201 : Int) * (37628392801846708479635816639833541344099475959590333965685327930888617194978664498247323100347 : Int) * (((3465 * 2 ^ 380 : Nat) : Int) : Int) = (-2019075069863073780576483567747856809945158969693715513626098548942142558026530083860084620016601084587528529742747 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((3465 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G019082P06AtanDown ^ 2)) * q11EdgeS003G019082P06AtanH1) = N3.frac (-2019075069863073780576483567747856809945158969693715513626098548942142558026530083860084620016601084587528529742747) (((3465 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 380 : Nat) : Int) + (-2019075069863073780576483567747856809945158969693715513626098548942142558026530083860084620016601084587528529742747 : Int) * 1) * (((3465 * 2 ^ 380 : Nat) : Int) : Int) = (8530977891836816330628603138119603507852635876790479578513926191808021978581838142950541951203497942377597845621077093 : Int) * 1 * ((3465 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G019082P06AtanDown ^ 2)) * q11EdgeS003G019082P06AtanH1)) = N3.frac (8530977891836816330628603138119603507852635876790479578513926191808021978581838142950541951203497942377597845621077093) (((3465 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8530977891836816330628603138119603507852635876790479578513926191808021978581838142950541951203497942377597845621077093 : Int) * ((3465 * 2 ^ 380 : Nat) : Int) = (8530977891836816330628603138119603507852635876790479578513926191808021978581838142950541951203497942377597845621077093 : Int) * ((3465 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G019082P06AtanDown ^ 2)) * q11EdgeS003G019082P06AtanH1)) = q11EdgeS003G019082P06AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G019082P06AtanDown ^ 2) 0 5 q11EdgeS003G019082P06AtanH1 q11EdgeS003G019082P06AtanH0 q11EdgeS003G019082P06AtanH1_exact hBridge33
theorem q11EdgeS003G019082P06AtanP0_exact : (q11EdgeS003G019082P06AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS003G019082P06AtanP0 := by
  have hBridge1 : q11EdgeS003G019082P06AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G019082P06AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_e63167709d7aa71a : q11EdgeS003G019082P06AtanP1 = N3.frac (53658286190846359201) (((1 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS003G019082P06AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G019082P06AtanP1_exact : (q11EdgeS003G019082P06AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS003G019082P06AtanP1 := by
  have hBridge1 : q11EdgeS003G019082P06AtanP1 = N3.frac (53658286190846359201) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_e63167709d7aa71a
  have hBridge2 : q11EdgeS003G019082P06AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G019082P06AtanDown = N3.frac (-7325181649) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-7325181649 : Int) * (-7325181649 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (53658286190846359201 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS003G019082P06AtanDown * q11EdgeS003G019082P06AtanDown) = N3.frac (53658286190846359201) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G019082P06AtanDown ^ 2) = (q11EdgeS003G019082P06AtanDown * q11EdgeS003G019082P06AtanDown) := pow_two q11EdgeS003G019082P06AtanDown
  have hBridge10 : (q11EdgeS003G019082P06AtanDown ^ 2) = N3.frac (53658286190846359201) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (53658286190846359201 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (53658286190846359201 : Int) * 1 * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G019082P06AtanP0 * (q11EdgeS003G019082P06AtanDown ^ 2)) = N3.frac (53658286190846359201) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (53658286190846359201 : Int) * ((1 * 2 ^ 76 : Nat) : Int) = (53658286190846359201 : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G019082P06AtanP0 * (q11EdgeS003G019082P06AtanDown ^ 2)) = q11EdgeS003G019082P06AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G019082P06AtanDown ^ 2) 0 q11EdgeS003G019082P06AtanP0 q11EdgeS003G019082P06AtanP1 q11EdgeS003G019082P06AtanP0_exact hBridge19
private theorem root158SharedFracBridge_cc250f9f7be319ed : q11EdgeS003G019082P06AtanP2 = N3.frac (2879211676938773084554311792277117358401) (((1 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS003G019082P06AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G019082P06AtanP2_exact : (q11EdgeS003G019082P06AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS003G019082P06AtanP2 := by
  have hBridge1 : q11EdgeS003G019082P06AtanP2 = N3.frac (2879211676938773084554311792277117358401) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_cc250f9f7be319ed
  have hBridge2 : q11EdgeS003G019082P06AtanP1 = N3.frac (53658286190846359201) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_e63167709d7aa71a
  have hBridge3 : q11EdgeS003G019082P06AtanDown = N3.frac (-7325181649) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-7325181649 : Int) * (-7325181649 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (53658286190846359201 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS003G019082P06AtanDown * q11EdgeS003G019082P06AtanDown) = N3.frac (53658286190846359201) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G019082P06AtanDown ^ 2) = (q11EdgeS003G019082P06AtanDown * q11EdgeS003G019082P06AtanDown) := pow_two q11EdgeS003G019082P06AtanDown
  have hBridge10 : (q11EdgeS003G019082P06AtanDown ^ 2) = N3.frac (53658286190846359201) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (53658286190846359201 : Int) * (53658286190846359201 : Int) * (((1 * 2 ^ 152 : Nat) : Int) : Int) = (2879211676938773084554311792277117358401 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G019082P06AtanP1 * (q11EdgeS003G019082P06AtanDown ^ 2)) = N3.frac (2879211676938773084554311792277117358401) (((1 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2879211676938773084554311792277117358401 : Int) * ((1 * 2 ^ 152 : Nat) : Int) = (2879211676938773084554311792277117358401 : Int) * ((1 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G019082P06AtanP1 * (q11EdgeS003G019082P06AtanDown ^ 2)) = q11EdgeS003G019082P06AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G019082P06AtanDown ^ 2) 1 q11EdgeS003G019082P06AtanP1 q11EdgeS003G019082P06AtanP2 q11EdgeS003G019082P06AtanP1_exact hBridge19
private theorem root158SharedFracBridge_446a38ea1974c296 : q11EdgeS003G019082P06AtanP3 = N3.frac (154493564165207356572888100862261087774914197800229500997601) (((1 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS003G019082P06AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G019082P06AtanP3_exact : (q11EdgeS003G019082P06AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS003G019082P06AtanP3 := by
  have hBridge1 : q11EdgeS003G019082P06AtanP3 = N3.frac (154493564165207356572888100862261087774914197800229500997601) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_446a38ea1974c296
  have hBridge2 : q11EdgeS003G019082P06AtanP2 = N3.frac (2879211676938773084554311792277117358401) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_cc250f9f7be319ed
  have hBridge3 : q11EdgeS003G019082P06AtanDown = N3.frac (-7325181649) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-7325181649 : Int) * (-7325181649 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (53658286190846359201 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS003G019082P06AtanDown * q11EdgeS003G019082P06AtanDown) = N3.frac (53658286190846359201) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G019082P06AtanDown ^ 2) = (q11EdgeS003G019082P06AtanDown * q11EdgeS003G019082P06AtanDown) := pow_two q11EdgeS003G019082P06AtanDown
  have hBridge10 : (q11EdgeS003G019082P06AtanDown ^ 2) = N3.frac (53658286190846359201) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2879211676938773084554311792277117358401 : Int) * (53658286190846359201 : Int) * (((1 * 2 ^ 228 : Nat) : Int) : Int) = (154493564165207356572888100862261087774914197800229500997601 : Int) * ((1 * 2 ^ 152 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G019082P06AtanP2 * (q11EdgeS003G019082P06AtanDown ^ 2)) = N3.frac (154493564165207356572888100862261087774914197800229500997601) (((1 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (154493564165207356572888100862261087774914197800229500997601 : Int) * ((1 * 2 ^ 228 : Nat) : Int) = (154493564165207356572888100862261087774914197800229500997601 : Int) * ((1 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G019082P06AtanP2 * (q11EdgeS003G019082P06AtanDown ^ 2)) = q11EdgeS003G019082P06AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G019082P06AtanDown ^ 2) 2 q11EdgeS003G019082P06AtanP2 q11EdgeS003G019082P06AtanP3 q11EdgeS003G019082P06AtanP2_exact hBridge19
private theorem root158SharedFracBridge_2063ae5212577ba1 : q11EdgeS003G019082P06AtanP4 = N3.frac (8289859880620581829207914441221142889635247033561550260503923159511148285276801) (((1 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS003G019082P06AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G019082P06AtanP4_exact : (q11EdgeS003G019082P06AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS003G019082P06AtanP4 := by
  have hBridge1 : q11EdgeS003G019082P06AtanP4 = N3.frac (8289859880620581829207914441221142889635247033561550260503923159511148285276801) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_2063ae5212577ba1
  have hBridge2 : q11EdgeS003G019082P06AtanP3 = N3.frac (154493564165207356572888100862261087774914197800229500997601) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_446a38ea1974c296
  have hBridge3 : q11EdgeS003G019082P06AtanDown = N3.frac (-7325181649) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-7325181649 : Int) * (-7325181649 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (53658286190846359201 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS003G019082P06AtanDown * q11EdgeS003G019082P06AtanDown) = N3.frac (53658286190846359201) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G019082P06AtanDown ^ 2) = (q11EdgeS003G019082P06AtanDown * q11EdgeS003G019082P06AtanDown) := pow_two q11EdgeS003G019082P06AtanDown
  have hBridge10 : (q11EdgeS003G019082P06AtanDown ^ 2) = N3.frac (53658286190846359201) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (154493564165207356572888100862261087774914197800229500997601 : Int) * (53658286190846359201 : Int) * (((1 * 2 ^ 304 : Nat) : Int) : Int) = (8289859880620581829207914441221142889635247033561550260503923159511148285276801 : Int) * ((1 * 2 ^ 228 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G019082P06AtanP3 * (q11EdgeS003G019082P06AtanDown ^ 2)) = N3.frac (8289859880620581829207914441221142889635247033561550260503923159511148285276801) (((1 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (8289859880620581829207914441221142889635247033561550260503923159511148285276801 : Int) * ((1 * 2 ^ 304 : Nat) : Int) = (8289859880620581829207914441221142889635247033561550260503923159511148285276801 : Int) * ((1 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G019082P06AtanP3 * (q11EdgeS003G019082P06AtanDown ^ 2)) = q11EdgeS003G019082P06AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G019082P06AtanDown ^ 2) 3 q11EdgeS003G019082P06AtanP3 q11EdgeS003G019082P06AtanP4 q11EdgeS003G019082P06AtanP3_exact hBridge19
private theorem root158SharedFracBridge_b0780c8ad036330f : q11EdgeS003G019082P06AtanP5 = N3.frac (444819673956354613780915965121201547180279957998572717718951336373619657449559602438997583358196001) (((1 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS003G019082P06AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G019082P06AtanP5_exact : (q11EdgeS003G019082P06AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS003G019082P06AtanP5 := by
  have hBridge1 : q11EdgeS003G019082P06AtanP5 = N3.frac (444819673956354613780915965121201547180279957998572717718951336373619657449559602438997583358196001) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_b0780c8ad036330f
  have hBridge2 : q11EdgeS003G019082P06AtanP4 = N3.frac (8289859880620581829207914441221142889635247033561550260503923159511148285276801) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_2063ae5212577ba1
  have hBridge3 : q11EdgeS003G019082P06AtanDown = N3.frac (-7325181649) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-7325181649 : Int) * (-7325181649 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (53658286190846359201 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS003G019082P06AtanDown * q11EdgeS003G019082P06AtanDown) = N3.frac (53658286190846359201) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G019082P06AtanDown ^ 2) = (q11EdgeS003G019082P06AtanDown * q11EdgeS003G019082P06AtanDown) := pow_two q11EdgeS003G019082P06AtanDown
  have hBridge10 : (q11EdgeS003G019082P06AtanDown ^ 2) = N3.frac (53658286190846359201) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (8289859880620581829207914441221142889635247033561550260503923159511148285276801 : Int) * (53658286190846359201 : Int) * (((1 * 2 ^ 380 : Nat) : Int) : Int) = (444819673956354613780915965121201547180279957998572717718951336373619657449559602438997583358196001 : Int) * ((1 * 2 ^ 304 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G019082P06AtanP4 * (q11EdgeS003G019082P06AtanDown ^ 2)) = N3.frac (444819673956354613780915965121201547180279957998572717718951336373619657449559602438997583358196001) (((1 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (444819673956354613780915965121201547180279957998572717718951336373619657449559602438997583358196001 : Int) * ((1 * 2 ^ 380 : Nat) : Int) = (444819673956354613780915965121201547180279957998572717718951336373619657449559602438997583358196001 : Int) * ((1 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G019082P06AtanP4 * (q11EdgeS003G019082P06AtanDown ^ 2)) = q11EdgeS003G019082P06AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G019082P06AtanDown ^ 2) 4 q11EdgeS003G019082P06AtanP4 q11EdgeS003G019082P06AtanP5 q11EdgeS003G019082P06AtanP4_exact hBridge19
private theorem root158SharedFracBridge_ab91970634ae5b68 : q11EdgeS003G019082P06AtanP6 = N3.frac (23868261368469042659222087616605770280558373520240060047097560358327650541249293607891257307474609949663499854207755201) (((1 * 2 ^ 456 : Nat) : Int)) := by simp only [q11EdgeS003G019082P06AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G019082P06AtanP6_exact : (q11EdgeS003G019082P06AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS003G019082P06AtanP6 := by
  have hBridge1 : q11EdgeS003G019082P06AtanP6 = N3.frac (23868261368469042659222087616605770280558373520240060047097560358327650541249293607891257307474609949663499854207755201) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_ab91970634ae5b68
  have hBridge2 : q11EdgeS003G019082P06AtanP5 = N3.frac (444819673956354613780915965121201547180279957998572717718951336373619657449559602438997583358196001) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_b0780c8ad036330f
  have hBridge3 : q11EdgeS003G019082P06AtanDown = N3.frac (-7325181649) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-7325181649 : Int) * (-7325181649 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (53658286190846359201 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS003G019082P06AtanDown * q11EdgeS003G019082P06AtanDown) = N3.frac (53658286190846359201) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G019082P06AtanDown ^ 2) = (q11EdgeS003G019082P06AtanDown * q11EdgeS003G019082P06AtanDown) := pow_two q11EdgeS003G019082P06AtanDown
  have hBridge10 : (q11EdgeS003G019082P06AtanDown ^ 2) = N3.frac (53658286190846359201) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (444819673956354613780915965121201547180279957998572717718951336373619657449559602438997583358196001 : Int) * (53658286190846359201 : Int) * (((1 * 2 ^ 456 : Nat) : Int) : Int) = (23868261368469042659222087616605770280558373520240060047097560358327650541249293607891257307474609949663499854207755201 : Int) * ((1 * 2 ^ 380 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G019082P06AtanP5 * (q11EdgeS003G019082P06AtanDown ^ 2)) = N3.frac (23868261368469042659222087616605770280558373520240060047097560358327650541249293607891257307474609949663499854207755201) (((1 * 2 ^ 456 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (23868261368469042659222087616605770280558373520240060047097560358327650541249293607891257307474609949663499854207755201 : Int) * ((1 * 2 ^ 456 : Nat) : Int) = (23868261368469042659222087616605770280558373520240060047097560358327650541249293607891257307474609949663499854207755201 : Int) * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G019082P06AtanP5 * (q11EdgeS003G019082P06AtanDown ^ 2)) = q11EdgeS003G019082P06AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G019082P06AtanDown ^ 2) 5 q11EdgeS003G019082P06AtanP5 q11EdgeS003G019082P06AtanP6 q11EdgeS003G019082P06AtanP5_exact hBridge19
def q11EdgeS003G019082P06AtanSeries : QI := ⟨((-61381887370525879277402766430303106559945870070529121685157029360114766363847767158990658510139253902574465707997070157686062611465034785511591537143961 : Rat) / (45045 * 2 ^ 494)), ((-61381887368430490454693810540999245685174012206537005077901049320747076274167501892867329324327517641812556385572645467474404344223909764013773837963111 : Rat) / (45045 * 2 ^ 494))⟩
def q11EdgeS003G019082P06AtanShifted : QI := ⟨((47972252476828312096034700339402738578896174758370818579656204094428968669729722741894123458980241546311715836591303803016687225229819222482724294146909415260006059191 : Rat) / (4295825958251953125 * 2 ^ 494)), ((47972252477028143946784361273583967629435440574407719264620235082120180180364274231819021847380987312680516237165516899056086000444497104935153701072637162730406343497 : Rat) / (4295825958251953125 * 2 ^ 494))⟩
def q11EdgeS003G019082P06AtanPositive : QI := ⟨((297159099745839120353397632983767765472907534772812084037187739594259636861162485222917180328532575335119285976709733535971829469257569307738793096456448475546601589943 : Rat) / (4295825958251953125 * 2 ^ 494)), ((297159099746038952205245881132394181008310738457724243911545876858016032945941183003828991763614073776162455036756563787018215776600089075568765113260875760607797506889 : Rat) / (4295825958251953125 * 2 ^ 494))⟩
def q11EdgeS003G019082P06AtanValue : QI := ⟨((371761432745 : Rat) / 274877906944), ((743522865491 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_f0483ebbb06fe189 : q11EdgeS003G019082P06AtanSeries.lo = N3.frac (-61381887370525879277402766430303106559945870070529121685157029360114766363847767158990658510139253902574465707997070157686062611465034785511591537143961) (((45045 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS003G019082P06AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_e83182bd54b9c6b9 : q11EdgeS003G019082P06AtanSeries.hi = N3.frac (-61381887368430490454693810540999245685174012206537005077901049320747076274167501892867329324327517641812556385572645467474404344223909764013773837963111) (((45045 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS003G019082P06AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G019082P06AtanSeries_exact : atser q11EdgeS003G019082P06AtanRatio = q11EdgeS003G019082P06AtanSeries := by
  refine q11Atser082_exact q11EdgeS003G019082P06AtanRatio q11EdgeS003G019082P06AtanDown q11EdgeS003G019082P06AtanUp q11EdgeS003G019082P06AtanH0 q11EdgeS003G019082P06AtanP6 q11EdgeS003G019082P06AtanSeries
    q11EdgeS003G019082P06AtanDown_exact q11EdgeS003G019082P06AtanUp_exact q11EdgeS003G019082P06AtanH0_exact q11EdgeS003G019082P06AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G019082P06AtanDown = N3.frac (-7325181649) (274877906944) := rfl
  have hBridge5 : q11EdgeS003G019082P06AtanUp = N3.frac (-29300726595) (1099511627776) := rfl
  have hBridge6 : q11EdgeS003G019082P06AtanH0 = N3.frac (8530977891836816330628603138119603507852635876790479578513926191808021978581838142950541951203497942377597845621077093) (((3465 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_48f4238994ceab17
  have hBridge7 : q11EdgeS003G019082P06AtanP6 = N3.frac (23868261368469042659222087616605770280558373520240060047097560358327650541249293607891257307474609949663499854207755201) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_ab91970634ae5b68
  have hInt8 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-7325181649 : Int) * 1 < (0 : Int) * 274877906944 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7325181648 rfl
  have hBridge11 : q11EdgeS003G019082P06AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (-7325181649 : Int) * (8530977891836816330628603138119603507852635876790479578513926191808021978581838142950541951203497942377597845621077093 : Int) * (((3465 * 2 ^ 418 : Nat) : Int) : Int) = (-62490962701307753887704160341857531982878155720944646026439466831172576728496351809429548615560516592113639167445448929257866357 : Int) * 274877906944 * ((3465 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS003G019082P06AtanDown * q11EdgeS003G019082P06AtanH0) = N3.frac (-62490962701307753887704160341857531982878155720944646026439466831172576728496351809429548615560516592113639167445448929257866357) (((3465 * 2 ^ 418 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS003G019082P06AtanDown) = N3.frac (7325181649) (274877906944) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-7325181649) (274877906944))
  have hInt18 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (7325181649 : Int) * (23868261368469042659222087616605770280558373520240060047097560358327650541249293607891257307474609949663499854207755201 : Int) * (((1 * 2 ^ 494 : Nat) : Int) : Int) = (174839350169845058511931796824630736126655779183750017931657124849491570074044243070738039616250163336707882857156823831849506449 : Int) * 274877906944 * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS003G019082P06AtanDown) * q11EdgeS003G019082P06AtanP6) = N3.frac (174839350169845058511931796824630736126655779183750017931657124849491570074044243070738039616250163336707882857156823831849506449) (((1 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (174839350169845058511931796824630736126655779183750017931657124849491570074044243070738039616250163336707882857156823831849506449 : Int) * 1 * (((13 * 2 ^ 494 : Nat) : Int) : Int) = (174839350169845058511931796824630736126655779183750017931657124849491570074044243070738039616250163336707882857156823831849506449 : Int) * ((1 * 2 ^ 494 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS003G019082P06AtanDown) * q11EdgeS003G019082P06AtanP6) / (13 : Rat)) = N3.frac (174839350169845058511931796824630736126655779183750017931657124849491570074044243070738039616250163336707882857156823831849506449) (((13 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((3465 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt33 : ((-62490962701307753887704160341857531982878155720944646026439466831172576728496351809429548615560516592113639167445448929257866357 : Int) * ((13 * 2 ^ 494 : Nat) : Int) - (174839350169845058511931796824630736126655779183750017931657124849491570074044243070738039616250163336707882857156823831849506449 : Int) * ((3465 * 2 ^ 418 : Nat) : Int)) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (-61381887370525879277402766430303106559945870070529121685157029360114766363847767158990658510139253902574465707997070157686062611465034785511591537143961 : Int) * ((3465 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS003G019082P06AtanDown * q11EdgeS003G019082P06AtanH0) - (((-q11EdgeS003G019082P06AtanDown) * q11EdgeS003G019082P06AtanP6) / (13 : Rat))) = N3.frac (-61381887370525879277402766430303106559945870070529121685157029360114766363847767158990658510139253902574465707997070157686062611465034785511591537143961) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((3465 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt36 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt38 : ((-62490962701307753887704160341857531982878155720944646026439466831172576728496351809429548615560516592113639167445448929257866357 : Int) * ((13 * 2 ^ 494 : Nat) : Int) + (174839350169845058511931796824630736126655779183750017931657124849491570074044243070738039616250163336707882857156823831849506449 : Int) * ((3465 * 2 ^ 418 : Nat) : Int)) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (-61381887370525879276191129733626080304458182718534430683799304810371378739581383283783681929526127298094251093456456525762676983264937996356874457452391 : Int) * ((3465 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS003G019082P06AtanDown * q11EdgeS003G019082P06AtanH0) + (((-q11EdgeS003G019082P06AtanDown) * q11EdgeS003G019082P06AtanP6) / (13 : Rat))) = N3.frac (-61381887370525879276191129733626080304458182718534430683799304810371378739581383283783681929526127298094251093456456525762676983264937996356874457452391) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-29300726595 : Int) * 274877906944 - (-7325181649 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge44 : (q11EdgeS003G019082P06AtanUp - q11EdgeS003G019082P06AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt48 : ((-61381887370525879276191129733626080304458182718534430683799304810371378739581383283783681929526127298094251093456456525762676983264937996356874457452391 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 494 : Nat) : Int)) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (-61381887368430490454693810540999245685174012206537005077901049320747076274167501892867329324327517641812556385572645467474404344223909764013773837963111 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS003G019082P06AtanDown * q11EdgeS003G019082P06AtanH0) + (((-q11EdgeS003G019082P06AtanDown) * q11EdgeS003G019082P06AtanP6) / (13 : Rat))) + (q11EdgeS003G019082P06AtanUp - q11EdgeS003G019082P06AtanDown)) = N3.frac (-61381887368430490454693810540999245685174012206537005077901049320747076274167501892867329324327517641812556385572645467474404344223909764013773837963111) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS003G019082P06AtanSeries.lo = N3.frac (-61381887370525879277402766430303106559945870070529121685157029360114766363847767158990658510139253902574465707997070157686062611465034785511591537143961) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_f0483ebbb06fe189
  have hBridge53 : q11EdgeS003G019082P06AtanSeries.hi = N3.frac (-61381887368430490454693810540999245685174012206537005077901049320747076274167501892867329324327517641812556385572645467474404344223909764013773837963111) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_e83182bd54b9c6b9
  have hInt54 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt56 : (-61381887370525879277402766430303106559945870070529121685157029360114766363847767158990658510139253902574465707997070157686062611465034785511591537143961 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) = (-61381887370525879277402766430303106559945870070529121685157029360114766363847767158990658510139253902574465707997070157686062611465034785511591537143961 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS003G019082P06AtanDown * q11EdgeS003G019082P06AtanH0) - (((-q11EdgeS003G019082P06AtanDown) * q11EdgeS003G019082P06AtanP6) / (13 : Rat))) = q11EdgeS003G019082P06AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt60 : (-61381887368430490454693810540999245685174012206537005077901049320747076274167501892867329324327517641812556385572645467474404344223909764013773837963111 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) = (-61381887368430490454693810540999245685174012206537005077901049320747076274167501892867329324327517641812556385572645467474404344223909764013773837963111 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS003G019082P06AtanDown * q11EdgeS003G019082P06AtanH0) + (((-q11EdgeS003G019082P06AtanDown) * q11EdgeS003G019082P06AtanP6) / (13 : Rat))) + (q11EdgeS003G019082P06AtanUp - q11EdgeS003G019082P06AtanDown)) = q11EdgeS003G019082P06AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_9b94408e3b5c21fe : q11EdgeS003G019082P06AtanShifted.lo = N3.frac (47972252476828312096034700339402738578896174758370818579656204094428968669729722741894123458980241546311715836591303803016687225229819222482724294146909415260006059191) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS003G019082P06AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_f45774e6a292a5dd : q11EdgeS003G019082P06AtanShifted.hi = N3.frac (47972252477028143946784361273583967629435440574407719264620235082120180180364274231819021847380987312680516237165516899056086000444497104935153701072637162730406343497) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS003G019082P06AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G019082P06AtanShifted_exact : atanS q11EdgeS003G019082P06AtanReduced = q11EdgeS003G019082P06AtanShifted := by
  refine q11AtanS082_exact q11EdgeS003G019082P06AtanReduced q11EdgeS003G019082P06AtanRatio q11EdgeS003G019082P06AtanIndex q11EdgeS003G019082P06AtanSeries q11EdgeS003G019082P06AtanShifted
    q11EdgeS003G019082P06AtanIndex_exact q11EdgeS003G019082P06AtanRatio_exact q11EdgeS003G019082P06AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS003G019082P06AtanSeries.lo = N3.frac (-61381887370525879277402766430303106559945870070529121685157029360114766363847767158990658510139253902574465707997070157686062611465034785511591537143961) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_f0483ebbb06fe189
  have hBridge9 : q11EdgeS003G019082P06AtanSeries.hi = N3.frac (-61381887368430490454693810540999245685174012206537005077901049320747076274167501892867329324327517641812556385572645467474404344223909764013773837963111) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_e83182bd54b9c6b9
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt12 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((244978663126864154172 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) + (-61381887370525879277402766430303106559945870070529121685157029360114766363847767158990658510139253902574465707997070157686062611465034785511591537143961 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) = (47972252476828312096034700339402738578896174758370818579656204094428968669729722741894123458980241546311715836591303803016687225229819222482724294146909415260006059191 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS003G019082P06AtanSeries.lo) = N3.frac (47972252476828312096034700339402738578896174758370818579656204094428968669729722741894123458980241546311715836591303803016687225229819222482724294146909415260006059191) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt17 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((244978663126864154174 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) + (-61381887368430490454693810540999245685174012206537005077901049320747076274167501892867329324327517641812556385572645467474404344223909764013773837963111 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) = (47972252477028143946784361273583967629435440574407719264620235082120180180364274231819021847380987312680516237165516899056086000444497104935153701072637162730406343497 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS003G019082P06AtanSeries.hi) = N3.frac (47972252477028143946784361273583967629435440574407719264620235082120180180364274231819021847380987312680516237165516899056086000444497104935153701072637162730406343497) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS003G019082P06AtanShifted.lo = N3.frac (47972252476828312096034700339402738578896174758370818579656204094428968669729722741894123458980241546311715836591303803016687225229819222482724294146909415260006059191) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_9b94408e3b5c21fe
  have hBridge21 : q11EdgeS003G019082P06AtanShifted.hi = N3.frac (47972252477028143946784361273583967629435440574407719264620235082120180180364274231819021847380987312680516237165516899056086000444497104935153701072637162730406343497) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_f45774e6a292a5dd
  have hInt22 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (47972252476828312096034700339402738578896174758370818579656204094428968669729722741894123458980241546311715836591303803016687225229819222482724294146909415260006059191 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) = (47972252476828312096034700339402738578896174758370818579656204094428968669729722741894123458980241546311715836591303803016687225229819222482724294146909415260006059191 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS003G019082P06AtanSeries.lo) = q11EdgeS003G019082P06AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt27 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt28 : (47972252477028143946784361273583967629435440574407719264620235082120180180364274231819021847380987312680516237165516899056086000444497104935153701072637162730406343497 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) = (47972252477028143946784361273583967629435440574407719264620235082120180180364274231819021847380987312680516237165516899056086000444497104935153701072637162730406343497 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS003G019082P06AtanSeries.hi) = q11EdgeS003G019082P06AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS003G019082P06AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_fa371568dc0c2d20 : q11EdgeS003G019082P06AtanPositive.lo = N3.frac (297159099745839120353397632983767765472907534772812084037187739594259636861162485222917180328532575335119285976709733535971829469257569307738793096456448475546601589943) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS003G019082P06AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_522f06e271c4e2db : q11EdgeS003G019082P06AtanPositive.hi = N3.frac (297159099746038952205245881132394181008310738457724243911545876858016032945941183003828991763614073776162455036756563787018215776600089075568765113260875760607797506889) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS003G019082P06AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G019082P06AtanPositive_exact : atanP q11EdgeS003G019082P06AtanMagnitude = q11EdgeS003G019082P06AtanPositive := by
  refine q11AtanP082_exact q11EdgeS003G019082P06AtanMagnitude q11EdgeS003G019082P06AtanReduced q11EdgeS003G019082P06AtanShifted q11EdgeS003G019082P06AtanPositive
    q11EdgeS003G019082P06AtanReduced_exact q11EdgeS003G019082P06AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G019082P06AtanMagnitude = N3.frac (577361890624174433227) (128101002725000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (128101002725000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 128101002724999999999 rfl
  have hInt7 : (1 : Int) * 128101002725000000000 < (577361890624174433227 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 449260887899174433226 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS003G019082P06AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS003G019082P06AtanShifted.lo = N3.frac (47972252476828312096034700339402738578896174758370818579656204094428968669729722741894123458980241546311715836591303803016687225229819222482724294146909415260006059191) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_9b94408e3b5c21fe
  have hBridge24 : q11EdgeS003G019082P06AtanShifted.hi = N3.frac (47972252477028143946784361273583967629435440574407719264620235082120180180364274231819021847380987312680516237165516899056086000444497104935153701072637162730406343497) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_f45774e6a292a5dd
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt32 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt33 : ((157079632679489661923 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) - (47972252477028143946784361273583967629435440574407719264620235082120180180364274231819021847380987312680516237165516899056086000444497104935153701072637162730406343497 : Int) * 100000000000000000000) * (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) = (297159099745839120353397632983767765472907534772812084037187739594259636861162485222917180328532575335119285976709733535971829469257569307738793096456448475546601589943 : Int) * 100000000000000000000 * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G019082P06AtanShifted.hi) = N3.frac (297159099745839120353397632983767765472907534772812084037187739594259636861162485222917180328532575335119285976709733535971829469257569307738793096456448475546601589943) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt42 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt43 : ((314159265358979323847 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) - (47972252476828312096034700339402738578896174758370818579656204094428968669729722741894123458980241546311715836591303803016687225229819222482724294146909415260006059191 : Int) * 200000000000000000000) * (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) = (297159099746038952205245881132394181008310738457724243911545876858016032945941183003828991763614073776162455036756563787018215776600089075568765113260875760607797506889 : Int) * 200000000000000000000 * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G019082P06AtanShifted.lo) = N3.frac (297159099746038952205245881132394181008310738457724243911545876858016032945941183003828991763614073776162455036756563787018215776600089075568765113260875760607797506889) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS003G019082P06AtanPositive.lo = N3.frac (297159099745839120353397632983767765472907534772812084037187739594259636861162485222917180328532575335119285976709733535971829469257569307738793096456448475546601589943) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_fa371568dc0c2d20
  have hBridge46 : q11EdgeS003G019082P06AtanPositive.hi = N3.frac (297159099746038952205245881132394181008310738457724243911545876858016032945941183003828991763614073776162455036756563787018215776600089075568765113260875760607797506889) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_522f06e271c4e2db
  have hInt47 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt48 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt49 : (297159099745839120353397632983767765472907534772812084037187739594259636861162485222917180328532575335119285976709733535971829469257569307738793096456448475546601589943 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) = (297159099745839120353397632983767765472907534772812084037187739594259636861162485222917180328532575335119285976709733535971829469257569307738793096456448475546601589943 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G019082P06AtanShifted.hi) = q11EdgeS003G019082P06AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt52 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt53 : (297159099746038952205245881132394181008310738457724243911545876858016032945941183003828991763614073776162455036756563787018215776600089075568765113260875760607797506889 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) = (297159099746038952205245881132394181008310738457724243911545876858016032945941183003828991763614073776162455036756563787018215776600089075568765113260875760607797506889 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G019082P06AtanShifted.lo) = q11EdgeS003G019082P06AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS003G019082P06AtanValue_exact : atanI q11EdgeS003G019082P06AtanArgument = q11EdgeS003G019082P06AtanValue := by
  refine q11AtanI082_exact q11EdgeS003G019082P06AtanArgument q11EdgeS003G019082P06AtanMagnitude q11EdgeS003G019082P06AtanPositive q11EdgeS003G019082P06AtanValue
    q11EdgeS003G019082P06AtanMagnitude_exact q11EdgeS003G019082P06AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G019082P06AtanArgument = N3.frac (577361890624174433227) (128101002725000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (128101002725000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 128101002724999999999 rfl
  have hInt7 : (0 : Int) * 128101002725000000000 ≤ (577361890624174433227 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 577361890624174433227 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS003G019082P06AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G019082P06AtanPositive.lo = N3.frac (297159099745839120353397632983767765472907534772812084037187739594259636861162485222917180328532575335119285976709733535971829469257569307738793096456448475546601589943) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_fa371568dc0c2d20
  have hBridge10 : q11EdgeS003G019082P06AtanPositive.hi = N3.frac (297159099746038952205245881132394181008310738457724243911545876858016032945941183003828991763614073776162455036756563787018215776600089075568765113260875760607797506889) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_522f06e271c4e2db
  have hInt11 : 0 < ((4295825958251953125 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt12 : (1487045730980 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) ≤ (297159099745839120353397632983767765472907534772812084037187739594259636861162485222917180328532575335119285976709733535971829469257569307738793096456448475546601589943 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 13448797401965001585285254770567866558322231330791444856439687775670681527879823168842651947606479224394894577757753190531578062481939518431603400117645503177601056768 rfl
  have hInt13 : (297159099745839120353397632983767765472907534772812084037187739594259636861162485222917180328532575335119285976709733535971829469257569307738793096456448475546601589943 : Int) * 1099511627776 < ((1487045730980 : Int)+1) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 206268645487072295387502319004483971320499023882245469972389570421711927808270711766031079946916951777002611847810623884976943913257967999727523127882354496822398943231 rfl
  have hBridge14 : (rdn q11EdgeS003G019082P06AtanPositive.lo) = N3.frac (1487045730980) 1099511627776 := root129_rdn_cert (1487045730980 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((4295825958251953125 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt16 : ((1487045730982 : Int)-1) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) < (297159099746038952205245881132394181008310738457724243911545876858016032945941183003828991763614073776162455036756563787018215776600089075568765113260875760607797506889 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 13448799220087500642706204838867068762551291149221676091648137084707366011634100725197822185664228920647604269360312183714786790932163397437946913181535917718963748863 rfl
  have hInt17 : (297159099746038952205245881132394181008310738457724243911545876858016032945941183003828991763614073776162455036756563787018215776600089075568765113260875760607797506889 : Int) * 1099511627776 ≤ (1487045730982 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 206268643668949796330081368936184769116269964063815238737181121112675243324516434209675909708859202080749902156208064891793735184807744120721179614818464082281036251136 rfl
  have hBridge18 : (rup q11EdgeS003G019082P06AtanPositive.hi) = N3.frac (1487045730982) 1099511627776 := root129_rup_cert (1487045730982 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS003G019082P06AtanValue.lo = N3.frac (371761432745) (274877906944) := rfl
  have hBridge20 : q11EdgeS003G019082P06AtanValue.hi = N3.frac (743522865491) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1487045730980 : Int) * 274877906944 = (371761432745 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS003G019082P06AtanPositive.lo) = q11EdgeS003G019082P06AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1487045730982 : Int) * 549755813888 = (743522865491 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS003G019082P06AtanPositive.hi) = q11EdgeS003G019082P06AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS003G019082P06 : EV := ⟨⟨((-550113517101 : Rat) / 1099511627776), ((-550113517097 : Rat) / 1099511627776)⟩, ⟨((182709230587 : Rat) / 549755813888), ((730836922351 : Rat) / 2199023255552)⟩, ⟨((371761432745 : Rat) / 274877906944), ((743522865491 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS003G019082P06AtU_exact : edge q11EdgeS003G019082P06U q11EdgeS003G019082Y = q11EdgeS003G019082P06 := by
  refine q11Edge082_exact q11EdgeS003G019082P06U q11EdgeS003G019082Y q11EdgeS003G019082P06LogArgument q11EdgeS003G019082P06AtanArgument q11EdgeS003G019082P06LogValue q11EdgeS003G019082P06AtanValue q11EdgeS003G019082P06
    q11EdgeS003G019082P06LogArgument_exact q11EdgeS003G019082P06AtanArgument_exact q11EdgeS003G019082P06LogValue_exact q11EdgeS003G019082P06AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G019082P06U = N3.frac (1732085671872523299681) (1272530280062142845000) := rfl
  have hBridge5 : q11EdgeS003G019082Y = N3.frac (76860601635000000) (254506056012428569) := rfl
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
  have hInt17 : 0 < (1272530280062142845000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1272530280062142844999 rfl
  have hInt18 : (0 : Int) * 1272530280062142845000 ≤ (1732085671872523299681 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1732085671872523299681 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS003G019082P06U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (254506056012428569 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 254506056012428568 rfl
  have hInt22 : (0 : Int) * 254506056012428569 ≤ (76860601635000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 76860601635000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS003G019082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS003G019082P06LogValue.lo = N3.frac (182709230587) (274877906944) := rfl
  have hBridge25 : q11EdgeS003G019082P06LogValue.hi = N3.frac (730836922351) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (182709230587 : Int) * (549755813888 : Int) = (182709230587 : Int) * 2 * 274877906944 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G019082P06LogValue.lo) = N3.frac (182709230587) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (730836922351 : Int) * (2199023255552 : Int) = (730836922351 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G019082P06LogValue.hi) = N3.frac (730836922351) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS003G019082P06AtanValue.lo = N3.frac (371761432745) (274877906944) := rfl
  have hBridge37 : q11EdgeS003G019082P06AtanValue.hi = N3.frac (743522865491) (549755813888) := rfl
  have hInt38 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((182709230587 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-367046583301 : Int) * 549755813888 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G019082P06LogValue.lo) - (1 : Rat)) = N3.frac (-367046583301) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (1272530280062142845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (699580919812687918970290831360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (1732085671872523299681 : Int) * (-367046583301 : Int) * (699580919812687918970290831360000 : Int) = (-635756127845426675969425553226981 : Int) * 1272530280062142845000 * 549755813888 := rfl
  have hBridge47 : (q11EdgeS003G019082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G019082P06LogValue.lo) - (1 : Rat))) = N3.frac (-635756127845426675969425553226981) (699580919812687918970290831360000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (254506056012428569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (1093095187207324873391079424 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (76860601635000000 : Int) * (371761432745 : Int) * (1093095187207324873391079424 : Int) = (446465740397973274032421875 : Int) * 254506056012428569 * 274877906944 := rfl
  have hBridge52 : (q11EdgeS003G019082Y * q11EdgeS003G019082P06AtanValue.lo) = N3.frac (446465740397973274032421875) (1093095187207324873391079424) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (699580919812687918970290831360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (1093095187207324873391079424 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (699580919812687918970290831360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-635756127845426675969425553226981 : Int) * 1093095187207324873391079424 + (446465740397973274032421875 : Int) * 699580919812687918970290831360000) * (699580919812687918970290831360000 : Int) = (-350018053990723780588675553226981 : Int) * 699580919812687918970290831360000 * 1093095187207324873391079424 := rfl
  have hBridge57 : ((q11EdgeS003G019082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G019082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS003G019082Y * q11EdgeS003G019082P06AtanValue.lo)) = N3.frac (-350018053990723780588675553226981) (699580919812687918970290831360000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((730836922351 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1468186333201 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G019082P06LogValue.hi) - (1 : Rat)) = N3.frac (-1468186333201) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (1272530280062142845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (2798323679250751675881163325440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (1732085671872523299681 : Int) * (-1468186333201 : Int) * (2798323679250751675881163325440000 : Int) = (-2543024511376510446862084643008881 : Int) * 1272530280062142845000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS003G019082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G019082P06LogValue.hi) - (1 : Rat))) = N3.frac (-2543024511376510446862084643008881) (2798323679250751675881163325440000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (254506056012428569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (2186190374414649746782158848 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (76860601635000000 : Int) * (743522865491 : Int) * (2186190374414649746782158848 : Int) = (892931480797147494965390625 : Int) * 254506056012428569 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS003G019082Y * q11EdgeS003G019082P06AtanValue.hi) = N3.frac (892931480797147494965390625) (2186190374414649746782158848) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (2798323679250751675881163325440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (2186190374414649746782158848 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (2798323679250751675881163325440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-2543024511376510446862084643008881 : Int) * 2186190374414649746782158848 + (892931480797147494965390625 : Int) * 2798323679250751675881163325440000) * (2798323679250751675881163325440000 : Int) = (-1400072215956161653306384643008881 : Int) * 2798323679250751675881163325440000 * 2186190374414649746782158848 := rfl
  have hBridge77 : ((q11EdgeS003G019082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G019082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS003G019082Y * q11EdgeS003G019082P06AtanValue.hi)) = N3.frac (-1400072215956161653306384643008881) (2798323679250751675881163325440000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (699580919812687918970290831360000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-550113517101 : Int) * 699580919812687918970290831360000 ≤ (-350018053990723780588675553226981 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 581848429791858527767658175135744 rfl
  have hInt80 : (-350018053990723780588675553226981 : Int) * 1099511627776 < ((-550113517101 : Int)+1) * 699580919812687918970290831360000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 117732490020829391202632656224255 rfl
  have hBridge81 : (rdn ((q11EdgeS003G019082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G019082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS003G019082Y * q11EdgeS003G019082P06AtanValue.lo))) = N3.frac (-550113517101) 1099511627776 := root129_rdn_cert (-550113517101 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (2798323679250751675881163325440000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-550113517097 : Int)-1) * 2798323679250751675881163325440000 < (-1400072215956161653306384643008881 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1335950195310143957304571638841343 rfl
  have hInt84 : (-1400072215956161653306384643008881 : Int) * 1099511627776 ≤ (-550113517097 : Int) * 2798323679250751675881163325440000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1462373483940607718576591686598656 rfl
  have hBridge85 : (rup ((q11EdgeS003G019082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G019082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS003G019082Y * q11EdgeS003G019082P06AtanValue.hi))) = N3.frac (-550113517097) 1099511627776 := root129_rup_cert (-550113517097 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS003G019082P06.g.lo = N3.frac (-550113517101) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-550113517101 : Int) * 1099511627776 = (-550113517101 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS003G019082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G019082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS003G019082Y * q11EdgeS003G019082P06AtanValue.lo))) = q11EdgeS003G019082P06.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS003G019082P06.g.hi = N3.frac (-550113517097) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-550113517097 : Int) * 1099511627776 = (-550113517097 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS003G019082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G019082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS003G019082Y * q11EdgeS003G019082P06AtanValue.hi))) = q11EdgeS003G019082P06.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS003G019082P06.l.lo = N3.frac (182709230587) (549755813888) := rfl
  have hInt97 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (182709230587 : Int) * 549755813888 = (182709230587 : Int) * 549755813888 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G019082P06LogValue.lo) = q11EdgeS003G019082P06.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS003G019082P06.l.hi = N3.frac (730836922351) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (730836922351 : Int) * 2199023255552 = (730836922351 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G019082P06LogValue.hi) = q11EdgeS003G019082P06.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS003G019082P06.a.lo = N3.frac (371761432745) (274877906944) := rfl
  have hInt107 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (371761432745 : Int) * 274877906944 = (371761432745 : Int) * 274877906944 := rfl
  have hBridge110 : q11EdgeS003G019082P06AtanValue.lo = q11EdgeS003G019082P06.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS003G019082P06.a.hi = N3.frac (743522865491) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (743522865491 : Int) * 549755813888 = (743522865491 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS003G019082P06AtanValue.hi = q11EdgeS003G019082P06.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS003G019082P06_exact : edge (q11EdgeS003G019082X - pinnedEdge 6) q11EdgeS003G019082Y = q11EdgeS003G019082P06 := by
  rw [q11EdgeS003G019082P06U_exact]
  exact q11EdgeS003G019082P06AtU_exact

end Li2Lean.P0.Q11Data
end
