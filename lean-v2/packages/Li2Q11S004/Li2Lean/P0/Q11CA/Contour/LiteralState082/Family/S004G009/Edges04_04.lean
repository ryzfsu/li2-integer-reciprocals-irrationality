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
def q11EdgeS004G009082P04U : Rat := ((122497509510088781419 : Rat) / 85799672839270405000)
def q11EdgeS004G009082P04LogArgument : Rat := ((18149917323394442294013097971520359653561 : Rat) / 7361583859325835640989132708864025000000)
def q11EdgeS004G009082P04AtanArgument : Rat := ((122497509510088781419 : Rat) / 56073857431250000000)
theorem q11EdgeS004G009082P04U_exact : q11EdgeS004G009082X - pinnedEdge 4 = q11EdgeS004G009082P04U := by
  have hBridge1 : q11EdgeS004G009082X = N3.frac (186847264139541585169) (85799672839270405000) := rfl
  have hBridge2 : pinnedEdge 4 = N3.frac (24) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (85799672839270405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (85799672839270405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((186847264139541585169 : Int) * 32 - (24 : Int) * 85799672839270405000) * (85799672839270405000 : Int) = (122497509510088781419 : Int) * 85799672839270405000 * 32 := rfl
  have hBridge7 : (q11EdgeS004G009082X - pinnedEdge 4) = N3.frac (122497509510088781419) (85799672839270405000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS004G009082P04U = N3.frac (122497509510088781419) (85799672839270405000) := rfl
  have hInt9 : (85799672839270405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (85799672839270405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (122497509510088781419 : Int) * 85799672839270405000 = (122497509510088781419 : Int) * 85799672839270405000 := rfl
  have hBridge12 : (q11EdgeS004G009082X - pinnedEdge 4) = q11EdgeS004G009082P04U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS004G009082P04LogArgument_exact : q11EdgeS004G009082P04U ^ 2 + q11EdgeS004G009082Y ^ 2 = q11EdgeS004G009082P04LogArgument := by
  have hBridge1 : q11EdgeS004G009082P04U = N3.frac (122497509510088781419) (85799672839270405000) := rfl
  have hInt2 : (85799672839270405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (85799672839270405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (7361583859325835640989132708864025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (122497509510088781419 : Int) * (122497509510088781419 : Int) * (7361583859325835640989132708864025000000 : Int) = (15005639836174291445536535471520359653561 : Int) * 85799672839270405000 * 85799672839270405000 := rfl
  have hBridge6 : (q11EdgeS004G009082P04U * q11EdgeS004G009082P04U) = N3.frac (15005639836174291445536535471520359653561) (7361583859325835640989132708864025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G009082P04U ^ 2) = (q11EdgeS004G009082P04U * q11EdgeS004G009082P04U) := pow_two q11EdgeS004G009082P04U
  have hBridge8 : (q11EdgeS004G009082P04U ^ 2) = N3.frac (15005639836174291445536535471520359653561) (7361583859325835640989132708864025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G009082Y = N3.frac (11214771486250000) (17159934567854081) := rfl
  have hInt10 : (17159934567854081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (17159934567854081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (294463354373033425639565308354561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (11214771486250000 : Int) * (11214771486250000 : Int) * (294463354373033425639565308354561 : Int) = (125771099488806033939062500000000 : Int) * 17159934567854081 * 17159934567854081 := rfl
  have hBridge14 : (q11EdgeS004G009082Y * q11EdgeS004G009082Y) = N3.frac (125771099488806033939062500000000) (294463354373033425639565308354561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS004G009082Y ^ 2) = (q11EdgeS004G009082Y * q11EdgeS004G009082Y) := pow_two q11EdgeS004G009082Y
  have hBridge16 : (q11EdgeS004G009082Y ^ 2) = N3.frac (125771099488806033939062500000000) (294463354373033425639565308354561) := hBridge15.trans hBridge14
  have hInt17 : (7361583859325835640989132708864025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (294463354373033425639565308354561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (7361583859325835640989132708864025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((15005639836174291445536535471520359653561 : Int) * 294463354373033425639565308354561 + (125771099488806033939062500000000 : Int) * 7361583859325835640989132708864025000000) * (7361583859325835640989132708864025000000 : Int) = (18149917323394442294013097971520359653561 : Int) * 7361583859325835640989132708864025000000 * 294463354373033425639565308354561 := rfl
  have hBridge21 : ((q11EdgeS004G009082P04U ^ 2) + (q11EdgeS004G009082Y ^ 2)) = N3.frac (18149917323394442294013097971520359653561) (7361583859325835640989132708864025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS004G009082P04LogArgument = N3.frac (18149917323394442294013097971520359653561) (7361583859325835640989132708864025000000) := rfl
  have hInt23 : (7361583859325835640989132708864025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (7361583859325835640989132708864025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (18149917323394442294013097971520359653561 : Int) * 7361583859325835640989132708864025000000 = (18149917323394442294013097971520359653561 : Int) * 7361583859325835640989132708864025000000 := rfl
  have hBridge26 : ((q11EdgeS004G009082P04U ^ 2) + (q11EdgeS004G009082Y ^ 2)) = q11EdgeS004G009082P04LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS004G009082P04AtanArgument_exact : q11EdgeS004G009082P04U / q11EdgeS004G009082Y = q11EdgeS004G009082P04AtanArgument := by
  have hBridge1 : q11EdgeS004G009082P04U = N3.frac (122497509510088781419) (85799672839270405000) := rfl
  have hBridge2 : q11EdgeS004G009082Y = N3.frac (11214771486250000) (17159934567854081) := rfl
  have hInt3 : (85799672839270405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (17159934567854081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (56073857431250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (11214771486250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (122497509510088781419 : Int) * 17159934567854081 * (56073857431250000000 : Int) = (122497509510088781419 : Int) * 85799672839270405000 * (11214771486250000 : Int) := rfl
  have hBridge8 : (q11EdgeS004G009082P04U / q11EdgeS004G009082Y) = N3.frac (122497509510088781419) (56073857431250000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS004G009082P04AtanArgument = N3.frac (122497509510088781419) (56073857431250000000) := rfl
  have hInt10 : (56073857431250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (56073857431250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (122497509510088781419 : Int) * 56073857431250000000 = (122497509510088781419 : Int) * 56073857431250000000 := rfl
  have hBridge13 : (q11EdgeS004G009082P04U / q11EdgeS004G009082Y) = q11EdgeS004G009082P04AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS004G009082P04LogK : Int := 1
def q11EdgeS004G009082P04LogDown : Rat := ((338854476183 : Rat) / 274877906944)
def q11EdgeS004G009082P04LogUp : Rat := ((1355417904733 : Rat) / 1099511627776)
def q11EdgeS004G009082P04LogY : Rat := ((63976569239 : Rat) / 613732383127)
theorem q11EdgeS004G009082P04LogK_exact : logRed q11EdgeS004G009082P04LogArgument = q11EdgeS004G009082P04LogK := by
  have hBridge1 : q11EdgeS004G009082P04LogArgument = N3.frac (18149917323394442294013097971520359653561) (7361583859325835640989132708864025000000) := rfl
  have hInt2 : (7361583859325835640989132708864025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (210395606148196498956805962458753364041 : Int) * 18149917323394442294013097971520359653561 + (-518728432599140980026459497412582230643 : Int) * 7361583859325835640989132708864025000000 = 1 := rfl
  have hBridge4 : q11EdgeS004G009082P04LogArgument.num = (18149917323394442294013097971520359653561 : Int) ∧ q11EdgeS004G009082P04LogArgument.den = (7361583859325835640989132708864025000000 : Nat) := N3.canonical hInt2 (210395606148196498956805962458753364041) (-518728432599140980026459497412582230643) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 133 ≤ 18149917323394442294013097971520359653561 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (18149917323394442294013097971520359653561 : Nat) < 2 ^ (133 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 18149917323394442294013097971520359653561 = 133 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 132 ≤ 7361583859325835640989132708864025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (7361583859325835640989132708864025000000 : Nat) < 2 ^ (132 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 7361583859325835640989132708864025000000 = 132 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (7361583859325835640989132708864025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (14723167718651671281978265417728050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (18149917323394442294013097971520359653561 : Int) * 1 * (14723167718651671281978265417728050000000 : Int) = (18149917323394442294013097971520359653561 : Int) * 7361583859325835640989132708864025000000 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS004G009082P04LogArgument / pow2z (1 : Int)) = N3.frac (18149917323394442294013097971520359653561) (14723167718651671281978265417728050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (14723167718651671281978265417728050000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 14723167718651671281978265417728049999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (18149917323394442294013097971520359653561 : Int) * 3 ≤ (4 : Int) * 14723167718651671281978265417728050000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4442918904423358245873767756351121039317 rfl
  have hBridge42 : (q11EdgeS004G009082P04LogArgument / pow2z (1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (14723167718651671281978265417728050000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 14723167718651671281978265417728049999999 rfl
  have hInt45 : (2 : Int) * 14723167718651671281978265417728050000000 ≤ (18149917323394442294013097971520359653561 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 25003416532879984318082763079104978960683 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS004G009082P04LogArgument / pow2z (1 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (133 : Int) - 132 = 1 := rfl
  have he : (Nat.log2 q11EdgeS004G009082P04LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS004G009082P04LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 18149917323394442294013097971520359653561 : Int) - (Nat.log2 7361583859325835640989132708864025000000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS004G009082P04LogArgument (1) he hBridge42 hBridge46
theorem q11EdgeS004G009082P04LogDown_exact : rdn (q11EdgeS004G009082P04LogArgument / pow2z q11EdgeS004G009082P04LogK) = q11EdgeS004G009082P04LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G009082P04LogK = pow2z (1 : Int) := by simp only [q11EdgeS004G009082P04LogK]
  have hBridge8 : pow2z q11EdgeS004G009082P04LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G009082P04LogArgument = N3.frac (18149917323394442294013097971520359653561) (7361583859325835640989132708864025000000) := rfl
  have hInt10 : (7361583859325835640989132708864025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (14723167718651671281978265417728050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (18149917323394442294013097971520359653561 : Int) * 1 * (14723167718651671281978265417728050000000 : Int) = (18149917323394442294013097971520359653561 : Int) * 7361583859325835640989132708864025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS004G009082P04LogArgument / pow2z q11EdgeS004G009082P04LogK) = N3.frac (18149917323394442294013097971520359653561) (14723167718651671281978265417728050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (14723167718651671281978265417728050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1355417904732 : Int) * 14723167718651671281978265417728050000000 ≤ (18149917323394442294013097971520359653561 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 12575487233044065670186073427677944910336 rfl
  have hInt18 : (18149917323394442294013097971520359653561 : Int) * 1099511627776 < ((1355417904732 : Int)+1) * 14723167718651671281978265417728050000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2147680485607605611792191990050105089663 rfl
  have hBridge19 : (rdn (q11EdgeS004G009082P04LogArgument / pow2z q11EdgeS004G009082P04LogK)) = N3.frac (1355417904732) 1099511627776 := root129_rdn_cert (1355417904732 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G009082P04LogDown = N3.frac (338854476183) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1355417904732 : Int) * 274877906944 = (338854476183 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS004G009082P04LogArgument / pow2z q11EdgeS004G009082P04LogK)) = q11EdgeS004G009082P04LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G009082P04LogUp_exact : rup (q11EdgeS004G009082P04LogArgument / pow2z q11EdgeS004G009082P04LogK) = q11EdgeS004G009082P04LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G009082P04LogK = pow2z (1 : Int) := by simp only [q11EdgeS004G009082P04LogK]
  have hBridge8 : pow2z q11EdgeS004G009082P04LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G009082P04LogArgument = N3.frac (18149917323394442294013097971520359653561) (7361583859325835640989132708864025000000) := rfl
  have hInt10 : (7361583859325835640989132708864025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (14723167718651671281978265417728050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (18149917323394442294013097971520359653561 : Int) * 1 * (14723167718651671281978265417728050000000 : Int) = (18149917323394442294013097971520359653561 : Int) * 7361583859325835640989132708864025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS004G009082P04LogArgument / pow2z q11EdgeS004G009082P04LogK) = N3.frac (18149917323394442294013097971520359653561) (14723167718651671281978265417728050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (14723167718651671281978265417728050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1355417904733 : Int)-1) * 14723167718651671281978265417728050000000 < (18149917323394442294013097971520359653561 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12575487233044065670186073427677944910335 rfl
  have hInt18 : (18149917323394442294013097971520359653561 : Int) * 1099511627776 ≤ (1355417904733 : Int) * 14723167718651671281978265417728050000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2147680485607605611792191990050105089664 rfl
  have hBridge19 : (rup (q11EdgeS004G009082P04LogArgument / pow2z q11EdgeS004G009082P04LogK)) = N3.frac (1355417904733) 1099511627776 := root129_rup_cert (1355417904733 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G009082P04LogUp = N3.frac (1355417904733) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1355417904733 : Int) * 1099511627776 = (1355417904733 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS004G009082P04LogArgument / pow2z q11EdgeS004G009082P04LogK)) = q11EdgeS004G009082P04LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G009082P04LogY_exact : logCoordinate q11EdgeS004G009082P04LogDown = q11EdgeS004G009082P04LogY := by
  have hBridge1 : q11EdgeS004G009082P04LogDown = N3.frac (338854476183) (274877906944) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((338854476183 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (63976569239 : Int) * 274877906944 * 1 := rfl
  have hBridge7 : (q11EdgeS004G009082P04LogDown - (1 : Rat)) = N3.frac (63976569239) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((338854476183 : Int) * 1 + (1 : Int) * 274877906944) * (274877906944 : Int) = (613732383127 : Int) * 274877906944 * 1 := rfl
  have hBridge13 : (q11EdgeS004G009082P04LogDown + (1 : Rat)) = N3.frac (613732383127) (274877906944) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (613732383127 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (613732383127 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (63976569239 : Int) * 274877906944 * (613732383127 : Int) = (63976569239 : Int) * 274877906944 * (613732383127 : Int) := rfl
  have hBridge19 : ((q11EdgeS004G009082P04LogDown - (1 : Rat)) / (q11EdgeS004G009082P04LogDown + (1 : Rat))) = N3.frac (63976569239) (613732383127) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS004G009082P04LogDown = ((q11EdgeS004G009082P04LogDown - (1 : Rat)) / (q11EdgeS004G009082P04LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS004G009082P04LogDown = N3.frac (63976569239) (613732383127) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS004G009082P04LogY = N3.frac (63976569239) (613732383127) := rfl
  have hInt23 : (613732383127 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (613732383127 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (63976569239 : Int) * 613732383127 = (63976569239 : Int) * 613732383127 := rfl
  have hBridge26 : logCoordinate q11EdgeS004G009082P04LogDown = q11EdgeS004G009082P04LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS004G009082P04LogH0 : Rat := ((2397074144560502174551221120148065192517694246442629808212370013350128573045912772564893692790480067659045858541566702852 : Rat) / 2388366356408158029499343381705887111871873603195494779552651464075402895353082837172722138863963579039869694346908619435)
def q11EdgeS004G009082P04LogH1 : Rat := ((2127482323285102311361103745834781518067573330529912580840025877589373995878411386803684271679177 : Rat) / 6340782650243386784894388576620553922417040749186532942701867479759721944397497231328215936427515)
def q11EdgeS004G009082P04LogH2 : Rat := ((3393135047051679789159185077221438000375642236855591689214420874567628832 : Rat) / 16833901762915578322405967725824693096569793255421752859036227090498217035)
def q11EdgeS004G009082P04LogH3 : Rat := ((1287793079861640177192369887750171349095311975885 : Rat) / 8938336612204010830199179102395859799960852740383)
def q11EdgeS004G009082P04LogH4 : Rat := ((380016257435504264239228 : Rat) / 3390006942888720428683161)
def q11EdgeS004G009082P04LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G009082P04LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G009082P04LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G009082P04LogP1 : Rat := ((4093001411592561039121 : Rat) / 376667438098746714298129)
def q11EdgeS004G009082P04LogP2 : Rat := ((16752660555298697259802886984546159292452641 : Rat) / 141878358923873187780939350831680314285092900641)
def q11EdgeS004G009082P04LogP3 : Rat := ((68568663300768585357524234940427359193837819682601778083640768561 : Rat) / 53440957977509772452082437224840295544666010334672231298527705049200689)
def q11EdgeS004G009082P04LogP4 : Rat := ((280651635681060855629462043775272428075622189961771101138522077763381857440385227874881 : Rat) / 20129468730931386618712344687684298166403303965671533151434499935745149029833324543899098210881)
def q11EdgeS004G009082P04LogP5 : Rat := ((1148707541008343252938433179494565206224621458001790572271347309696364695196967107083438220397168859934219601 : Rat) / 7582115417168755649204264703828213053561503502207919935087782425636199667787564562453086155123693901713872045545741649)
def q11EdgeS004G009082P04LogP6 : Rat := ((4701661586854168631195369497892318957387805078714759401321537095242005490020136954995193997557960555643975591045981081474766010721 : Rat) / 2855935989553965388908399415697763610234005791023390342446402627340569627328302635413203178606641227471723151132489390676880545598197798074721)
theorem q11EdgeS004G009082P04LogH6_exact : hsum (q11EdgeS004G009082P04LogY ^ 2) 6 0 = q11EdgeS004G009082P04LogH6 := by
  have hBridge1 : q11EdgeS004G009082P04LogY = N3.frac (63976569239) (613732383127) := rfl
  have hInt2 : (613732383127 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (613732383127 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (376667438098746714298129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (63976569239 : Int) * (63976569239 : Int) * (376667438098746714298129 : Int) = (4093001411592561039121 : Int) * 613732383127 * 613732383127 := rfl
  have hBridge6 : (q11EdgeS004G009082P04LogY * q11EdgeS004G009082P04LogY) = N3.frac (4093001411592561039121) (376667438098746714298129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G009082P04LogY ^ 2) = (q11EdgeS004G009082P04LogY * q11EdgeS004G009082P04LogY) := pow_two q11EdgeS004G009082P04LogY
  have hBridge8 : (q11EdgeS004G009082P04LogY ^ 2) = N3.frac (4093001411592561039121) (376667438098746714298129) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G009082P04LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS004G009082P04LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS004G009082P04LogH5_exact : hsum (q11EdgeS004G009082P04LogY ^ 2) 5 1 = q11EdgeS004G009082P04LogH5 := by
  have hBridge1 : q11EdgeS004G009082P04LogY = N3.frac (63976569239) (613732383127) := rfl
  have hInt2 : (613732383127 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (613732383127 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (376667438098746714298129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (63976569239 : Int) * (63976569239 : Int) * (376667438098746714298129 : Int) = (4093001411592561039121 : Int) * 613732383127 * 613732383127 := rfl
  have hBridge6 : (q11EdgeS004G009082P04LogY * q11EdgeS004G009082P04LogY) = N3.frac (4093001411592561039121) (376667438098746714298129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G009082P04LogY ^ 2) = (q11EdgeS004G009082P04LogY * q11EdgeS004G009082P04LogY) := pow_two q11EdgeS004G009082P04LogY
  have hBridge8 : (q11EdgeS004G009082P04LogY ^ 2) = N3.frac (4093001411592561039121) (376667438098746714298129) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G009082P04LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G009082P04LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (376667438098746714298129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (4093001411592561039121 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 376667438098746714298129 * 1 := rfl
  have hBridge23 : ((q11EdgeS004G009082P04LogY ^ 2) * q11EdgeS004G009082P04LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G009082P04LogY ^ 2) * q11EdgeS004G009082P04LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G009082P04LogY ^ 2) * q11EdgeS004G009082P04LogH6)) = q11EdgeS004G009082P04LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G009082P04LogY ^ 2) 5 0 q11EdgeS004G009082P04LogH6 q11EdgeS004G009082P04LogH5 q11EdgeS004G009082P04LogH6_exact hBridge32
theorem q11EdgeS004G009082P04LogH4_exact : hsum (q11EdgeS004G009082P04LogY ^ 2) 4 2 = q11EdgeS004G009082P04LogH4 := by
  have hBridge1 : q11EdgeS004G009082P04LogY = N3.frac (63976569239) (613732383127) := rfl
  have hInt2 : (613732383127 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (613732383127 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (376667438098746714298129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (63976569239 : Int) * (63976569239 : Int) * (376667438098746714298129 : Int) = (4093001411592561039121 : Int) * 613732383127 * 613732383127 := rfl
  have hBridge6 : (q11EdgeS004G009082P04LogY * q11EdgeS004G009082P04LogY) = N3.frac (4093001411592561039121) (376667438098746714298129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G009082P04LogY ^ 2) = (q11EdgeS004G009082P04LogY * q11EdgeS004G009082P04LogY) := pow_two q11EdgeS004G009082P04LogY
  have hBridge8 : (q11EdgeS004G009082P04LogY ^ 2) = N3.frac (4093001411592561039121) (376667438098746714298129) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G009082P04LogH4 = N3.frac (380016257435504264239228) (3390006942888720428683161) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G009082P04LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (376667438098746714298129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (376667438098746714298129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (4093001411592561039121 : Int) * (1 : Int) * (376667438098746714298129 : Int) = (372091037417505549011 : Int) * 376667438098746714298129 * 11 := rfl
  have hBridge23 : ((q11EdgeS004G009082P04LogY ^ 2) * q11EdgeS004G009082P04LogH5) = N3.frac (372091037417505549011) (376667438098746714298129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (376667438098746714298129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (3390006942888720428683161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 376667438098746714298129 + (372091037417505549011 : Int) * 9) * (3390006942888720428683161 : Int) = (380016257435504264239228 : Int) * 9 * 376667438098746714298129 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G009082P04LogY ^ 2) * q11EdgeS004G009082P04LogH5)) = N3.frac (380016257435504264239228) (3390006942888720428683161) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (3390006942888720428683161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3390006942888720428683161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (380016257435504264239228 : Int) * 3390006942888720428683161 = (380016257435504264239228 : Int) * 3390006942888720428683161 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G009082P04LogY ^ 2) * q11EdgeS004G009082P04LogH5)) = q11EdgeS004G009082P04LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G009082P04LogY ^ 2) 4 1 q11EdgeS004G009082P04LogH5 q11EdgeS004G009082P04LogH4 q11EdgeS004G009082P04LogH5_exact hBridge32
theorem q11EdgeS004G009082P04LogH3_exact : hsum (q11EdgeS004G009082P04LogY ^ 2) 3 3 = q11EdgeS004G009082P04LogH3 := by
  have hBridge1 : q11EdgeS004G009082P04LogY = N3.frac (63976569239) (613732383127) := rfl
  have hInt2 : (613732383127 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (613732383127 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (376667438098746714298129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (63976569239 : Int) * (63976569239 : Int) * (376667438098746714298129 : Int) = (4093001411592561039121 : Int) * 613732383127 * 613732383127 := rfl
  have hBridge6 : (q11EdgeS004G009082P04LogY * q11EdgeS004G009082P04LogY) = N3.frac (4093001411592561039121) (376667438098746714298129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G009082P04LogY ^ 2) = (q11EdgeS004G009082P04LogY * q11EdgeS004G009082P04LogY) := pow_two q11EdgeS004G009082P04LogY
  have hBridge8 : (q11EdgeS004G009082P04LogY ^ 2) = N3.frac (4093001411592561039121) (376667438098746714298129) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G009082P04LogH3 = N3.frac (1287793079861640177192369887750171349095311975885) (8938336612204010830199179102395859799960852740383) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G009082P04LogH4 = N3.frac (380016257435504264239228) (3390006942888720428683161) := rfl
  have hInt19 : (376667438098746714298129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3390006942888720428683161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1276905230314858690028454157485122828565836105769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (4093001411592561039121 : Int) * (380016257435504264239228 : Int) * (1276905230314858690028454157485122828565836105769 : Int) = (1555407078111641023416532895006931504210838588 : Int) * 376667438098746714298129 * 3390006942888720428683161 := rfl
  have hBridge23 : ((q11EdgeS004G009082P04LogY ^ 2) * q11EdgeS004G009082P04LogH4) = N3.frac (1555407078111641023416532895006931504210838588) (1276905230314858690028454157485122828565836105769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1276905230314858690028454157485122828565836105769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (8938336612204010830199179102395859799960852740383 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1276905230314858690028454157485122828565836105769 + (1555407078111641023416532895006931504210838588 : Int) * 7) * (8938336612204010830199179102395859799960852740383 : Int) = (1287793079861640177192369887750171349095311975885 : Int) * 7 * 1276905230314858690028454157485122828565836105769 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G009082P04LogY ^ 2) * q11EdgeS004G009082P04LogH4)) = N3.frac (1287793079861640177192369887750171349095311975885) (8938336612204010830199179102395859799960852740383) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (8938336612204010830199179102395859799960852740383 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8938336612204010830199179102395859799960852740383 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1287793079861640177192369887750171349095311975885 : Int) * 8938336612204010830199179102395859799960852740383 = (1287793079861640177192369887750171349095311975885 : Int) * 8938336612204010830199179102395859799960852740383 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G009082P04LogY ^ 2) * q11EdgeS004G009082P04LogH4)) = q11EdgeS004G009082P04LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G009082P04LogY ^ 2) 3 2 q11EdgeS004G009082P04LogH4 q11EdgeS004G009082P04LogH3 q11EdgeS004G009082P04LogH4_exact hBridge32
theorem q11EdgeS004G009082P04LogH2_exact : hsum (q11EdgeS004G009082P04LogY ^ 2) 2 4 = q11EdgeS004G009082P04LogH2 := by
  have hBridge1 : q11EdgeS004G009082P04LogY = N3.frac (63976569239) (613732383127) := rfl
  have hInt2 : (613732383127 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (613732383127 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (376667438098746714298129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (63976569239 : Int) * (63976569239 : Int) * (376667438098746714298129 : Int) = (4093001411592561039121 : Int) * 613732383127 * 613732383127 := rfl
  have hBridge6 : (q11EdgeS004G009082P04LogY * q11EdgeS004G009082P04LogY) = N3.frac (4093001411592561039121) (376667438098746714298129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G009082P04LogY ^ 2) = (q11EdgeS004G009082P04LogY * q11EdgeS004G009082P04LogY) := pow_two q11EdgeS004G009082P04LogY
  have hBridge8 : (q11EdgeS004G009082P04LogY ^ 2) = N3.frac (4093001411592561039121) (376667438098746714298129) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G009082P04LogH2 = N3.frac (3393135047051679789159185077221438000375642236855591689214420874567628832) (16833901762915578322405967725824693096569793255421752859036227090498217035) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G009082P04LogH3 = N3.frac (1287793079861640177192369887750171349095311975885) (8938336612204010830199179102395859799960852740383) := rfl
  have hInt19 : (376667438098746714298129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (8938336612204010830199179102395859799960852740383 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3366780352583115664481193545164938619313958651084350571807245418099643407 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (4093001411592561039121 : Int) * (1287793079861640177192369887750171349095311975885 : Int) * (3366780352583115664481193545164938619313958651084350571807245418099643407 : Int) = (5270938893712824935598306411299876212336717154248223481435091293597085 : Int) * 376667438098746714298129 * 8938336612204010830199179102395859799960852740383 := rfl
  have hBridge23 : ((q11EdgeS004G009082P04LogY ^ 2) * q11EdgeS004G009082P04LogH3) = N3.frac (5270938893712824935598306411299876212336717154248223481435091293597085) (3366780352583115664481193545164938619313958651084350571807245418099643407) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3366780352583115664481193545164938619313958651084350571807245418099643407 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (16833901762915578322405967725824693096569793255421752859036227090498217035 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3366780352583115664481193545164938619313958651084350571807245418099643407 + (5270938893712824935598306411299876212336717154248223481435091293597085 : Int) * 5) * (16833901762915578322405967725824693096569793255421752859036227090498217035 : Int) = (3393135047051679789159185077221438000375642236855591689214420874567628832 : Int) * 5 * 3366780352583115664481193545164938619313958651084350571807245418099643407 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G009082P04LogY ^ 2) * q11EdgeS004G009082P04LogH3)) = N3.frac (3393135047051679789159185077221438000375642236855591689214420874567628832) (16833901762915578322405967725824693096569793255421752859036227090498217035) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (16833901762915578322405967725824693096569793255421752859036227090498217035 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (16833901762915578322405967725824693096569793255421752859036227090498217035 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3393135047051679789159185077221438000375642236855591689214420874567628832 : Int) * 16833901762915578322405967725824693096569793255421752859036227090498217035 = (3393135047051679789159185077221438000375642236855591689214420874567628832 : Int) * 16833901762915578322405967725824693096569793255421752859036227090498217035 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G009082P04LogY ^ 2) * q11EdgeS004G009082P04LogH3)) = q11EdgeS004G009082P04LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G009082P04LogY ^ 2) 2 3 q11EdgeS004G009082P04LogH3 q11EdgeS004G009082P04LogH2 q11EdgeS004G009082P04LogH3_exact hBridge32
theorem q11EdgeS004G009082P04LogH1_exact : hsum (q11EdgeS004G009082P04LogY ^ 2) 1 5 = q11EdgeS004G009082P04LogH1 := by
  have hBridge1 : q11EdgeS004G009082P04LogY = N3.frac (63976569239) (613732383127) := rfl
  have hInt2 : (613732383127 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (613732383127 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (376667438098746714298129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (63976569239 : Int) * (63976569239 : Int) * (376667438098746714298129 : Int) = (4093001411592561039121 : Int) * 613732383127 * 613732383127 := rfl
  have hBridge6 : (q11EdgeS004G009082P04LogY * q11EdgeS004G009082P04LogY) = N3.frac (4093001411592561039121) (376667438098746714298129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G009082P04LogY ^ 2) = (q11EdgeS004G009082P04LogY * q11EdgeS004G009082P04LogY) := pow_two q11EdgeS004G009082P04LogY
  have hBridge8 : (q11EdgeS004G009082P04LogY ^ 2) = N3.frac (4093001411592561039121) (376667438098746714298129) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G009082P04LogH1 = N3.frac (2127482323285102311361103745834781518067573330529912580840025877589373995878411386803684271679177) (6340782650243386784894388576620553922417040749186532942701867479759721944397497231328215936427515) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G009082P04LogH2 = N3.frac (3393135047051679789159185077221438000375642236855591689214420874567628832) (16833901762915578322405967725824693096569793255421752859036227090498217035) := rfl
  have hInt19 : (376667438098746714298129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (16833901762915578322405967725824693096569793255421752859036227090498217035 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (6340782650243386784894388576620553922417040749186532942701867479759721944397497231328215936427515 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (4093001411592561039121 : Int) * (3393135047051679789159185077221438000375642236855591689214420874567628832 : Int) * (6340782650243386784894388576620553922417040749186532942701867479759721944397497231328215936427515 : Int) = (13888106537306716396307553627930210595226414134401599939403384336133347745912309694278959536672 : Int) * 376667438098746714298129 * 16833901762915578322405967725824693096569793255421752859036227090498217035 := rfl
  have hBridge23 : ((q11EdgeS004G009082P04LogY ^ 2) * q11EdgeS004G009082P04LogH2) = N3.frac (13888106537306716396307553627930210595226414134401599939403384336133347745912309694278959536672) (6340782650243386784894388576620553922417040749186532942701867479759721944397497231328215936427515) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (6340782650243386784894388576620553922417040749186532942701867479759721944397497231328215936427515 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (6340782650243386784894388576620553922417040749186532942701867479759721944397497231328215936427515 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 6340782650243386784894388576620553922417040749186532942701867479759721944397497231328215936427515 + (13888106537306716396307553627930210595226414134401599939403384336133347745912309694278959536672 : Int) * 3) * (6340782650243386784894388576620553922417040749186532942701867479759721944397497231328215936427515 : Int) = (2127482323285102311361103745834781518067573330529912580840025877589373995878411386803684271679177 : Int) * 3 * 6340782650243386784894388576620553922417040749186532942701867479759721944397497231328215936427515 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G009082P04LogY ^ 2) * q11EdgeS004G009082P04LogH2)) = N3.frac (2127482323285102311361103745834781518067573330529912580840025877589373995878411386803684271679177) (6340782650243386784894388576620553922417040749186532942701867479759721944397497231328215936427515) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (6340782650243386784894388576620553922417040749186532942701867479759721944397497231328215936427515 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (6340782650243386784894388576620553922417040749186532942701867479759721944397497231328215936427515 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2127482323285102311361103745834781518067573330529912580840025877589373995878411386803684271679177 : Int) * 6340782650243386784894388576620553922417040749186532942701867479759721944397497231328215936427515 = (2127482323285102311361103745834781518067573330529912580840025877589373995878411386803684271679177 : Int) * 6340782650243386784894388576620553922417040749186532942701867479759721944397497231328215936427515 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G009082P04LogY ^ 2) * q11EdgeS004G009082P04LogH2)) = q11EdgeS004G009082P04LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G009082P04LogY ^ 2) 1 4 q11EdgeS004G009082P04LogH2 q11EdgeS004G009082P04LogH1 q11EdgeS004G009082P04LogH2_exact hBridge32
theorem q11EdgeS004G009082P04LogH0_exact : hsum (q11EdgeS004G009082P04LogY ^ 2) 0 6 = q11EdgeS004G009082P04LogH0 := by
  have hBridge1 : q11EdgeS004G009082P04LogY = N3.frac (63976569239) (613732383127) := rfl
  have hInt2 : (613732383127 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (613732383127 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (376667438098746714298129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (63976569239 : Int) * (63976569239 : Int) * (376667438098746714298129 : Int) = (4093001411592561039121 : Int) * 613732383127 * 613732383127 := rfl
  have hBridge6 : (q11EdgeS004G009082P04LogY * q11EdgeS004G009082P04LogY) = N3.frac (4093001411592561039121) (376667438098746714298129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G009082P04LogY ^ 2) = (q11EdgeS004G009082P04LogY * q11EdgeS004G009082P04LogY) := pow_two q11EdgeS004G009082P04LogY
  have hBridge8 : (q11EdgeS004G009082P04LogY ^ 2) = N3.frac (4093001411592561039121) (376667438098746714298129) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G009082P04LogH0 = N3.frac (2397074144560502174551221120148065192517694246442629808212370013350128573045912772564893692790480067659045858541566702852) (2388366356408158029499343381705887111871873603195494779552651464075402895353082837172722138863963579039869694346908619435) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G009082P04LogH1 = N3.frac (2127482323285102311361103745834781518067573330529912580840025877589373995878411386803684271679177) (6340782650243386784894388576620553922417040749186532942701867479759721944397497231328215936427515) := rfl
  have hInt19 : (376667438098746714298129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (6340782650243386784894388576620553922417040749186532942701867479759721944397497231328215936427515 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2388366356408158029499343381705887111871873603195494779552651464075402895353082837172722138863963579039869694346908619435 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (4093001411592561039121 : Int) * (2127482323285102311361103745834781518067573330529912580840025877589373995878411386803684271679177 : Int) * (2388366356408158029499343381705887111871873603195494779552651464075402895353082837172722138863963579039869694346908619435 : Int) = (8707788152344145051877738442178080645820643247135028659718549274725677692829935392171553926516488619176164194658083417 : Int) * 376667438098746714298129 * 6340782650243386784894388576620553922417040749186532942701867479759721944397497231328215936427515 := rfl
  have hBridge23 : ((q11EdgeS004G009082P04LogY ^ 2) * q11EdgeS004G009082P04LogH1) = N3.frac (8707788152344145051877738442178080645820643247135028659718549274725677692829935392171553926516488619176164194658083417) (2388366356408158029499343381705887111871873603195494779552651464075402895353082837172722138863963579039869694346908619435) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2388366356408158029499343381705887111871873603195494779552651464075402895353082837172722138863963579039869694346908619435 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2388366356408158029499343381705887111871873603195494779552651464075402895353082837172722138863963579039869694346908619435 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2388366356408158029499343381705887111871873603195494779552651464075402895353082837172722138863963579039869694346908619435 + (8707788152344145051877738442178080645820643247135028659718549274725677692829935392171553926516488619176164194658083417 : Int) * 1) * (2388366356408158029499343381705887111871873603195494779552651464075402895353082837172722138863963579039869694346908619435 : Int) = (2397074144560502174551221120148065192517694246442629808212370013350128573045912772564893692790480067659045858541566702852 : Int) * 1 * 2388366356408158029499343381705887111871873603195494779552651464075402895353082837172722138863963579039869694346908619435 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G009082P04LogY ^ 2) * q11EdgeS004G009082P04LogH1)) = N3.frac (2397074144560502174551221120148065192517694246442629808212370013350128573045912772564893692790480067659045858541566702852) (2388366356408158029499343381705887111871873603195494779552651464075402895353082837172722138863963579039869694346908619435) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2388366356408158029499343381705887111871873603195494779552651464075402895353082837172722138863963579039869694346908619435 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2388366356408158029499343381705887111871873603195494779552651464075402895353082837172722138863963579039869694346908619435 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2397074144560502174551221120148065192517694246442629808212370013350128573045912772564893692790480067659045858541566702852 : Int) * 2388366356408158029499343381705887111871873603195494779552651464075402895353082837172722138863963579039869694346908619435 = (2397074144560502174551221120148065192517694246442629808212370013350128573045912772564893692790480067659045858541566702852 : Int) * 2388366356408158029499343381705887111871873603195494779552651464075402895353082837172722138863963579039869694346908619435 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G009082P04LogY ^ 2) * q11EdgeS004G009082P04LogH1)) = q11EdgeS004G009082P04LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G009082P04LogY ^ 2) 0 5 q11EdgeS004G009082P04LogH1 q11EdgeS004G009082P04LogH0 q11EdgeS004G009082P04LogH1_exact hBridge32
theorem q11EdgeS004G009082P04LogP0_exact : (q11EdgeS004G009082P04LogY ^ 2) ^ (0 : Nat) = q11EdgeS004G009082P04LogP0 := by
  have hBridge1 : q11EdgeS004G009082P04LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G009082P04LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS004G009082P04LogP1_exact : (q11EdgeS004G009082P04LogY ^ 2) ^ (1 : Nat) = q11EdgeS004G009082P04LogP1 := by
  have hBridge1 : q11EdgeS004G009082P04LogP1 = N3.frac (4093001411592561039121) (376667438098746714298129) := rfl
  have hBridge2 : q11EdgeS004G009082P04LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G009082P04LogY = N3.frac (63976569239) (613732383127) := rfl
  have hInt4 : (613732383127 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (613732383127 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (376667438098746714298129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (63976569239 : Int) * (63976569239 : Int) * (376667438098746714298129 : Int) = (4093001411592561039121 : Int) * 613732383127 * 613732383127 := rfl
  have hBridge8 : (q11EdgeS004G009082P04LogY * q11EdgeS004G009082P04LogY) = N3.frac (4093001411592561039121) (376667438098746714298129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G009082P04LogY ^ 2) = (q11EdgeS004G009082P04LogY * q11EdgeS004G009082P04LogY) := pow_two q11EdgeS004G009082P04LogY
  have hBridge10 : (q11EdgeS004G009082P04LogY ^ 2) = N3.frac (4093001411592561039121) (376667438098746714298129) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (376667438098746714298129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (376667438098746714298129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (4093001411592561039121 : Int) * (376667438098746714298129 : Int) = (4093001411592561039121 : Int) * 1 * 376667438098746714298129 := rfl
  have hBridge15 : (q11EdgeS004G009082P04LogP0 * (q11EdgeS004G009082P04LogY ^ 2)) = N3.frac (4093001411592561039121) (376667438098746714298129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (376667438098746714298129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (376667438098746714298129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (4093001411592561039121 : Int) * 376667438098746714298129 = (4093001411592561039121 : Int) * 376667438098746714298129 := rfl
  have hBridge19 : (q11EdgeS004G009082P04LogP0 * (q11EdgeS004G009082P04LogY ^ 2)) = q11EdgeS004G009082P04LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G009082P04LogY ^ 2) 0 q11EdgeS004G009082P04LogP0 q11EdgeS004G009082P04LogP1 q11EdgeS004G009082P04LogP0_exact hBridge19
theorem q11EdgeS004G009082P04LogP2_exact : (q11EdgeS004G009082P04LogY ^ 2) ^ (2 : Nat) = q11EdgeS004G009082P04LogP2 := by
  have hBridge1 : q11EdgeS004G009082P04LogP2 = N3.frac (16752660555298697259802886984546159292452641) (141878358923873187780939350831680314285092900641) := rfl
  have hBridge2 : q11EdgeS004G009082P04LogP1 = N3.frac (4093001411592561039121) (376667438098746714298129) := rfl
  have hBridge3 : q11EdgeS004G009082P04LogY = N3.frac (63976569239) (613732383127) := rfl
  have hInt4 : (613732383127 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (613732383127 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (376667438098746714298129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (63976569239 : Int) * (63976569239 : Int) * (376667438098746714298129 : Int) = (4093001411592561039121 : Int) * 613732383127 * 613732383127 := rfl
  have hBridge8 : (q11EdgeS004G009082P04LogY * q11EdgeS004G009082P04LogY) = N3.frac (4093001411592561039121) (376667438098746714298129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G009082P04LogY ^ 2) = (q11EdgeS004G009082P04LogY * q11EdgeS004G009082P04LogY) := pow_two q11EdgeS004G009082P04LogY
  have hBridge10 : (q11EdgeS004G009082P04LogY ^ 2) = N3.frac (4093001411592561039121) (376667438098746714298129) := hBridge9.trans hBridge8
  have hInt11 : (376667438098746714298129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (376667438098746714298129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (141878358923873187780939350831680314285092900641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (4093001411592561039121 : Int) * (4093001411592561039121 : Int) * (141878358923873187780939350831680314285092900641 : Int) = (16752660555298697259802886984546159292452641 : Int) * 376667438098746714298129 * 376667438098746714298129 := rfl
  have hBridge15 : (q11EdgeS004G009082P04LogP1 * (q11EdgeS004G009082P04LogY ^ 2)) = N3.frac (16752660555298697259802886984546159292452641) (141878358923873187780939350831680314285092900641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (141878358923873187780939350831680314285092900641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (141878358923873187780939350831680314285092900641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (16752660555298697259802886984546159292452641 : Int) * 141878358923873187780939350831680314285092900641 = (16752660555298697259802886984546159292452641 : Int) * 141878358923873187780939350831680314285092900641 := rfl
  have hBridge19 : (q11EdgeS004G009082P04LogP1 * (q11EdgeS004G009082P04LogY ^ 2)) = q11EdgeS004G009082P04LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G009082P04LogY ^ 2) 1 q11EdgeS004G009082P04LogP1 q11EdgeS004G009082P04LogP2 q11EdgeS004G009082P04LogP1_exact hBridge19
theorem q11EdgeS004G009082P04LogP3_exact : (q11EdgeS004G009082P04LogY ^ 2) ^ (3 : Nat) = q11EdgeS004G009082P04LogP3 := by
  have hBridge1 : q11EdgeS004G009082P04LogP3 = N3.frac (68568663300768585357524234940427359193837819682601778083640768561) (53440957977509772452082437224840295544666010334672231298527705049200689) := rfl
  have hBridge2 : q11EdgeS004G009082P04LogP2 = N3.frac (16752660555298697259802886984546159292452641) (141878358923873187780939350831680314285092900641) := rfl
  have hBridge3 : q11EdgeS004G009082P04LogY = N3.frac (63976569239) (613732383127) := rfl
  have hInt4 : (613732383127 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (613732383127 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (376667438098746714298129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (63976569239 : Int) * (63976569239 : Int) * (376667438098746714298129 : Int) = (4093001411592561039121 : Int) * 613732383127 * 613732383127 := rfl
  have hBridge8 : (q11EdgeS004G009082P04LogY * q11EdgeS004G009082P04LogY) = N3.frac (4093001411592561039121) (376667438098746714298129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G009082P04LogY ^ 2) = (q11EdgeS004G009082P04LogY * q11EdgeS004G009082P04LogY) := pow_two q11EdgeS004G009082P04LogY
  have hBridge10 : (q11EdgeS004G009082P04LogY ^ 2) = N3.frac (4093001411592561039121) (376667438098746714298129) := hBridge9.trans hBridge8
  have hInt11 : (141878358923873187780939350831680314285092900641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (376667438098746714298129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (53440957977509772452082437224840295544666010334672231298527705049200689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (16752660555298697259802886984546159292452641 : Int) * (4093001411592561039121 : Int) * (53440957977509772452082437224840295544666010334672231298527705049200689 : Int) = (68568663300768585357524234940427359193837819682601778083640768561 : Int) * 141878358923873187780939350831680314285092900641 * 376667438098746714298129 := rfl
  have hBridge15 : (q11EdgeS004G009082P04LogP2 * (q11EdgeS004G009082P04LogY ^ 2)) = N3.frac (68568663300768585357524234940427359193837819682601778083640768561) (53440957977509772452082437224840295544666010334672231298527705049200689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (53440957977509772452082437224840295544666010334672231298527705049200689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (53440957977509772452082437224840295544666010334672231298527705049200689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (68568663300768585357524234940427359193837819682601778083640768561 : Int) * 53440957977509772452082437224840295544666010334672231298527705049200689 = (68568663300768585357524234940427359193837819682601778083640768561 : Int) * 53440957977509772452082437224840295544666010334672231298527705049200689 := rfl
  have hBridge19 : (q11EdgeS004G009082P04LogP2 * (q11EdgeS004G009082P04LogY ^ 2)) = q11EdgeS004G009082P04LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G009082P04LogY ^ 2) 2 q11EdgeS004G009082P04LogP2 q11EdgeS004G009082P04LogP3 q11EdgeS004G009082P04LogP2_exact hBridge19
theorem q11EdgeS004G009082P04LogP4_exact : (q11EdgeS004G009082P04LogY ^ 2) ^ (4 : Nat) = q11EdgeS004G009082P04LogP4 := by
  have hBridge1 : q11EdgeS004G009082P04LogP4 = N3.frac (280651635681060855629462043775272428075622189961771101138522077763381857440385227874881) (20129468730931386618712344687684298166403303965671533151434499935745149029833324543899098210881) := rfl
  have hBridge2 : q11EdgeS004G009082P04LogP3 = N3.frac (68568663300768585357524234940427359193837819682601778083640768561) (53440957977509772452082437224840295544666010334672231298527705049200689) := rfl
  have hBridge3 : q11EdgeS004G009082P04LogY = N3.frac (63976569239) (613732383127) := rfl
  have hInt4 : (613732383127 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (613732383127 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (376667438098746714298129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (63976569239 : Int) * (63976569239 : Int) * (376667438098746714298129 : Int) = (4093001411592561039121 : Int) * 613732383127 * 613732383127 := rfl
  have hBridge8 : (q11EdgeS004G009082P04LogY * q11EdgeS004G009082P04LogY) = N3.frac (4093001411592561039121) (376667438098746714298129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G009082P04LogY ^ 2) = (q11EdgeS004G009082P04LogY * q11EdgeS004G009082P04LogY) := pow_two q11EdgeS004G009082P04LogY
  have hBridge10 : (q11EdgeS004G009082P04LogY ^ 2) = N3.frac (4093001411592561039121) (376667438098746714298129) := hBridge9.trans hBridge8
  have hInt11 : (53440957977509772452082437224840295544666010334672231298527705049200689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (376667438098746714298129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (20129468730931386618712344687684298166403303965671533151434499935745149029833324543899098210881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (68568663300768585357524234940427359193837819682601778083640768561 : Int) * (4093001411592561039121 : Int) * (20129468730931386618712344687684298166403303965671533151434499935745149029833324543899098210881 : Int) = (280651635681060855629462043775272428075622189961771101138522077763381857440385227874881 : Int) * 53440957977509772452082437224840295544666010334672231298527705049200689 * 376667438098746714298129 := rfl
  have hBridge15 : (q11EdgeS004G009082P04LogP3 * (q11EdgeS004G009082P04LogY ^ 2)) = N3.frac (280651635681060855629462043775272428075622189961771101138522077763381857440385227874881) (20129468730931386618712344687684298166403303965671533151434499935745149029833324543899098210881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (20129468730931386618712344687684298166403303965671533151434499935745149029833324543899098210881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (20129468730931386618712344687684298166403303965671533151434499935745149029833324543899098210881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (280651635681060855629462043775272428075622189961771101138522077763381857440385227874881 : Int) * 20129468730931386618712344687684298166403303965671533151434499935745149029833324543899098210881 = (280651635681060855629462043775272428075622189961771101138522077763381857440385227874881 : Int) * 20129468730931386618712344687684298166403303965671533151434499935745149029833324543899098210881 := rfl
  have hBridge19 : (q11EdgeS004G009082P04LogP3 * (q11EdgeS004G009082P04LogY ^ 2)) = q11EdgeS004G009082P04LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G009082P04LogY ^ 2) 3 q11EdgeS004G009082P04LogP3 q11EdgeS004G009082P04LogP4 q11EdgeS004G009082P04LogP3_exact hBridge19
theorem q11EdgeS004G009082P04LogP5_exact : (q11EdgeS004G009082P04LogY ^ 2) ^ (5 : Nat) = q11EdgeS004G009082P04LogP5 := by
  have hBridge1 : q11EdgeS004G009082P04LogP5 = N3.frac (1148707541008343252938433179494565206224621458001790572271347309696364695196967107083438220397168859934219601) (7582115417168755649204264703828213053561503502207919935087782425636199667787564562453086155123693901713872045545741649) := rfl
  have hBridge2 : q11EdgeS004G009082P04LogP4 = N3.frac (280651635681060855629462043775272428075622189961771101138522077763381857440385227874881) (20129468730931386618712344687684298166403303965671533151434499935745149029833324543899098210881) := rfl
  have hBridge3 : q11EdgeS004G009082P04LogY = N3.frac (63976569239) (613732383127) := rfl
  have hInt4 : (613732383127 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (613732383127 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (376667438098746714298129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (63976569239 : Int) * (63976569239 : Int) * (376667438098746714298129 : Int) = (4093001411592561039121 : Int) * 613732383127 * 613732383127 := rfl
  have hBridge8 : (q11EdgeS004G009082P04LogY * q11EdgeS004G009082P04LogY) = N3.frac (4093001411592561039121) (376667438098746714298129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G009082P04LogY ^ 2) = (q11EdgeS004G009082P04LogY * q11EdgeS004G009082P04LogY) := pow_two q11EdgeS004G009082P04LogY
  have hBridge10 : (q11EdgeS004G009082P04LogY ^ 2) = N3.frac (4093001411592561039121) (376667438098746714298129) := hBridge9.trans hBridge8
  have hInt11 : (20129468730931386618712344687684298166403303965671533151434499935745149029833324543899098210881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (376667438098746714298129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (7582115417168755649204264703828213053561503502207919935087782425636199667787564562453086155123693901713872045545741649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (280651635681060855629462043775272428075622189961771101138522077763381857440385227874881 : Int) * (4093001411592561039121 : Int) * (7582115417168755649204264703828213053561503502207919935087782425636199667787564562453086155123693901713872045545741649 : Int) = (1148707541008343252938433179494565206224621458001790572271347309696364695196967107083438220397168859934219601 : Int) * 20129468730931386618712344687684298166403303965671533151434499935745149029833324543899098210881 * 376667438098746714298129 := rfl
  have hBridge15 : (q11EdgeS004G009082P04LogP4 * (q11EdgeS004G009082P04LogY ^ 2)) = N3.frac (1148707541008343252938433179494565206224621458001790572271347309696364695196967107083438220397168859934219601) (7582115417168755649204264703828213053561503502207919935087782425636199667787564562453086155123693901713872045545741649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (7582115417168755649204264703828213053561503502207919935087782425636199667787564562453086155123693901713872045545741649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (7582115417168755649204264703828213053561503502207919935087782425636199667787564562453086155123693901713872045545741649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1148707541008343252938433179494565206224621458001790572271347309696364695196967107083438220397168859934219601 : Int) * 7582115417168755649204264703828213053561503502207919935087782425636199667787564562453086155123693901713872045545741649 = (1148707541008343252938433179494565206224621458001790572271347309696364695196967107083438220397168859934219601 : Int) * 7582115417168755649204264703828213053561503502207919935087782425636199667787564562453086155123693901713872045545741649 := rfl
  have hBridge19 : (q11EdgeS004G009082P04LogP4 * (q11EdgeS004G009082P04LogY ^ 2)) = q11EdgeS004G009082P04LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G009082P04LogY ^ 2) 4 q11EdgeS004G009082P04LogP4 q11EdgeS004G009082P04LogP5 q11EdgeS004G009082P04LogP4_exact hBridge19
theorem q11EdgeS004G009082P04LogP6_exact : (q11EdgeS004G009082P04LogY ^ 2) ^ (6 : Nat) = q11EdgeS004G009082P04LogP6 := by
  have hBridge1 : q11EdgeS004G009082P04LogP6 = N3.frac (4701661586854168631195369497892318957387805078714759401321537095242005490020136954995193997557960555643975591045981081474766010721) (2855935989553965388908399415697763610234005791023390342446402627340569627328302635413203178606641227471723151132489390676880545598197798074721) := rfl
  have hBridge2 : q11EdgeS004G009082P04LogP5 = N3.frac (1148707541008343252938433179494565206224621458001790572271347309696364695196967107083438220397168859934219601) (7582115417168755649204264703828213053561503502207919935087782425636199667787564562453086155123693901713872045545741649) := rfl
  have hBridge3 : q11EdgeS004G009082P04LogY = N3.frac (63976569239) (613732383127) := rfl
  have hInt4 : (613732383127 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (613732383127 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (376667438098746714298129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (63976569239 : Int) * (63976569239 : Int) * (376667438098746714298129 : Int) = (4093001411592561039121 : Int) * 613732383127 * 613732383127 := rfl
  have hBridge8 : (q11EdgeS004G009082P04LogY * q11EdgeS004G009082P04LogY) = N3.frac (4093001411592561039121) (376667438098746714298129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G009082P04LogY ^ 2) = (q11EdgeS004G009082P04LogY * q11EdgeS004G009082P04LogY) := pow_two q11EdgeS004G009082P04LogY
  have hBridge10 : (q11EdgeS004G009082P04LogY ^ 2) = N3.frac (4093001411592561039121) (376667438098746714298129) := hBridge9.trans hBridge8
  have hInt11 : (7582115417168755649204264703828213053561503502207919935087782425636199667787564562453086155123693901713872045545741649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (376667438098746714298129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2855935989553965388908399415697763610234005791023390342446402627340569627328302635413203178606641227471723151132489390676880545598197798074721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1148707541008343252938433179494565206224621458001790572271347309696364695196967107083438220397168859934219601 : Int) * (4093001411592561039121 : Int) * (2855935989553965388908399415697763610234005791023390342446402627340569627328302635413203178606641227471723151132489390676880545598197798074721 : Int) = (4701661586854168631195369497892318957387805078714759401321537095242005490020136954995193997557960555643975591045981081474766010721 : Int) * 7582115417168755649204264703828213053561503502207919935087782425636199667787564562453086155123693901713872045545741649 * 376667438098746714298129 := rfl
  have hBridge15 : (q11EdgeS004G009082P04LogP5 * (q11EdgeS004G009082P04LogY ^ 2)) = N3.frac (4701661586854168631195369497892318957387805078714759401321537095242005490020136954995193997557960555643975591045981081474766010721) (2855935989553965388908399415697763610234005791023390342446402627340569627328302635413203178606641227471723151132489390676880545598197798074721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2855935989553965388908399415697763610234005791023390342446402627340569627328302635413203178606641227471723151132489390676880545598197798074721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2855935989553965388908399415697763610234005791023390342446402627340569627328302635413203178606641227471723151132489390676880545598197798074721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (4701661586854168631195369497892318957387805078714759401321537095242005490020136954995193997557960555643975591045981081474766010721 : Int) * 2855935989553965388908399415697763610234005791023390342446402627340569627328302635413203178606641227471723151132489390676880545598197798074721 = (4701661586854168631195369497892318957387805078714759401321537095242005490020136954995193997557960555643975591045981081474766010721 : Int) * 2855935989553965388908399415697763610234005791023390342446402627340569627328302635413203178606641227471723151132489390676880545598197798074721 := rfl
  have hBridge19 : (q11EdgeS004G009082P04LogP5 * (q11EdgeS004G009082P04LogY ^ 2)) = q11EdgeS004G009082P04LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G009082P04LogY ^ 2) 5 q11EdgeS004G009082P04LogP5 q11EdgeS004G009082P04LogP6 q11EdgeS004G009082P04LogP5_exact hBridge19
def q11EdgeS004G009082P04LogPositive : QI := ⟨((496094642381 : Rat) / 549755813888), ((992189284765 : Rat) / 1099511627776)⟩
theorem q11EdgeS004G009082P04LogPositive_exact : logPos q11EdgeS004G009082P04LogArgument q11EdgeS004G009082P04LogK = q11EdgeS004G009082P04LogPositive := by
  refine q11LogPos082_exact q11EdgeS004G009082P04LogArgument q11EdgeS004G009082P04LogK q11EdgeS004G009082P04LogDown q11EdgeS004G009082P04LogUp q11EdgeS004G009082P04LogY q11EdgeS004G009082P04LogH0 q11EdgeS004G009082P04LogP6 q11EdgeS004G009082P04LogPositive
    q11EdgeS004G009082P04LogDown_exact q11EdgeS004G009082P04LogUp_exact q11EdgeS004G009082P04LogY_exact q11EdgeS004G009082P04LogH0_exact q11EdgeS004G009082P04LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G009082P04LogDown = N3.frac (338854476183) (274877906944) := rfl
  have hBridge5 : q11EdgeS004G009082P04LogUp = N3.frac (1355417904733) (1099511627776) := rfl
  have hBridge6 : q11EdgeS004G009082P04LogY = N3.frac (63976569239) (613732383127) := rfl
  have hBridge7 : q11EdgeS004G009082P04LogH0 = N3.frac (2397074144560502174551221120148065192517694246442629808212370013350128573045912772564893692790480067659045858541566702852) (2388366356408158029499343381705887111871873603195494779552651464075402895353082837172722138863963579039869694346908619435) := rfl
  have hBridge8 : q11EdgeS004G009082P04LogP6 = N3.frac (4701661586854168631195369497892318957387805078714759401321537095242005490020136954995193997557960555643975591045981081474766010721) (2855935989553965388908399415697763610234005791023390342446402627340569627328302635413203178606641227471723151132489390676880545598197798074721) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt11 : (0 : Int) * 274877906944 < (338854476183 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 338854476182 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS004G009082P04LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (613732383127 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 613732383126 rfl
  have hInt15 : (0 : Int) * 613732383127 ≤ (63976569239 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 63976569239 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS004G009082P04LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (613732383127 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2388366356408158029499343381705887111871873603195494779552651464075402895353082837172722138863963579039869694346908619435 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1465817775698728675349052380336049311774760240371695373524736294018622646587723323764257261202772991825071454059073306871140058273245 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (63976569239 : Int) * (2397074144560502174551221120148065192517694246442629808212370013350128573045912772564893692790480067659045858541566702852 : Int) * (1465817775698728675349052380336049311774760240371695373524736294018622646587723323764257261202772991825071454059073306871140058273245 : Int) = (153356579980491662594786261745151830720994130690168835366343980975381855003024107619952380957484543168638352013660741724547916769628 : Int) * 613732383127 * 2388366356408158029499343381705887111871873603195494779552651464075402895353082837172722138863963579039869694346908619435 := rfl
  have hBridge21 : (q11EdgeS004G009082P04LogY * q11EdgeS004G009082P04LogH0) = N3.frac (153356579980491662594786261745151830720994130690168835366343980975381855003024107619952380957484543168638352013660741724547916769628) (1465817775698728675349052380336049311774760240371695373524736294018622646587723323764257261202772991825071454059073306871140058273245) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1465817775698728675349052380336049311774760240371695373524736294018622646587723323764257261202772991825071454059073306871140058273245 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1465817775698728675349052380336049311774760240371695373524736294018622646587723323764257261202772991825071454059073306871140058273245 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (153356579980491662594786261745151830720994130690168835366343980975381855003024107619952380957484543168638352013660741724547916769628 : Int) * (1465817775698728675349052380336049311774760240371695373524736294018622646587723323764257261202772991825071454059073306871140058273245 : Int) = (306713159960983325189572523490303661441988261380337670732687961950763710006048215239904761914969086337276704027321483449095833539256 : Int) * 1 * 1465817775698728675349052380336049311774760240371695373524736294018622646587723323764257261202772991825071454059073306871140058273245 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS004G009082P04LogY * q11EdgeS004G009082P04LogH0)) = N3.frac (306713159960983325189572523490303661441988261380337670732687961950763710006048215239904761914969086337276704027321483449095833539256) (1465817775698728675349052380336049311774760240371695373524736294018622646587723323764257261202772991825071454059073306871140058273245) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (613732383127 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2855935989553965388908399415697763610234005791023390342446402627340569627328302635413203178606641227471723151132489390676880545598197798074721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1752780400927122155907627346503362794073215540260304099068787307745881883629873442448019811166905343845309150549720702656166032872285924408722451745632567 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (63976569239 : Int) * (4701661586854168631195369497892318957387805078714759401321537095242005490020136954995193997557960555643975591045981081474766010721 : Int) * (1752780400927122155907627346503362794073215540260304099068787307745881883629873442448019811166905343845309150549720702656166032872285924408722451745632567 : Int) = (300796178049722331629452412018096608343593202192630649969873506075657101693491415405512655697004060403787716633779157091654467916215872811319 : Int) * 613732383127 * 2855935989553965388908399415697763610234005791023390342446402627340569627328302635413203178606641227471723151132489390676880545598197798074721 := rfl
  have hBridge31 : (q11EdgeS004G009082P04LogY * q11EdgeS004G009082P04LogP6) = N3.frac (300796178049722331629452412018096608343593202192630649969873506075657101693491415405512655697004060403787716633779157091654467916215872811319) (1752780400927122155907627346503362794073215540260304099068787307745881883629873442448019811166905343845309150549720702656166032872285924408722451745632567) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (613732383127 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (613732383127 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (376667438098746714298129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (63976569239 : Int) * (63976569239 : Int) * (376667438098746714298129 : Int) = (4093001411592561039121 : Int) * 613732383127 * 613732383127 := rfl
  have hBridge36 : (q11EdgeS004G009082P04LogY * q11EdgeS004G009082P04LogY) = N3.frac (4093001411592561039121) (376667438098746714298129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS004G009082P04LogY ^ 2) = (q11EdgeS004G009082P04LogY * q11EdgeS004G009082P04LogY) := pow_two q11EdgeS004G009082P04LogY
  have hBridge38 : (q11EdgeS004G009082P04LogY ^ 2) = N3.frac (4093001411592561039121) (376667438098746714298129) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (376667438098746714298129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (376667438098746714298129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 376667438098746714298129 - (4093001411592561039121 : Int) * 1) * (376667438098746714298129 : Int) = (372574436687154153259008 : Int) * 1 * 376667438098746714298129 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS004G009082P04LogY ^ 2)) = N3.frac (372574436687154153259008) (376667438098746714298129) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (1752780400927122155907627346503362794073215540260304099068787307745881883629873442448019811166905343845309150549720702656166032872285924408722451745632567 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (376667438098746714298129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (1733734070053876554372897492928976023206122649893989187459154910156569441332916986854902607106329656198992345441904362651552283203305319739754142062608384 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (372574436687154153259008 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (300796178049722331629452412018096608343593202192630649969873506075657101693491415405512655697004060403787716633779157091654467916215872811319 : Int) * 376667438098746714298129 * (1733734070053876554372897492928976023206122649893989187459154910156569441332916986854902607106329656198992345441904362651552283203305319739754142062608384 : Int) = (300796178049722331629452412018096608343593202192630649969873506075657101693491415405512655697004060403787716633779157091654467916215872811319 : Int) * 1752780400927122155907627346503362794073215540260304099068787307745881883629873442448019811166905343845309150549720702656166032872285924408722451745632567 * (372574436687154153259008 : Int) := rfl
  have hBridge49 : ((q11EdgeS004G009082P04LogY * q11EdgeS004G009082P04LogP6) / ((1 : Rat) - (q11EdgeS004G009082P04LogY ^ 2))) = N3.frac (300796178049722331629452412018096608343593202192630649969873506075657101693491415405512655697004060403787716633779157091654467916215872811319) (1733734070053876554372897492928976023206122649893989187459154910156569441332916986854902607106329656198992345441904362651552283203305319739754142062608384) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (1733734070053876554372897492928976023206122649893989187459154910156569441332916986854902607106329656198992345441904362651552283203305319739754142062608384 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (866867035026938277186448746464488011603061324946994593729577455078284720666458493427451303553164828099496172720952181325776141601652659869877071031304192 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (300796178049722331629452412018096608343593202192630649969873506075657101693491415405512655697004060403787716633779157091654467916215872811319 : Int) * (866867035026938277186448746464488011603061324946994593729577455078284720666458493427451303553164828099496172720952181325776141601652659869877071031304192 : Int) = (300796178049722331629452412018096608343593202192630649969873506075657101693491415405512655697004060403787716633779157091654467916215872811319 : Int) * 1 * 1733734070053876554372897492928976023206122649893989187459154910156569441332916986854902607106329656198992345441904362651552283203305319739754142062608384 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS004G009082P04LogY * q11EdgeS004G009082P04LogP6) / ((1 : Rat) - (q11EdgeS004G009082P04LogY ^ 2)))) = N3.frac (300796178049722331629452412018096608343593202192630649969873506075657101693491415405512655697004060403787716633779157091654467916215872811319) (866867035026938277186448746464488011603061324946994593729577455078284720666458493427451303553164828099496172720952181325776141601652659869877071031304192) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge60 : (q11EdgeS004G009082P04LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS004G009082P04LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge61 : (q11EdgeS004G009082P04LogK : Rat) = N3.frac (1) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS004G009082P04LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((1355417904733 : Int) * 274877906944 - (338854476183 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge70 : (q11EdgeS004G009082P04LogUp - q11EdgeS004G009082P04LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1355417904732 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (338854476183 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 274877906944 * (1355417904732 : Int) = (1 : Int) * 1099511627776 * (338854476183 : Int) := rfl
  have hBridge76 : ((q11EdgeS004G009082P04LogUp - q11EdgeS004G009082P04LogDown) / q11EdgeS004G009082P04LogDown) = N3.frac (1) (1355417904732) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (1465817775698728675349052380336049311774760240371695373524736294018622646587723323764257261202772991825071454059073306871140058273245 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (866867035026938277186448746464488011603061324946994593729577455078284720666458493427451303553164828099496172720952181325776141601652659869877071031304192 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (91021038677828519104577118378771241218321439119434432341605632783219895669978141809882386873082306950447098135699979039206494868173529286337092458286940160 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((306713159960983325189572523490303661441988261380337670732687961950763710006048215239904761914969086337276704027321483449095833539256 : Int) * 866867035026938277186448746464488011603061324946994593729577455078284720666458493427451303553164828099496172720952181325776141601652659869877071031304192 - (300796178049722331629452412018096608343593202192630649969873506075657101693491415405512655697004060403787716633779157091654467916215872811319 : Int) * 1465817775698728675349052380336049311774760240371695373524736294018622646587723323764257261202772991825071454059073306871140058273245) * (91021038677828519104577118378771241218321439119434432341605632783219895669978141809882386873082306950447098135699979039206494868173529286337092458286940160 : Int) = (19045580466135144087020403825751454002110889782381366428819767578037635674108102484839052499010566488943592389701900503637013566124315773584774430605414513 : Int) * 1465817775698728675349052380336049311774760240371695373524736294018622646587723323764257261202772991825071454059073306871140058273245 * 866867035026938277186448746464488011603061324946994593729577455078284720666458493427451303553164828099496172720952181325776141601652659869877071031304192 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS004G009082P04LogY * q11EdgeS004G009082P04LogH0)) - ((2 : Rat) * ((q11EdgeS004G009082P04LogY * q11EdgeS004G009082P04LogP6) / ((1 : Rat) - (q11EdgeS004G009082P04LogY ^ 2))))) = N3.frac (19045580466135144087020403825751454002110889782381366428819767578037635674108102484839052499010566488943592389701900503637013566124315773584774430605414513) (91021038677828519104577118378771241218321439119434432341605632783219895669978141809882386873082306950447098135699979039206494868173529286337092458286940160) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS004G009082P04LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (91021038677828519104577118378771241218321439119434432341605632783219895669978141809882386873082306950447098135699979039206494868173529286337092458286940160 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (8680442683966495428521835172536014673072952186530535921249926832506169859884084874141920745189886755985936940736768630905770766084053925164899106816000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((19045580466135144087020403825751454002110889782381366428819767578037635674108102484839052499010566488943592389701900503637013566124315773584774430605414513 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 91021038677828519104577118378771241218321439119434432341605632783219895669978141809882386873082306950447098135699979039206494868173529286337092458286940160) * (8680442683966495428521835172536014673072952186530535921249926832506169859884084874141920745189886755985936940736768630905770766084053925164899106816000000000000000000000 : Int) = (7833152465563746861824757884044861035273500414830510013427824959698312336829929877135800764571941658550927131225764117508544305674759339539736946044274248395191829076897 : Int) * 91021038677828519104577118378771241218321439119434432341605632783219895669978141809882386873082306950447098135699979039206494868173529286337092458286940160 * 1000000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS004G009082P04LogY * q11EdgeS004G009082P04LogH0)) - ((2 : Rat) * ((q11EdgeS004G009082P04LogY * q11EdgeS004G009082P04LogP6) / ((1 : Rat) - (q11EdgeS004G009082P04LogY ^ 2))))) + ((q11EdgeS004G009082P04LogK : Rat) * L2.lo)) = N3.frac (7833152465563746861824757884044861035273500414830510013427824959698312336829929877135800764571941658550927131225764117508544305674759339539736946044274248395191829076897) (8680442683966495428521835172536014673072952186530535921249926832506169859884084874141920745189886755985936940736768630905770766084053925164899106816000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (1465817775698728675349052380336049311774760240371695373524736294018622646587723323764257261202772991825071454059073306871140058273245 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (866867035026938277186448746464488011603061324946994593729577455078284720666458493427451303553164828099496172720952181325776141601652659869877071031304192 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (91021038677828519104577118378771241218321439119434432341605632783219895669978141809882386873082306950447098135699979039206494868173529286337092458286940160 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((306713159960983325189572523490303661441988261380337670732687961950763710006048215239904761914969086337276704027321483449095833539256 : Int) * 866867035026938277186448746464488011603061324946994593729577455078284720666458493427451303553164828099496172720952181325776141601652659869877071031304192 + (300796178049722331629452412018096608343593202192630649969873506075657101693491415405512655697004060403787716633779157091654467916215872811319 : Int) * 1465817775698728675349052380336049311774760240371695373524736294018622646587723323764257261202772991825071454059073306871140058273245) * (91021038677828519104577118378771241218321439119434432341605632783219895669978141809882386873082306950447098135699979039206494868173529286337092458286940160 : Int) = (19045580466198311284410845515393639008634690070133521001280220014531309110383990476194685696245724146639963242386695924130107189113563211847179763895791503 : Int) * 1465817775698728675349052380336049311774760240371695373524736294018622646587723323764257261202772991825071454059073306871140058273245 * 866867035026938277186448746464488011603061324946994593729577455078284720666458493427451303553164828099496172720952181325776141601652659869877071031304192 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS004G009082P04LogY * q11EdgeS004G009082P04LogH0)) + ((2 : Rat) * ((q11EdgeS004G009082P04LogY * q11EdgeS004G009082P04LogP6) / ((1 : Rat) - (q11EdgeS004G009082P04LogY ^ 2))))) = N3.frac (19045580466198311284410845515393639008634690070133521001280220014531309110383990476194685696245724146639963242386695924130107189113563211847179763895791503) (91021038677828519104577118378771241218321439119434432341605632783219895669978141809882386873082306950447098135699979039206494868173529286337092458286940160) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (91021038677828519104577118378771241218321439119434432341605632783219895669978141809882386873082306950447098135699979039206494868173529286337092458286940160 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1355417904732 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (91021038677828519104577118378771241218321439119434432341605632783219895669978141809882386873082306950447098135699979039206494868173529286337092458286940160 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((19045580466198311284410845515393639008634690070133521001280220014531309110383990476194685696245724146639963242386695924130107189113563211847179763895791503 : Int) * 1355417904732 + (1 : Int) * 91021038677828519104577118378771241218321439119434432341605632783219895669978141809882386873082306950447098135699979039206494868173529286337092458286940160) * (91021038677828519104577118378771241218321439119434432341605632783219895669978141809882386873082306950447098135699979039206494868173529286337092458286940160 : Int) = (19045580466265464771435074882960589209788122446495290632753687006673850407768888872803317564732805795179658598380304001442607309701063143970050393301610383 : Int) * 91021038677828519104577118378771241218321439119434432341605632783219895669978141809882386873082306950447098135699979039206494868173529286337092458286940160 * 1355417904732 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS004G009082P04LogY * q11EdgeS004G009082P04LogH0)) + ((2 : Rat) * ((q11EdgeS004G009082P04LogY * q11EdgeS004G009082P04LogP6) / ((1 : Rat) - (q11EdgeS004G009082P04LogY ^ 2))))) + ((q11EdgeS004G009082P04LogUp - q11EdgeS004G009082P04LogDown) / q11EdgeS004G009082P04LogDown)) = N3.frac (19045580466265464771435074882960589209788122446495290632753687006673850407768888872803317564732805795179658598380304001442607309701063143970050393301610383) (91021038677828519104577118378771241218321439119434432341605632783219895669978141809882386873082306950447098135699979039206494868173529286337092458286940160) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS004G009082P04LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (91021038677828519104577118378771241218321439119434432341605632783219895669978141809882386873082306950447098135699979039206494868173529286337092458286940160 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (8680442683966495428521835172536014673072952186530535921249926832506169859884084874141920745189886755985936940736768630905770766084053925164899106816000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((19045580466265464771435074882960589209788122446495290632753687006673850407768888872803317564732805795179658598380304001442607309701063143970050393301610383 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 91021038677828519104577118378771241218321439119434432341605632783219895669978141809882386873082306950447098135699979039206494868173529286337092458286940160) * (8680442683966495428521835172536014673072952186530535921249926832506169859884084874141920745189886755985936940736768630905770766084053925164899106816000000000000000000000 : Int) = (7833152465576175210795713932618065431214453648787104046206778594700033639434833290979669493342409173356334521396003165966266096151791748199145749751813749517317177402463 : Int) * 91021038677828519104577118378771241218321439119434432341605632783219895669978141809882386873082306950447098135699979039206494868173529286337092458286940160 * 500000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS004G009082P04LogY * q11EdgeS004G009082P04LogH0)) + ((2 : Rat) * ((q11EdgeS004G009082P04LogY * q11EdgeS004G009082P04LogP6) / ((1 : Rat) - (q11EdgeS004G009082P04LogY ^ 2))))) + ((q11EdgeS004G009082P04LogUp - q11EdgeS004G009082P04LogDown) / q11EdgeS004G009082P04LogDown)) + ((q11EdgeS004G009082P04LogK : Rat) * L2.hi)) = N3.frac (7833152465576175210795713932618065431214453648787104046206778594700033639434833290979669493342409173356334521396003165966266096151791748199145749751813749517317177402463) (8680442683966495428521835172536014673072952186530535921249926832506169859884084874141920745189886755985936940736768630905770766084053925164899106816000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (8680442683966495428521835172536014673072952186530535921249926832506169859884084874141920745189886755985936940736768630905770766084053925164899106816000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (992189284762 : Int) * 8680442683966495428521835172536014673072952186530535921249926832506169859884084874141920745189886755985936940736768630905770766084053925164899106816000000000000000000000 ≤ (7833152465563746861824757884044861035273500414830510013427824959698312336829929877135800764571941658550927131225764117508544305674759339539736946044274248395191829076897 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7330393141728960005091351739093303866148870034781777939964150117466667383744850608877132552771884087953013777757026501404083871594930480327383879764323720113787945091072 rfl
  have hInt114 : (7833152465563746861824757884044861035273500414830510013427824959698312336829929877135800764571941658550927131225764117508544305674759339539736946044274248395191829076897 : Int) * 1099511627776 < ((992189284762 : Int)+1) * 8680442683966495428521835172536014673072952186530535921249926832506169859884084874141920745189886755985936940736768630905770766084053925164899106816000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1350049542237535423430483433442710806924082151748757981285776715039502476139234265264788192418002668032923162979742129501686894489123444837515227051676279886212054908927 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS004G009082P04LogY * q11EdgeS004G009082P04LogH0)) - ((2 : Rat) * ((q11EdgeS004G009082P04LogY * q11EdgeS004G009082P04LogP6) / ((1 : Rat) - (q11EdgeS004G009082P04LogY ^ 2))))) + ((q11EdgeS004G009082P04LogK : Rat) * L2.lo))) = N3.frac (992189284762) 1099511627776 := root129_rdn_cert (992189284762 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (8680442683966495428521835172536014673072952186530535921249926832506169859884084874141920745189886755985936940736768630905770766084053925164899106816000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((992189284765 : Int)-1) * 8680442683966495428521835172536014673072952186530535921249926832506169859884084874141920745189886755985936940736768630905770766084053925164899106816000000000000000000000 < (7833152465576175210795713932618065431214453648787104046206778594700033639434833290979669493342409173356334521396003165966266096151791748199145749751813749517317177402463 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3634621981420028661724569071417571968709027571316318112239054441466749218708159948273871342614970028880617817070517403539661526439434372299206388739344026267856601612287 rfl
  have hInt118 : (7833152465576175210795713932618065431214453648787104046206778594700033639434833290979669493342409173356334521396003165966266096151791748199145749751813749517317177402463 : Int) * 1099511627776 ≤ (992189284765 : Int) * 8680442683966495428521835172536014673072952186530535921249926832506169859884084874141920745189886755985936940736768630905770766084053925164899106816000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5045820702546466766797266101118442704363924615214217809010872391039420641175924925868049402574916727105319123666251227366109239644619552865692718076655973732143398387712 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS004G009082P04LogY * q11EdgeS004G009082P04LogH0)) + ((2 : Rat) * ((q11EdgeS004G009082P04LogY * q11EdgeS004G009082P04LogP6) / ((1 : Rat) - (q11EdgeS004G009082P04LogY ^ 2))))) + ((q11EdgeS004G009082P04LogUp - q11EdgeS004G009082P04LogDown) / q11EdgeS004G009082P04LogDown)) + ((q11EdgeS004G009082P04LogK : Rat) * L2.hi))) = N3.frac (992189284765) 1099511627776 := root129_rup_cert (992189284765 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS004G009082P04LogPositive.lo = N3.frac (496094642381) (549755813888) := rfl
  have hBridge121 : q11EdgeS004G009082P04LogPositive.hi = N3.frac (992189284765) (1099511627776) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (992189284762 : Int) * 549755813888 = (496094642381 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS004G009082P04LogY * q11EdgeS004G009082P04LogH0)) - ((2 : Rat) * ((q11EdgeS004G009082P04LogY * q11EdgeS004G009082P04LogP6) / ((1 : Rat) - (q11EdgeS004G009082P04LogY ^ 2))))) + ((q11EdgeS004G009082P04LogK : Rat) * L2.lo))) = q11EdgeS004G009082P04LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (992189284765 : Int) * 1099511627776 = (992189284765 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS004G009082P04LogY * q11EdgeS004G009082P04LogH0)) + ((2 : Rat) * ((q11EdgeS004G009082P04LogY * q11EdgeS004G009082P04LogP6) / ((1 : Rat) - (q11EdgeS004G009082P04LogY ^ 2))))) + ((q11EdgeS004G009082P04LogUp - q11EdgeS004G009082P04LogDown) / q11EdgeS004G009082P04LogDown)) + ((q11EdgeS004G009082P04LogK : Rat) * L2.hi))) = q11EdgeS004G009082P04LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS004G009082P04LogValue : QI := ⟨((496094642381 : Rat) / 549755813888), ((992189284765 : Rat) / 1099511627776)⟩
theorem q11EdgeS004G009082P04LogValue_exact : logI q11EdgeS004G009082P04LogArgument = q11EdgeS004G009082P04LogValue := by
  refine q11LogI082_exact q11EdgeS004G009082P04LogArgument q11EdgeS004G009082P04LogK q11EdgeS004G009082P04LogPositive q11EdgeS004G009082P04LogValue q11EdgeS004G009082P04LogK_exact q11EdgeS004G009082P04LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G009082P04LogArgument = N3.frac (18149917323394442294013097971520359653561) (7361583859325835640989132708864025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (7361583859325835640989132708864025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7361583859325835640989132708864024999999 rfl
  have hInt7 : (0 : Int) * 7361583859325835640989132708864025000000 < (18149917323394442294013097971520359653561 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 18149917323394442294013097971520359653560 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS004G009082P04LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G009082P04LogPositive.lo = N3.frac (496094642381) (549755813888) := rfl
  have hBridge10 : q11EdgeS004G009082P04LogPositive.hi = N3.frac (992189284765) (1099511627776) := rfl
  have hBridge11 : q11EdgeS004G009082P04LogValue.lo = N3.frac (496094642381) (549755813888) := rfl
  have hBridge12 : q11EdgeS004G009082P04LogValue.hi = N3.frac (992189284765) (1099511627776) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (496094642381 : Int) * 549755813888 = (496094642381 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS004G009082P04LogPositive.lo = q11EdgeS004G009082P04LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (992189284765 : Int) * 1099511627776 = (992189284765 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS004G009082P04LogPositive.hi = q11EdgeS004G009082P04LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS004G009082P04AtanMagnitude : Rat := ((122497509510088781419 : Rat) / 56073857431250000000)
def q11EdgeS004G009082P04AtanReduced : Rat := ((56073857431250000000 : Rat) / 122497509510088781419)
def q11EdgeS004G009082P04AtanRatio : Rat := ((-10349794647588781419 : Rat) / 301068876451427562838)
def q11EdgeS004G009082P04AtanDown : Rat := ((-9449432049 : Rat) / 274877906944)
def q11EdgeS004G009082P04AtanUp : Rat := ((-37797728195 : Rat) / 1099511627776)
def q11EdgeS004G009082P04AtanIndex : Nat := 2
theorem q11EdgeS004G009082P04AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS004G009082P04AtanArgument = q11EdgeS004G009082P04AtanMagnitude := by
  have hBridge1 : q11EdgeS004G009082P04AtanArgument = N3.frac (122497509510088781419) (56073857431250000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (56073857431250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 56073857431249999999 rfl
  have hInt5 : (0 : Int) * 56073857431250000000 ≤ (122497509510088781419 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 122497509510088781419 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS004G009082P04AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G009082P04AtanMagnitude = N3.frac (122497509510088781419) (56073857431250000000) := rfl
  have hInt8 : (56073857431250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (56073857431250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (122497509510088781419 : Int) * 56073857431250000000 = (122497509510088781419 : Int) * 56073857431250000000 := rfl
  have hBridge11 : q11EdgeS004G009082P04AtanArgument = q11EdgeS004G009082P04AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G009082P04AtanReduced_exact : q11AtanPArg082 q11EdgeS004G009082P04AtanMagnitude = q11EdgeS004G009082P04AtanReduced := by
  have hBridge1 : q11EdgeS004G009082P04AtanMagnitude = N3.frac (122497509510088781419) (56073857431250000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (56073857431250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 56073857431249999999 rfl
  have hInt5 : (1 : Int) * 56073857431250000000 < (122497509510088781419 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 66423652078838781418 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS004G009082P04AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (56073857431250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (122497509510088781419 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (122497509510088781419 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 56073857431250000000 * (122497509510088781419 : Int) = (56073857431250000000 : Int) * 1 * (122497509510088781419 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS004G009082P04AtanMagnitude) = N3.frac (56073857431250000000) (122497509510088781419) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS004G009082P04AtanReduced = N3.frac (56073857431250000000) (122497509510088781419) := rfl
  have hInt14 : (122497509510088781419 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (122497509510088781419 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (56073857431250000000 : Int) * 122497509510088781419 = (56073857431250000000 : Int) * 122497509510088781419 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS004G009082P04AtanMagnitude) = q11EdgeS004G009082P04AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS004G009082P04AtanIndex_exact : atIdx q11EdgeS004G009082P04AtanReduced = q11EdgeS004G009082P04AtanIndex := by
  have hBridge1 : q11EdgeS004G009082P04AtanReduced = N3.frac (56073857431250000000) (122497509510088781419) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (122497509510088781419 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 122497509510088781418 rfl
  have hInt12 : (1 : Int) * 122497509510088781419 ≤ (56073857431250000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 326093349939911218581 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS004G009082P04AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt23 : 0 < (122497509510088781419 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 122497509510088781418 rfl
  have hInt24 : (3 : Int) * 122497509510088781419 ≤ (56073857431250000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 81098330919733655743 rfl
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS004G009082P04AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := rfl
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (122497509510088781419 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 122497509510088781418 rfl
  have hInt35 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt36 : (56073857431250000000 : Int) * 8 < (5 : Int) * 122497509510088781419 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 163896688100443907094 rfl
  have hBridge37 : q11EdgeS004G009082P04AtanReduced < ((5 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge33] using N3.lt hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_pos hBridge37, q11EdgeS004G009082P04AtanIndex]
theorem q11EdgeS004G009082P04AtanRatio_exact : (q11EdgeS004G009082P04AtanReduced - (q11EdgeS004G009082P04AtanIndex : Rat) / 4) / (1 + q11EdgeS004G009082P04AtanReduced * ((q11EdgeS004G009082P04AtanIndex : Rat) / 4)) = q11EdgeS004G009082P04AtanRatio := by
  have hBridge1 : q11EdgeS004G009082P04AtanReduced = N3.frac (56073857431250000000) (122497509510088781419) := rfl
  have hBridge2 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge3 : (q11EdgeS004G009082P04AtanIndex : Rat) = (2 : Rat) := by simp only [q11EdgeS004G009082P04AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS004G009082P04AtanIndex : Rat) = N3.frac (2) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2 : Int) * 1 * (2 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS004G009082P04AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (2) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (122497509510088781419 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (244995019020177562838 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((56073857431250000000 : Int) * 2 - (1 : Int) * 122497509510088781419) * (244995019020177562838 : Int) = (-10349794647588781419 : Int) * 122497509510088781419 * 2 := rfl
  have hBridge16 : (q11EdgeS004G009082P04AtanReduced - ((q11EdgeS004G009082P04AtanIndex : Rat) / (4 : Rat))) = N3.frac (-10349794647588781419) (244995019020177562838) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (122497509510088781419 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (122497509510088781419 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (56073857431250000000 : Int) * (1 : Int) * (122497509510088781419 : Int) = (28036928715625000000 : Int) * 122497509510088781419 * 2 := rfl
  have hBridge22 : (q11EdgeS004G009082P04AtanReduced * ((q11EdgeS004G009082P04AtanIndex : Rat) / (4 : Rat))) = N3.frac (28036928715625000000) (122497509510088781419) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (122497509510088781419 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (122497509510088781419 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 122497509510088781419 + (28036928715625000000 : Int) * 1) * (122497509510088781419 : Int) = (150534438225713781419 : Int) * 1 * 122497509510088781419 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS004G009082P04AtanReduced * ((q11EdgeS004G009082P04AtanIndex : Rat) / (4 : Rat)))) = N3.frac (150534438225713781419) (122497509510088781419) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (244995019020177562838 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (122497509510088781419 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (301068876451427562838 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (150534438225713781419 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-10349794647588781419 : Int) * 122497509510088781419 * (301068876451427562838 : Int) = (-10349794647588781419 : Int) * 244995019020177562838 * (150534438225713781419 : Int) := rfl
  have hBridge33 : ((q11EdgeS004G009082P04AtanReduced - ((q11EdgeS004G009082P04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G009082P04AtanReduced * ((q11EdgeS004G009082P04AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-10349794647588781419) (301068876451427562838) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS004G009082P04AtanRatio = N3.frac (-10349794647588781419) (301068876451427562838) := rfl
  have hInt35 : (301068876451427562838 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (301068876451427562838 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-10349794647588781419 : Int) * 301068876451427562838 = (-10349794647588781419 : Int) * 301068876451427562838 := rfl
  have hBridge38 : ((q11EdgeS004G009082P04AtanReduced - ((q11EdgeS004G009082P04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G009082P04AtanReduced * ((q11EdgeS004G009082P04AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS004G009082P04AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS004G009082P04AtanDown_exact : rdn q11EdgeS004G009082P04AtanRatio = q11EdgeS004G009082P04AtanDown := by
  have hBridge1 : q11EdgeS004G009082P04AtanRatio = N3.frac (-10349794647588781419) (301068876451427562838) := rfl
  have hInt2 : 0 < (301068876451427562838 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-37797728196 : Int) * 301068876451427562838 ≤ (-10349794647588781419 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 268490684852481286104 rfl
  have hInt4 : (-10349794647588781419 : Int) * 1099511627776 < ((-37797728196 : Int)+1) * 301068876451427562838 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 32578191598946276733 rfl
  have hBridge5 : (rdn q11EdgeS004G009082P04AtanRatio) = N3.frac (-37797728196) 1099511627776 := root129_rdn_cert (-37797728196 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G009082P04AtanDown = N3.frac (-9449432049) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-37797728196 : Int) * 274877906944 = (-9449432049 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS004G009082P04AtanRatio) = q11EdgeS004G009082P04AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS004G009082P04AtanUp_exact : rup q11EdgeS004G009082P04AtanRatio = q11EdgeS004G009082P04AtanUp := by
  have hBridge1 : q11EdgeS004G009082P04AtanRatio = N3.frac (-10349794647588781419) (301068876451427562838) := rfl
  have hInt2 : 0 < (301068876451427562838 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-37797728195 : Int)-1) * 301068876451427562838 < (-10349794647588781419 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 268490684852481286103 rfl
  have hInt4 : (-10349794647588781419 : Int) * 1099511627776 ≤ (-37797728195 : Int) * 301068876451427562838 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 32578191598946276734 rfl
  have hBridge5 : (rup q11EdgeS004G009082P04AtanRatio) = N3.frac (-37797728195) 1099511627776 := root129_rup_cert (-37797728195 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G009082P04AtanUp = N3.frac (-37797728195) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-37797728195 : Int) * 1099511627776 = (-37797728195 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS004G009082P04AtanRatio) = q11EdgeS004G009082P04AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS004G009082P04AtanH0 : Rat := ((947737556790038565049465416159271499871483509112379747164186471177716569197282225058484586268448904150805784256460477 : Rat) / (385 * 2 ^ 380))
def q11EdgeS004G009082P04AtanH1 : Rat := ((12539251732354676929465095963544802568597575264128486841836507432003952974695292229648872630249 : Rat) / (1155 * 2 ^ 304))
def q11EdgeS004G009082P04AtanH2 : Rat := ((33186642916630355535620644406925927469415876842117490304219078149027837 : Rat) / (385 * 2 ^ 228))
def q11EdgeS004G009082P04AtanH3 : Rat := ((62741232565531593849633380960576548644383709255 : Rat) / (77 * 2 ^ 152))
def q11EdgeS004G009082P04AtanH4 : Rat := ((830332875090619542564887 : Rat) / (99 * 2 ^ 76))
def q11EdgeS004G009082P04AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G009082P04AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G009082P04AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G009082P04AtanP1 : Rat := ((89291766048668338401 : Rat) / (1 * 2 ^ 76))
def q11EdgeS004G009082P04AtanP2 : Rat := ((7973019484090119770590419494714251236801 : Rat) / (1 * 2 ^ 152))
def q11EdgeS004G009082P04AtanP3 : Rat := ((711924990474849307796997803939578181838946090555963852695201 : Rat) / (1 * 2 ^ 228))
def q11EdgeS004G009082P04AtanP4 : Rat := ((63569039693680679629630171203231590085453865915472075055691996026659758176713601 : Rat) / (1 * 2 ^ 304))
def q11EdgeS004G009082P04AtanP5 : Rat := ((5676191820266646459848556611069402104316706970171893559455161287761521872584322038142490291527292001 : Rat) / (1 * 2 ^ 380))
def q11EdgeS004G009082P04AtanP6 : Rat := ((506837192062614277635251032314700274817486392780784697190058478089576677589493784980159307127807486931871156231808430401 : Rat) / (1 * 2 ^ 456))
theorem q11EdgeS004G009082P04AtanH6_exact : hsum (-q11EdgeS004G009082P04AtanDown ^ 2) 6 0 = q11EdgeS004G009082P04AtanH6 := by
  have hBridge1 : q11EdgeS004G009082P04AtanDown = N3.frac (-9449432049) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-9449432049 : Int) * (-9449432049 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (89291766048668338401 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS004G009082P04AtanDown * q11EdgeS004G009082P04AtanDown) = N3.frac (89291766048668338401) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G009082P04AtanDown ^ 2) = (q11EdgeS004G009082P04AtanDown * q11EdgeS004G009082P04AtanDown) := pow_two q11EdgeS004G009082P04AtanDown
  have hBridge8 : (q11EdgeS004G009082P04AtanDown ^ 2) = N3.frac (89291766048668338401) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G009082P04AtanDown ^ 2)) = N3.frac (-89291766048668338401) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (89291766048668338401) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G009082P04AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS004G009082P04AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS004G009082P04AtanH5_exact : hsum (-q11EdgeS004G009082P04AtanDown ^ 2) 5 1 = q11EdgeS004G009082P04AtanH5 := by
  have hBridge1 : q11EdgeS004G009082P04AtanDown = N3.frac (-9449432049) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-9449432049 : Int) * (-9449432049 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (89291766048668338401 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS004G009082P04AtanDown * q11EdgeS004G009082P04AtanDown) = N3.frac (89291766048668338401) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G009082P04AtanDown ^ 2) = (q11EdgeS004G009082P04AtanDown * q11EdgeS004G009082P04AtanDown) := pow_two q11EdgeS004G009082P04AtanDown
  have hBridge8 : (q11EdgeS004G009082P04AtanDown ^ 2) = N3.frac (89291766048668338401) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G009082P04AtanDown ^ 2)) = N3.frac (-89291766048668338401) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (89291766048668338401) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G009082P04AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G009082P04AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-89291766048668338401 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS004G009082P04AtanDown ^ 2)) * q11EdgeS004G009082P04AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G009082P04AtanDown ^ 2)) * q11EdgeS004G009082P04AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G009082P04AtanDown ^ 2)) * q11EdgeS004G009082P04AtanH6)) = q11EdgeS004G009082P04AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G009082P04AtanDown ^ 2) 5 0 q11EdgeS004G009082P04AtanH6 q11EdgeS004G009082P04AtanH5 q11EdgeS004G009082P04AtanH6_exact hBridge33
private theorem root158SharedFracBridge_cab68184ef5b10f7 : q11EdgeS004G009082P04AtanH4 = N3.frac (830332875090619542564887) (((99 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS004G009082P04AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G009082P04AtanH4_exact : hsum (-q11EdgeS004G009082P04AtanDown ^ 2) 4 2 = q11EdgeS004G009082P04AtanH4 := by
  have hBridge1 : q11EdgeS004G009082P04AtanDown = N3.frac (-9449432049) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-9449432049 : Int) * (-9449432049 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (89291766048668338401 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS004G009082P04AtanDown * q11EdgeS004G009082P04AtanDown) = N3.frac (89291766048668338401) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G009082P04AtanDown ^ 2) = (q11EdgeS004G009082P04AtanDown * q11EdgeS004G009082P04AtanDown) := pow_two q11EdgeS004G009082P04AtanDown
  have hBridge8 : (q11EdgeS004G009082P04AtanDown ^ 2) = N3.frac (89291766048668338401) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G009082P04AtanDown ^ 2)) = N3.frac (-89291766048668338401) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (89291766048668338401) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G009082P04AtanH4 = N3.frac (830332875090619542564887) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_cab68184ef5b10f7
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G009082P04AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-89291766048668338401 : Int) * (1 : Int) * (((11 * 2 ^ 76 : Nat) : Int) : Int) = (-89291766048668338401 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS004G009082P04AtanDown ^ 2)) * q11EdgeS004G009082P04AtanH5) = N3.frac (-89291766048668338401) (((11 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 76 : Nat) : Int) + (-89291766048668338401 : Int) * 9) * (((99 * 2 ^ 76 : Nat) : Int) : Int) = (830332875090619542564887 : Int) * 9 * ((11 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G009082P04AtanDown ^ 2)) * q11EdgeS004G009082P04AtanH5)) = N3.frac (830332875090619542564887) (((99 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (830332875090619542564887 : Int) * ((99 * 2 ^ 76 : Nat) : Int) = (830332875090619542564887 : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G009082P04AtanDown ^ 2)) * q11EdgeS004G009082P04AtanH5)) = q11EdgeS004G009082P04AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G009082P04AtanDown ^ 2) 4 1 q11EdgeS004G009082P04AtanH5 q11EdgeS004G009082P04AtanH4 q11EdgeS004G009082P04AtanH5_exact hBridge33
private theorem root158SharedFracBridge_17171d22cb18a87d : q11EdgeS004G009082P04AtanH3 = N3.frac (62741232565531593849633380960576548644383709255) (((77 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS004G009082P04AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G009082P04AtanH3_exact : hsum (-q11EdgeS004G009082P04AtanDown ^ 2) 3 3 = q11EdgeS004G009082P04AtanH3 := by
  have hBridge1 : q11EdgeS004G009082P04AtanDown = N3.frac (-9449432049) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-9449432049 : Int) * (-9449432049 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (89291766048668338401 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS004G009082P04AtanDown * q11EdgeS004G009082P04AtanDown) = N3.frac (89291766048668338401) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G009082P04AtanDown ^ 2) = (q11EdgeS004G009082P04AtanDown * q11EdgeS004G009082P04AtanDown) := pow_two q11EdgeS004G009082P04AtanDown
  have hBridge8 : (q11EdgeS004G009082P04AtanDown ^ 2) = N3.frac (89291766048668338401) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G009082P04AtanDown ^ 2)) = N3.frac (-89291766048668338401) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (89291766048668338401) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G009082P04AtanH3 = N3.frac (62741232565531593849633380960576548644383709255) (((77 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_17171d22cb18a87d
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G009082P04AtanH4 = N3.frac (830332875090619542564887) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_cab68184ef5b10f7
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-89291766048668338401 : Int) * (830332875090619542564887 : Int) * (((11 * 2 ^ 152 : Nat) : Int) : Int) = (-8237987647234416704457385028748193779591743 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G009082P04AtanDown ^ 2)) * q11EdgeS004G009082P04AtanH4) = N3.frac (-8237987647234416704457385028748193779591743) (((11 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 152 : Nat) : Int) + (-8237987647234416704457385028748193779591743 : Int) * 7) * (((77 * 2 ^ 152 : Nat) : Int) : Int) = (62741232565531593849633380960576548644383709255 : Int) * 7 * ((11 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G009082P04AtanDown ^ 2)) * q11EdgeS004G009082P04AtanH4)) = N3.frac (62741232565531593849633380960576548644383709255) (((77 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (62741232565531593849633380960576548644383709255 : Int) * ((77 * 2 ^ 152 : Nat) : Int) = (62741232565531593849633380960576548644383709255 : Int) * ((77 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G009082P04AtanDown ^ 2)) * q11EdgeS004G009082P04AtanH4)) = q11EdgeS004G009082P04AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G009082P04AtanDown ^ 2) 3 2 q11EdgeS004G009082P04AtanH4 q11EdgeS004G009082P04AtanH3 q11EdgeS004G009082P04AtanH4_exact hBridge33
private theorem root158SharedFracBridge_9a4fa141b371954b : q11EdgeS004G009082P04AtanH2 = N3.frac (33186642916630355535620644406925927469415876842117490304219078149027837) (((385 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS004G009082P04AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G009082P04AtanH2_exact : hsum (-q11EdgeS004G009082P04AtanDown ^ 2) 2 4 = q11EdgeS004G009082P04AtanH2 := by
  have hBridge1 : q11EdgeS004G009082P04AtanDown = N3.frac (-9449432049) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-9449432049 : Int) * (-9449432049 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (89291766048668338401 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS004G009082P04AtanDown * q11EdgeS004G009082P04AtanDown) = N3.frac (89291766048668338401) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G009082P04AtanDown ^ 2) = (q11EdgeS004G009082P04AtanDown * q11EdgeS004G009082P04AtanDown) := pow_two q11EdgeS004G009082P04AtanDown
  have hBridge8 : (q11EdgeS004G009082P04AtanDown ^ 2) = N3.frac (89291766048668338401) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G009082P04AtanDown ^ 2)) = N3.frac (-89291766048668338401) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (89291766048668338401) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G009082P04AtanH2 = N3.frac (33186642916630355535620644406925927469415876842117490304219078149027837) (((385 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_9a4fa141b371954b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G009082P04AtanH3 = N3.frac (62741232565531593849633380960576548644383709255) (((77 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_17171d22cb18a87d
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-89291766048668338401 : Int) * (62741232565531593849633380960576548644383709255 : Int) * (((77 * 2 ^ 228 : Nat) : Int) : Int) = (-5602275459846538281823636056451504101017017290498998500113935601255 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((77 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G009082P04AtanDown ^ 2)) * q11EdgeS004G009082P04AtanH3) = N3.frac (-5602275459846538281823636056451504101017017290498998500113935601255) (((77 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 228 : Nat) : Int) + (-5602275459846538281823636056451504101017017290498998500113935601255 : Int) * 5) * (((385 * 2 ^ 228 : Nat) : Int) : Int) = (33186642916630355535620644406925927469415876842117490304219078149027837 : Int) * 5 * ((77 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G009082P04AtanDown ^ 2)) * q11EdgeS004G009082P04AtanH3)) = N3.frac (33186642916630355535620644406925927469415876842117490304219078149027837) (((385 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (33186642916630355535620644406925927469415876842117490304219078149027837 : Int) * ((385 * 2 ^ 228 : Nat) : Int) = (33186642916630355535620644406925927469415876842117490304219078149027837 : Int) * ((385 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G009082P04AtanDown ^ 2)) * q11EdgeS004G009082P04AtanH3)) = q11EdgeS004G009082P04AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G009082P04AtanDown ^ 2) 2 3 q11EdgeS004G009082P04AtanH3 q11EdgeS004G009082P04AtanH2 q11EdgeS004G009082P04AtanH3_exact hBridge33
private theorem root158SharedFracBridge_fc12735662c08af9 : q11EdgeS004G009082P04AtanH1 = N3.frac (12539251732354676929465095963544802568597575264128486841836507432003952974695292229648872630249) (((1155 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS004G009082P04AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G009082P04AtanH1_exact : hsum (-q11EdgeS004G009082P04AtanDown ^ 2) 1 5 = q11EdgeS004G009082P04AtanH1 := by
  have hBridge1 : q11EdgeS004G009082P04AtanDown = N3.frac (-9449432049) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-9449432049 : Int) * (-9449432049 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (89291766048668338401 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS004G009082P04AtanDown * q11EdgeS004G009082P04AtanDown) = N3.frac (89291766048668338401) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G009082P04AtanDown ^ 2) = (q11EdgeS004G009082P04AtanDown * q11EdgeS004G009082P04AtanDown) := pow_two q11EdgeS004G009082P04AtanDown
  have hBridge8 : (q11EdgeS004G009082P04AtanDown ^ 2) = N3.frac (89291766048668338401) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G009082P04AtanDown ^ 2)) = N3.frac (-89291766048668338401) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (89291766048668338401) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G009082P04AtanH1 = N3.frac (12539251732354676929465095963544802568597575264128486841836507432003952974695292229648872630249) (((1155 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_fc12735662c08af9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G009082P04AtanH2 = N3.frac (33186642916630355535620644406925927469415876842117490304219078149027837) (((385 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_9a4fa141b371954b
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-89291766048668338401 : Int) * (33186642916630355535620644406925927469415876842117490304219078149027837 : Int) * (((385 * 2 ^ 304 : Nat) : Int) : Int) = (-2963293955252453982843159018988967826490013617893487360705912006345277282287293480285068637 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((385 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G009082P04AtanDown ^ 2)) * q11EdgeS004G009082P04AtanH2) = N3.frac (-2963293955252453982843159018988967826490013617893487360705912006345277282287293480285068637) (((385 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 304 : Nat) : Int) + (-2963293955252453982843159018988967826490013617893487360705912006345277282287293480285068637 : Int) * 3) * (((1155 * 2 ^ 304 : Nat) : Int) : Int) = (12539251732354676929465095963544802568597575264128486841836507432003952974695292229648872630249 : Int) * 3 * ((385 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G009082P04AtanDown ^ 2)) * q11EdgeS004G009082P04AtanH2)) = N3.frac (12539251732354676929465095963544802568597575264128486841836507432003952974695292229648872630249) (((1155 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (12539251732354676929465095963544802568597575264128486841836507432003952974695292229648872630249 : Int) * ((1155 * 2 ^ 304 : Nat) : Int) = (12539251732354676929465095963544802568597575264128486841836507432003952974695292229648872630249 : Int) * ((1155 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G009082P04AtanDown ^ 2)) * q11EdgeS004G009082P04AtanH2)) = q11EdgeS004G009082P04AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G009082P04AtanDown ^ 2) 1 4 q11EdgeS004G009082P04AtanH2 q11EdgeS004G009082P04AtanH1 q11EdgeS004G009082P04AtanH2_exact hBridge33
private theorem root158SharedFracBridge_692a1bbe0e19143c : q11EdgeS004G009082P04AtanH0 = N3.frac (947737556790038565049465416159271499871483509112379747164186471177716569197282225058484586268448904150805784256460477) (((385 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS004G009082P04AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G009082P04AtanH0_exact : hsum (-q11EdgeS004G009082P04AtanDown ^ 2) 0 6 = q11EdgeS004G009082P04AtanH0 := by
  have hBridge1 : q11EdgeS004G009082P04AtanDown = N3.frac (-9449432049) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-9449432049 : Int) * (-9449432049 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (89291766048668338401 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS004G009082P04AtanDown * q11EdgeS004G009082P04AtanDown) = N3.frac (89291766048668338401) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G009082P04AtanDown ^ 2) = (q11EdgeS004G009082P04AtanDown * q11EdgeS004G009082P04AtanDown) := pow_two q11EdgeS004G009082P04AtanDown
  have hBridge8 : (q11EdgeS004G009082P04AtanDown ^ 2) = N3.frac (89291766048668338401) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G009082P04AtanDown ^ 2)) = N3.frac (-89291766048668338401) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (89291766048668338401) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G009082P04AtanH0 = N3.frac (947737556790038565049465416159271499871483509112379747164186471177716569197282225058484586268448904150805784256460477) (((385 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_692a1bbe0e19143c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G009082P04AtanH1 = N3.frac (12539251732354676929465095963544802568597575264128486841836507432003952974695292229648872630249) (((1155 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_fc12735662c08af9
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-89291766048668338401 : Int) * (12539251732354676929465095963544802568597575264128486841836507432003952974695292229648872630249 : Int) * (((385 * 2 ^ 380 : Nat) : Int) : Int) = (-373217310703590995998986250434207313247717083195063283319338861946110929369405278671195489719378456103701760297283 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((1155 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G009082P04AtanDown ^ 2)) * q11EdgeS004G009082P04AtanH1) = N3.frac (-373217310703590995998986250434207313247717083195063283319338861946110929369405278671195489719378456103701760297283) (((385 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 380 : Nat) : Int) + (-373217310703590995998986250434207313247717083195063283319338861946110929369405278671195489719378456103701760297283 : Int) * 1) * (((385 * 2 ^ 380 : Nat) : Int) : Int) = (947737556790038565049465416159271499871483509112379747164186471177716569197282225058484586268448904150805784256460477 : Int) * 1 * ((385 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G009082P04AtanDown ^ 2)) * q11EdgeS004G009082P04AtanH1)) = N3.frac (947737556790038565049465416159271499871483509112379747164186471177716569197282225058484586268448904150805784256460477) (((385 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (947737556790038565049465416159271499871483509112379747164186471177716569197282225058484586268448904150805784256460477 : Int) * ((385 * 2 ^ 380 : Nat) : Int) = (947737556790038565049465416159271499871483509112379747164186471177716569197282225058484586268448904150805784256460477 : Int) * ((385 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G009082P04AtanDown ^ 2)) * q11EdgeS004G009082P04AtanH1)) = q11EdgeS004G009082P04AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G009082P04AtanDown ^ 2) 0 5 q11EdgeS004G009082P04AtanH1 q11EdgeS004G009082P04AtanH0 q11EdgeS004G009082P04AtanH1_exact hBridge33
theorem q11EdgeS004G009082P04AtanP0_exact : (q11EdgeS004G009082P04AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS004G009082P04AtanP0 := by
  have hBridge1 : q11EdgeS004G009082P04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G009082P04AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_645c1843629e01ef : q11EdgeS004G009082P04AtanP1 = N3.frac (89291766048668338401) (((1 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS004G009082P04AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G009082P04AtanP1_exact : (q11EdgeS004G009082P04AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS004G009082P04AtanP1 := by
  have hBridge1 : q11EdgeS004G009082P04AtanP1 = N3.frac (89291766048668338401) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_645c1843629e01ef
  have hBridge2 : q11EdgeS004G009082P04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G009082P04AtanDown = N3.frac (-9449432049) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-9449432049 : Int) * (-9449432049 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (89291766048668338401 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS004G009082P04AtanDown * q11EdgeS004G009082P04AtanDown) = N3.frac (89291766048668338401) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G009082P04AtanDown ^ 2) = (q11EdgeS004G009082P04AtanDown * q11EdgeS004G009082P04AtanDown) := pow_two q11EdgeS004G009082P04AtanDown
  have hBridge10 : (q11EdgeS004G009082P04AtanDown ^ 2) = N3.frac (89291766048668338401) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (89291766048668338401 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (89291766048668338401 : Int) * 1 * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G009082P04AtanP0 * (q11EdgeS004G009082P04AtanDown ^ 2)) = N3.frac (89291766048668338401) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (89291766048668338401 : Int) * ((1 * 2 ^ 76 : Nat) : Int) = (89291766048668338401 : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G009082P04AtanP0 * (q11EdgeS004G009082P04AtanDown ^ 2)) = q11EdgeS004G009082P04AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G009082P04AtanDown ^ 2) 0 q11EdgeS004G009082P04AtanP0 q11EdgeS004G009082P04AtanP1 q11EdgeS004G009082P04AtanP0_exact hBridge19
private theorem root158SharedFracBridge_8584848764dcb83c : q11EdgeS004G009082P04AtanP2 = N3.frac (7973019484090119770590419494714251236801) (((1 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS004G009082P04AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G009082P04AtanP2_exact : (q11EdgeS004G009082P04AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS004G009082P04AtanP2 := by
  have hBridge1 : q11EdgeS004G009082P04AtanP2 = N3.frac (7973019484090119770590419494714251236801) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_8584848764dcb83c
  have hBridge2 : q11EdgeS004G009082P04AtanP1 = N3.frac (89291766048668338401) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_645c1843629e01ef
  have hBridge3 : q11EdgeS004G009082P04AtanDown = N3.frac (-9449432049) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-9449432049 : Int) * (-9449432049 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (89291766048668338401 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS004G009082P04AtanDown * q11EdgeS004G009082P04AtanDown) = N3.frac (89291766048668338401) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G009082P04AtanDown ^ 2) = (q11EdgeS004G009082P04AtanDown * q11EdgeS004G009082P04AtanDown) := pow_two q11EdgeS004G009082P04AtanDown
  have hBridge10 : (q11EdgeS004G009082P04AtanDown ^ 2) = N3.frac (89291766048668338401) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (89291766048668338401 : Int) * (89291766048668338401 : Int) * (((1 * 2 ^ 152 : Nat) : Int) : Int) = (7973019484090119770590419494714251236801 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G009082P04AtanP1 * (q11EdgeS004G009082P04AtanDown ^ 2)) = N3.frac (7973019484090119770590419494714251236801) (((1 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (7973019484090119770590419494714251236801 : Int) * ((1 * 2 ^ 152 : Nat) : Int) = (7973019484090119770590419494714251236801 : Int) * ((1 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G009082P04AtanP1 * (q11EdgeS004G009082P04AtanDown ^ 2)) = q11EdgeS004G009082P04AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G009082P04AtanDown ^ 2) 1 q11EdgeS004G009082P04AtanP1 q11EdgeS004G009082P04AtanP2 q11EdgeS004G009082P04AtanP1_exact hBridge19
private theorem root158SharedFracBridge_478d6751a52635f7 : q11EdgeS004G009082P04AtanP3 = N3.frac (711924990474849307796997803939578181838946090555963852695201) (((1 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS004G009082P04AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G009082P04AtanP3_exact : (q11EdgeS004G009082P04AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS004G009082P04AtanP3 := by
  have hBridge1 : q11EdgeS004G009082P04AtanP3 = N3.frac (711924990474849307796997803939578181838946090555963852695201) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_478d6751a52635f7
  have hBridge2 : q11EdgeS004G009082P04AtanP2 = N3.frac (7973019484090119770590419494714251236801) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_8584848764dcb83c
  have hBridge3 : q11EdgeS004G009082P04AtanDown = N3.frac (-9449432049) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-9449432049 : Int) * (-9449432049 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (89291766048668338401 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS004G009082P04AtanDown * q11EdgeS004G009082P04AtanDown) = N3.frac (89291766048668338401) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G009082P04AtanDown ^ 2) = (q11EdgeS004G009082P04AtanDown * q11EdgeS004G009082P04AtanDown) := pow_two q11EdgeS004G009082P04AtanDown
  have hBridge10 : (q11EdgeS004G009082P04AtanDown ^ 2) = N3.frac (89291766048668338401) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (7973019484090119770590419494714251236801 : Int) * (89291766048668338401 : Int) * (((1 * 2 ^ 228 : Nat) : Int) : Int) = (711924990474849307796997803939578181838946090555963852695201 : Int) * ((1 * 2 ^ 152 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G009082P04AtanP2 * (q11EdgeS004G009082P04AtanDown ^ 2)) = N3.frac (711924990474849307796997803939578181838946090555963852695201) (((1 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (711924990474849307796997803939578181838946090555963852695201 : Int) * ((1 * 2 ^ 228 : Nat) : Int) = (711924990474849307796997803939578181838946090555963852695201 : Int) * ((1 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G009082P04AtanP2 * (q11EdgeS004G009082P04AtanDown ^ 2)) = q11EdgeS004G009082P04AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G009082P04AtanDown ^ 2) 2 q11EdgeS004G009082P04AtanP2 q11EdgeS004G009082P04AtanP3 q11EdgeS004G009082P04AtanP2_exact hBridge19
private theorem root158SharedFracBridge_51a15fe315493947 : q11EdgeS004G009082P04AtanP4 = N3.frac (63569039693680679629630171203231590085453865915472075055691996026659758176713601) (((1 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS004G009082P04AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G009082P04AtanP4_exact : (q11EdgeS004G009082P04AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS004G009082P04AtanP4 := by
  have hBridge1 : q11EdgeS004G009082P04AtanP4 = N3.frac (63569039693680679629630171203231590085453865915472075055691996026659758176713601) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_51a15fe315493947
  have hBridge2 : q11EdgeS004G009082P04AtanP3 = N3.frac (711924990474849307796997803939578181838946090555963852695201) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_478d6751a52635f7
  have hBridge3 : q11EdgeS004G009082P04AtanDown = N3.frac (-9449432049) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-9449432049 : Int) * (-9449432049 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (89291766048668338401 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS004G009082P04AtanDown * q11EdgeS004G009082P04AtanDown) = N3.frac (89291766048668338401) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G009082P04AtanDown ^ 2) = (q11EdgeS004G009082P04AtanDown * q11EdgeS004G009082P04AtanDown) := pow_two q11EdgeS004G009082P04AtanDown
  have hBridge10 : (q11EdgeS004G009082P04AtanDown ^ 2) = N3.frac (89291766048668338401) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (711924990474849307796997803939578181838946090555963852695201 : Int) * (89291766048668338401 : Int) * (((1 * 2 ^ 304 : Nat) : Int) : Int) = (63569039693680679629630171203231590085453865915472075055691996026659758176713601 : Int) * ((1 * 2 ^ 228 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G009082P04AtanP3 * (q11EdgeS004G009082P04AtanDown ^ 2)) = N3.frac (63569039693680679629630171203231590085453865915472075055691996026659758176713601) (((1 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (63569039693680679629630171203231590085453865915472075055691996026659758176713601 : Int) * ((1 * 2 ^ 304 : Nat) : Int) = (63569039693680679629630171203231590085453865915472075055691996026659758176713601 : Int) * ((1 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G009082P04AtanP3 * (q11EdgeS004G009082P04AtanDown ^ 2)) = q11EdgeS004G009082P04AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G009082P04AtanDown ^ 2) 3 q11EdgeS004G009082P04AtanP3 q11EdgeS004G009082P04AtanP4 q11EdgeS004G009082P04AtanP3_exact hBridge19
private theorem root158SharedFracBridge_d383110e0007baff : q11EdgeS004G009082P04AtanP5 = N3.frac (5676191820266646459848556611069402104316706970171893559455161287761521872584322038142490291527292001) (((1 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS004G009082P04AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G009082P04AtanP5_exact : (q11EdgeS004G009082P04AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS004G009082P04AtanP5 := by
  have hBridge1 : q11EdgeS004G009082P04AtanP5 = N3.frac (5676191820266646459848556611069402104316706970171893559455161287761521872584322038142490291527292001) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_d383110e0007baff
  have hBridge2 : q11EdgeS004G009082P04AtanP4 = N3.frac (63569039693680679629630171203231590085453865915472075055691996026659758176713601) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_51a15fe315493947
  have hBridge3 : q11EdgeS004G009082P04AtanDown = N3.frac (-9449432049) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-9449432049 : Int) * (-9449432049 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (89291766048668338401 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS004G009082P04AtanDown * q11EdgeS004G009082P04AtanDown) = N3.frac (89291766048668338401) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G009082P04AtanDown ^ 2) = (q11EdgeS004G009082P04AtanDown * q11EdgeS004G009082P04AtanDown) := pow_two q11EdgeS004G009082P04AtanDown
  have hBridge10 : (q11EdgeS004G009082P04AtanDown ^ 2) = N3.frac (89291766048668338401) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (63569039693680679629630171203231590085453865915472075055691996026659758176713601 : Int) * (89291766048668338401 : Int) * (((1 * 2 ^ 380 : Nat) : Int) : Int) = (5676191820266646459848556611069402104316706970171893559455161287761521872584322038142490291527292001 : Int) * ((1 * 2 ^ 304 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G009082P04AtanP4 * (q11EdgeS004G009082P04AtanDown ^ 2)) = N3.frac (5676191820266646459848556611069402104316706970171893559455161287761521872584322038142490291527292001) (((1 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (5676191820266646459848556611069402104316706970171893559455161287761521872584322038142490291527292001 : Int) * ((1 * 2 ^ 380 : Nat) : Int) = (5676191820266646459848556611069402104316706970171893559455161287761521872584322038142490291527292001 : Int) * ((1 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G009082P04AtanP4 * (q11EdgeS004G009082P04AtanDown ^ 2)) = q11EdgeS004G009082P04AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G009082P04AtanDown ^ 2) 4 q11EdgeS004G009082P04AtanP4 q11EdgeS004G009082P04AtanP5 q11EdgeS004G009082P04AtanP4_exact hBridge19
private theorem root158SharedFracBridge_faed904e76f57ecc : q11EdgeS004G009082P04AtanP6 = N3.frac (506837192062614277635251032314700274817486392780784697190058478089576677589493784980159307127807486931871156231808430401) (((1 * 2 ^ 456 : Nat) : Int)) := by simp only [q11EdgeS004G009082P04AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G009082P04AtanP6_exact : (q11EdgeS004G009082P04AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS004G009082P04AtanP6 := by
  have hBridge1 : q11EdgeS004G009082P04AtanP6 = N3.frac (506837192062614277635251032314700274817486392780784697190058478089576677589493784980159307127807486931871156231808430401) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_faed904e76f57ecc
  have hBridge2 : q11EdgeS004G009082P04AtanP5 = N3.frac (5676191820266646459848556611069402104316706970171893559455161287761521872584322038142490291527292001) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_d383110e0007baff
  have hBridge3 : q11EdgeS004G009082P04AtanDown = N3.frac (-9449432049) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-9449432049 : Int) * (-9449432049 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (89291766048668338401 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS004G009082P04AtanDown * q11EdgeS004G009082P04AtanDown) = N3.frac (89291766048668338401) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G009082P04AtanDown ^ 2) = (q11EdgeS004G009082P04AtanDown * q11EdgeS004G009082P04AtanDown) := pow_two q11EdgeS004G009082P04AtanDown
  have hBridge10 : (q11EdgeS004G009082P04AtanDown ^ 2) = N3.frac (89291766048668338401) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (5676191820266646459848556611069402104316706970171893559455161287761521872584322038142490291527292001 : Int) * (89291766048668338401 : Int) * (((1 * 2 ^ 456 : Nat) : Int) : Int) = (506837192062614277635251032314700274817486392780784697190058478089576677589493784980159307127807486931871156231808430401 : Int) * ((1 * 2 ^ 380 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G009082P04AtanP5 * (q11EdgeS004G009082P04AtanDown ^ 2)) = N3.frac (506837192062614277635251032314700274817486392780784697190058478089576677589493784980159307127807486931871156231808430401) (((1 * 2 ^ 456 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (506837192062614277635251032314700274817486392780784697190058478089576677589493784980159307127807486931871156231808430401 : Int) * ((1 * 2 ^ 456 : Nat) : Int) = (506837192062614277635251032314700274817486392780784697190058478089576677589493784980159307127807486931871156231808430401 : Int) * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G009082P04AtanP5 * (q11EdgeS004G009082P04AtanDown ^ 2)) = q11EdgeS004G009082P04AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G009082P04AtanDown ^ 2) 5 q11EdgeS004G009082P04AtanP5 q11EdgeS004G009082P04AtanP6 q11EdgeS004G009082P04AtanP5_exact hBridge19
def q11EdgeS004G009082P04AtanSeries : QI := ⟨((-8796640025954902767313274896357940048245160803185876488069219701645966229376793308937698886831796516644996958742439212291685241086235331427406555761329 : Rat) / (5005 * 2 ^ 494)), ((-8796640025722081783459126920324921103347600912317273245782971050492204444047946835345481448487981968422433430279679342661313631879202303129840311481679 : Rat) / (5005 * 2 ^ 494))⟩
def q11EdgeS004G009082P04AtanShifted : QI := ⟨((10480138928243483734206668017144639233286303967400984467659516565452777544108828633233300241501812279671453122934002880917787516200628945913400981292459270820299423263 : Rat) / (477313995361328125 * 2 ^ 494)), ((2096027785653137454698658916060842880275728794204575938679550040388542938182039221250062384452263202528193579830897028766299470335056364066631553862432149261956910381 : Rat) / (95462799072265625 * 2 ^ 494))⟩
def q11EdgeS004G009082P04AtanPositive : QI := ⟨((5573557819299468418638718734102528966443003991289197468027293841308786329407444322188519886123593745200690913810775203123209762324989556215011708304880864921976599251 : Rat) / (95462799072265625 * 2 ^ 494)), ((27867789096519545632602285479721685165292241945498466920251825762596667079854605338513712561008667200603454751882426851308312817336027531647875619530627970942789861857 : Rat) / (477313995361328125 * 2 ^ 494))⟩
def q11EdgeS004G009082P04AtanValue : QI := ⟨((627552869135 : Rat) / 549755813888), ((39222054321 : Rat) / 34359738368)⟩
private theorem root158SharedFracBridge_e7bf0d8a80fb775c : q11EdgeS004G009082P04AtanSeries.lo = N3.frac (-8796640025954902767313274896357940048245160803185876488069219701645966229376793308937698886831796516644996958742439212291685241086235331427406555761329) (((5005 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS004G009082P04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_7b4d2cb51ed58e7b : q11EdgeS004G009082P04AtanSeries.hi = N3.frac (-8796640025722081783459126920324921103347600912317273245782971050492204444047946835345481448487981968422433430279679342661313631879202303129840311481679) (((5005 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS004G009082P04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G009082P04AtanSeries_exact : atser q11EdgeS004G009082P04AtanRatio = q11EdgeS004G009082P04AtanSeries := by
  refine q11Atser082_exact q11EdgeS004G009082P04AtanRatio q11EdgeS004G009082P04AtanDown q11EdgeS004G009082P04AtanUp q11EdgeS004G009082P04AtanH0 q11EdgeS004G009082P04AtanP6 q11EdgeS004G009082P04AtanSeries
    q11EdgeS004G009082P04AtanDown_exact q11EdgeS004G009082P04AtanUp_exact q11EdgeS004G009082P04AtanH0_exact q11EdgeS004G009082P04AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G009082P04AtanDown = N3.frac (-9449432049) (274877906944) := rfl
  have hBridge5 : q11EdgeS004G009082P04AtanUp = N3.frac (-37797728195) (1099511627776) := rfl
  have hBridge6 : q11EdgeS004G009082P04AtanH0 = N3.frac (947737556790038565049465416159271499871483509112379747164186471177716569197282225058484586268448904150805784256460477) (((385 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_692a1bbe0e19143c
  have hBridge7 : q11EdgeS004G009082P04AtanP6 = N3.frac (506837192062614277635251032314700274817486392780784697190058478089576677589493784980159307127807486931871156231808430401) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_faed904e76f57ecc
  have hInt8 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-9449432049 : Int) * 1 < (0 : Int) * 274877906944 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9449432048 rfl
  have hBridge11 : q11EdgeS004G009082P04AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((385 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (-9449432049 : Int) * (947737556790038565049465416159271499871483509112379747164186471177716569197282225058484586268448904150805784256460477 : Int) * (((385 * 2 ^ 418 : Nat) : Int) : Int) = (-8955581643172747980524389773772542599377895652181504725511780505758929723611124861165675148857586392401553306927577266665627373 : Int) * 274877906944 * ((385 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS004G009082P04AtanDown * q11EdgeS004G009082P04AtanH0) = N3.frac (-8955581643172747980524389773772542599377895652181504725511780505758929723611124861165675148857586392401553306927577266665627373) (((385 * 2 ^ 418 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS004G009082P04AtanDown) = N3.frac (9449432049) (274877906944) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-9449432049) (274877906944))
  have hInt18 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (9449432049 : Int) * (506837192062614277635251032314700274817486392780784697190058478089576677589493784980159307127807486931871156231808430401 : Int) * (((1 * 2 ^ 494 : Nat) : Int) : Int) = (4789323606301635769811525036914863430689463545564149148996498827043810150057102637477832185899138206116171983235536655459595321649 : Int) * 274877906944 * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS004G009082P04AtanDown) * q11EdgeS004G009082P04AtanP6) = N3.frac (4789323606301635769811525036914863430689463545564149148996498827043810150057102637477832185899138206116171983235536655459595321649) (((1 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (4789323606301635769811525036914863430689463545564149148996498827043810150057102637477832185899138206116171983235536655459595321649 : Int) * 1 * (((13 * 2 ^ 494 : Nat) : Int) : Int) = (4789323606301635769811525036914863430689463545564149148996498827043810150057102637477832185899138206116171983235536655459595321649 : Int) * ((1 * 2 ^ 494 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS004G009082P04AtanDown) * q11EdgeS004G009082P04AtanP6) / (13 : Rat)) = N3.frac (4789323606301635769811525036914863430689463545564149148996498827043810150057102637477832185899138206116171983235536655459595321649) (((13 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((385 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt33 : ((-8955581643172747980524389773772542599377895652181504725511780505758929723611124861165675148857586392401553306927577266665627373 : Int) * ((13 * 2 ^ 494 : Nat) : Int) - (4789323606301635769811525036914863430689463545564149148996498827043810150057102637477832185899138206116171983235536655459595321649 : Int) * ((385 * 2 ^ 418 : Nat) : Int)) * (((5005 * 2 ^ 494 : Nat) : Int) : Int) = (-8796640025954902767313274896357940048245160803185876488069219701645966229376793308937698886831796516644996958742439212291685241086235331427406555761329 : Int) * ((385 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS004G009082P04AtanDown * q11EdgeS004G009082P04AtanH0) - (((-q11EdgeS004G009082P04AtanDown) * q11EdgeS004G009082P04AtanP6) / (13 : Rat))) = N3.frac (-8796640025954902767313274896357940048245160803185876488069219701645966229376793308937698886831796516644996958742439212291685241086235331427406555761329) (((5005 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((385 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt36 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt38 : ((-8955581643172747980524389773772542599377895652181504725511780505758929723611124861165675148857586392401553306927577266665627373 : Int) * ((13 * 2 ^ 494 : Nat) : Int) + (4789323606301635769811525036914863430689463545564149148996498827043810150057102637477832185899138206116171983235536655459595321649 : Int) * ((385 * 2 ^ 418 : Nat) : Int)) * (((5005 * 2 ^ 494 : Nat) : Int) : Int) = (-8796640025954902763625495719505680505490286524761431646438332771561571384649489212113965071287827485787066175600102793582232813994872106723518158091599 : Int) * ((385 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS004G009082P04AtanDown * q11EdgeS004G009082P04AtanH0) + (((-q11EdgeS004G009082P04AtanDown) * q11EdgeS004G009082P04AtanP6) / (13 : Rat))) = N3.frac (-8796640025954902763625495719505680505490286524761431646438332771561571384649489212113965071287827485787066175600102793582232813994872106723518158091599) (((5005 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-37797728195 : Int) * 274877906944 - (-9449432049 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge44 : (q11EdgeS004G009082P04AtanUp - q11EdgeS004G009082P04AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt48 : ((-8796640025954902763625495719505680505490286524761431646438332771561571384649489212113965071287827485787066175600102793582232813994872106723518158091599 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 494 : Nat) : Int)) * (((5005 * 2 ^ 494 : Nat) : Int) : Int) = (-8796640025722081783459126920324921103347600912317273245782971050492204444047946835345481448487981968422433430279679342661313631879202303129840311481679 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS004G009082P04AtanDown * q11EdgeS004G009082P04AtanH0) + (((-q11EdgeS004G009082P04AtanDown) * q11EdgeS004G009082P04AtanP6) / (13 : Rat))) + (q11EdgeS004G009082P04AtanUp - q11EdgeS004G009082P04AtanDown)) = N3.frac (-8796640025722081783459126920324921103347600912317273245782971050492204444047946835345481448487981968422433430279679342661313631879202303129840311481679) (((5005 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS004G009082P04AtanSeries.lo = N3.frac (-8796640025954902767313274896357940048245160803185876488069219701645966229376793308937698886831796516644996958742439212291685241086235331427406555761329) (((5005 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_e7bf0d8a80fb775c
  have hBridge53 : q11EdgeS004G009082P04AtanSeries.hi = N3.frac (-8796640025722081783459126920324921103347600912317273245782971050492204444047946835345481448487981968422433430279679342661313631879202303129840311481679) (((5005 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_7b4d2cb51ed58e7b
  have hInt54 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt56 : (-8796640025954902767313274896357940048245160803185876488069219701645966229376793308937698886831796516644996958742439212291685241086235331427406555761329 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) = (-8796640025954902767313274896357940048245160803185876488069219701645966229376793308937698886831796516644996958742439212291685241086235331427406555761329 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS004G009082P04AtanDown * q11EdgeS004G009082P04AtanH0) - (((-q11EdgeS004G009082P04AtanDown) * q11EdgeS004G009082P04AtanP6) / (13 : Rat))) = q11EdgeS004G009082P04AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt60 : (-8796640025722081783459126920324921103347600912317273245782971050492204444047946835345481448487981968422433430279679342661313631879202303129840311481679 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) = (-8796640025722081783459126920324921103347600912317273245782971050492204444047946835345481448487981968422433430279679342661313631879202303129840311481679 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS004G009082P04AtanDown * q11EdgeS004G009082P04AtanH0) + (((-q11EdgeS004G009082P04AtanDown) * q11EdgeS004G009082P04AtanP6) / (13 : Rat))) + (q11EdgeS004G009082P04AtanUp - q11EdgeS004G009082P04AtanDown)) = q11EdgeS004G009082P04AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_07586a270ae38cae : q11EdgeS004G009082P04AtanShifted.lo = N3.frac (10480138928243483734206668017144639233286303967400984467659516565452777544108828633233300241501812279671453122934002880917787516200628945913400981292459270820299423263) (((477313995361328125 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS004G009082P04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_a3b13acbe90418c4 : q11EdgeS004G009082P04AtanShifted.hi = N3.frac (2096027785653137454698658916060842880275728794204575938679550040388542938182039221250062384452263202528193579830897028766299470335056364066631553862432149261956910381) (((95462799072265625 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS004G009082P04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G009082P04AtanShifted_exact : atanS q11EdgeS004G009082P04AtanReduced = q11EdgeS004G009082P04AtanShifted := by
  refine q11AtanS082_exact q11EdgeS004G009082P04AtanReduced q11EdgeS004G009082P04AtanRatio q11EdgeS004G009082P04AtanIndex q11EdgeS004G009082P04AtanSeries q11EdgeS004G009082P04AtanShifted
    q11EdgeS004G009082P04AtanIndex_exact q11EdgeS004G009082P04AtanRatio_exact q11EdgeS004G009082P04AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 2).lo = N3.frac (463647609000806116214) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 2).hi = N3.frac (463647609000806116215) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS004G009082P04AtanSeries.lo = N3.frac (-8796640025954902767313274896357940048245160803185876488069219701645966229376793308937698886831796516644996958742439212291685241086235331427406555761329) (((5005 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_e7bf0d8a80fb775c
  have hBridge9 : q11EdgeS004G009082P04AtanSeries.hi = N3.frac (-8796640025722081783459126920324921103347600912317273245782971050492204444047946835345481448487981968422433430279679342661313631879202303129840311481679) (((5005 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_7b4d2cb51ed58e7b
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt12 : (((477313995361328125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt13 : ((463647609000806116214 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) + (-8796640025954902767313274896357940048245160803185876488069219701645966229376793308937698886831796516644996958742439212291685241086235331427406555761329 : Int) * 1000000000000000000000) * (((477313995361328125 * 2 ^ 494 : Nat) : Int) : Int) = (10480138928243483734206668017144639233286303967400984467659516565452777544108828633233300241501812279671453122934002880917787516200628945913400981292459270820299423263 : Int) * 1000000000000000000000 * ((5005 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 2).lo + q11EdgeS004G009082P04AtanSeries.lo) = N3.frac (10480138928243483734206668017144639233286303967400984467659516565452777544108828633233300241501812279671453122934002880917787516200628945913400981292459270820299423263) (((477313995361328125 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt17 : (((95462799072265625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt18 : ((463647609000806116215 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) + (-8796640025722081783459126920324921103347600912317273245782971050492204444047946835345481448487981968422433430279679342661313631879202303129840311481679 : Int) * 1000000000000000000000) * (((95462799072265625 * 2 ^ 494 : Nat) : Int) : Int) = (2096027785653137454698658916060842880275728794204575938679550040388542938182039221250062384452263202528193579830897028766299470335056364066631553862432149261956910381 : Int) * 1000000000000000000000 * ((5005 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 2).hi + q11EdgeS004G009082P04AtanSeries.hi) = N3.frac (2096027785653137454698658916060842880275728794204575938679550040388542938182039221250062384452263202528193579830897028766299470335056364066631553862432149261956910381) (((95462799072265625 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS004G009082P04AtanShifted.lo = N3.frac (10480138928243483734206668017144639233286303967400984467659516565452777544108828633233300241501812279671453122934002880917787516200628945913400981292459270820299423263) (((477313995361328125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_07586a270ae38cae
  have hBridge21 : q11EdgeS004G009082P04AtanShifted.hi = N3.frac (2096027785653137454698658916060842880275728794204575938679550040388542938182039221250062384452263202528193579830897028766299470335056364066631553862432149261956910381) (((95462799072265625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_a3b13acbe90418c4
  have hInt22 : (((477313995361328125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt23 : (((477313995361328125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt24 : (10480138928243483734206668017144639233286303967400984467659516565452777544108828633233300241501812279671453122934002880917787516200628945913400981292459270820299423263 : Int) * ((477313995361328125 * 2 ^ 494 : Nat) : Int) = (10480138928243483734206668017144639233286303967400984467659516565452777544108828633233300241501812279671453122934002880917787516200628945913400981292459270820299423263 : Int) * ((477313995361328125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 2).lo + q11EdgeS004G009082P04AtanSeries.lo) = q11EdgeS004G009082P04AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((95462799072265625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt27 : (((95462799072265625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt28 : (2096027785653137454698658916060842880275728794204575938679550040388542938182039221250062384452263202528193579830897028766299470335056364066631553862432149261956910381 : Int) * ((95462799072265625 * 2 ^ 494 : Nat) : Int) = (2096027785653137454698658916060842880275728794204575938679550040388542938182039221250062384452263202528193579830897028766299470335056364066631553862432149261956910381 : Int) * ((95462799072265625 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 2).hi + q11EdgeS004G009082P04AtanSeries.hi) = q11EdgeS004G009082P04AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS004G009082P04AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_866a7933da44ac94 : q11EdgeS004G009082P04AtanPositive.lo = N3.frac (5573557819299468418638718734102528966443003991289197468027293841308786329407444322188519886123593745200690913810775203123209762324989556215011708304880864921976599251) (((95462799072265625 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS004G009082P04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_c605ca6db00cb12c : q11EdgeS004G009082P04AtanPositive.hi = N3.frac (27867789096519545632602285479721685165292241945498466920251825762596667079854605338513712561008667200603454751882426851308312817336027531647875619530627970942789861857) (((477313995361328125 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS004G009082P04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G009082P04AtanPositive_exact : atanP q11EdgeS004G009082P04AtanMagnitude = q11EdgeS004G009082P04AtanPositive := by
  refine q11AtanP082_exact q11EdgeS004G009082P04AtanMagnitude q11EdgeS004G009082P04AtanReduced q11EdgeS004G009082P04AtanShifted q11EdgeS004G009082P04AtanPositive
    q11EdgeS004G009082P04AtanReduced_exact q11EdgeS004G009082P04AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G009082P04AtanMagnitude = N3.frac (122497509510088781419) (56073857431250000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (56073857431250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 56073857431249999999 rfl
  have hInt7 : (1 : Int) * 56073857431250000000 < (122497509510088781419 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 66423652078838781418 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS004G009082P04AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS004G009082P04AtanShifted.lo = N3.frac (10480138928243483734206668017144639233286303967400984467659516565452777544108828633233300241501812279671453122934002880917787516200628945913400981292459270820299423263) (((477313995361328125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_07586a270ae38cae
  have hBridge24 : q11EdgeS004G009082P04AtanShifted.hi = N3.frac (2096027785653137454698658916060842880275728794204575938679550040388542938182039221250062384452263202528193579830897028766299470335056364066631553862432149261956910381) (((95462799072265625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_a3b13acbe90418c4
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((95462799072265625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt32 : (((95462799072265625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt33 : ((157079632679489661923 : Int) * ((95462799072265625 * 2 ^ 494 : Nat) : Int) - (2096027785653137454698658916060842880275728794204575938679550040388542938182039221250062384452263202528193579830897028766299470335056364066631553862432149261956910381 : Int) * 100000000000000000000) * (((95462799072265625 * 2 ^ 494 : Nat) : Int) : Int) = (5573557819299468418638718734102528966443003991289197468027293841308786329407444322188519886123593745200690913810775203123209762324989556215011708304880864921976599251 : Int) * 100000000000000000000 * ((95462799072265625 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G009082P04AtanShifted.hi) = N3.frac (5573557819299468418638718734102528966443003991289197468027293841308786329407444322188519886123593745200690913810775203123209762324989556215011708304880864921976599251) (((95462799072265625 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((477313995361328125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt42 : (((477313995361328125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt43 : ((314159265358979323847 : Int) * ((477313995361328125 * 2 ^ 494 : Nat) : Int) - (10480138928243483734206668017144639233286303967400984467659516565452777544108828633233300241501812279671453122934002880917787516200628945913400981292459270820299423263 : Int) * 200000000000000000000) * (((477313995361328125 * 2 ^ 494 : Nat) : Int) : Int) = (27867789096519545632602285479721685165292241945498466920251825762596667079854605338513712561008667200603454751882426851308312817336027531647875619530627970942789861857 : Int) * 200000000000000000000 * ((477313995361328125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G009082P04AtanShifted.lo) = N3.frac (27867789096519545632602285479721685165292241945498466920251825762596667079854605338513712561008667200603454751882426851308312817336027531647875619530627970942789861857) (((477313995361328125 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS004G009082P04AtanPositive.lo = N3.frac (5573557819299468418638718734102528966443003991289197468027293841308786329407444322188519886123593745200690913810775203123209762324989556215011708304880864921976599251) (((95462799072265625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_866a7933da44ac94
  have hBridge46 : q11EdgeS004G009082P04AtanPositive.hi = N3.frac (27867789096519545632602285479721685165292241945498466920251825762596667079854605338513712561008667200603454751882426851308312817336027531647875619530627970942789861857) (((477313995361328125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_c605ca6db00cb12c
  have hInt47 : (((95462799072265625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt48 : (((95462799072265625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt49 : (5573557819299468418638718734102528966443003991289197468027293841308786329407444322188519886123593745200690913810775203123209762324989556215011708304880864921976599251 : Int) * ((95462799072265625 * 2 ^ 494 : Nat) : Int) = (5573557819299468418638718734102528966443003991289197468027293841308786329407444322188519886123593745200690913810775203123209762324989556215011708304880864921976599251 : Int) * ((95462799072265625 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G009082P04AtanShifted.hi) = q11EdgeS004G009082P04AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((477313995361328125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt52 : (((477313995361328125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt53 : (27867789096519545632602285479721685165292241945498466920251825762596667079854605338513712561008667200603454751882426851308312817336027531647875619530627970942789861857 : Int) * ((477313995361328125 * 2 ^ 494 : Nat) : Int) = (27867789096519545632602285479721685165292241945498466920251825762596667079854605338513712561008667200603454751882426851308312817336027531647875619530627970942789861857 : Int) * ((477313995361328125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G009082P04AtanShifted.lo) = q11EdgeS004G009082P04AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS004G009082P04AtanValue_exact : atanI q11EdgeS004G009082P04AtanArgument = q11EdgeS004G009082P04AtanValue := by
  refine q11AtanI082_exact q11EdgeS004G009082P04AtanArgument q11EdgeS004G009082P04AtanMagnitude q11EdgeS004G009082P04AtanPositive q11EdgeS004G009082P04AtanValue
    q11EdgeS004G009082P04AtanMagnitude_exact q11EdgeS004G009082P04AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G009082P04AtanArgument = N3.frac (122497509510088781419) (56073857431250000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (56073857431250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 56073857431249999999 rfl
  have hInt7 : (0 : Int) * 56073857431250000000 ≤ (122497509510088781419 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 122497509510088781419 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS004G009082P04AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G009082P04AtanPositive.lo = N3.frac (5573557819299468418638718734102528966443003991289197468027293841308786329407444322188519886123593745200690913810775203123209762324989556215011708304880864921976599251) (((95462799072265625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_866a7933da44ac94
  have hBridge10 : q11EdgeS004G009082P04AtanPositive.hi = N3.frac (27867789096519545632602285479721685165292241945498466920251825762596667079854605338513712561008667200603454751882426851308312817336027531647875619530627970942789861857) (((477313995361328125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_c605ca6db00cb12c
  have hInt11 : 0 < ((95462799072265625 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt12 : (1255105738270 : Int) * ((95462799072265625 * 2 ^ 494 : Nat) : Int) ≤ (5573557819299468418638718734102528966443003991289197468027293841308786329407444322188519886123593745200690913810775203123209762324989556215011708304880864921976599251 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 684315509055944885019348851531480933499696946479638395853503464239427570696902760657010464045572132825769196153693525675441829931071239336239108117269877847832395776 rfl
  have hInt13 : (5573557819299468418638718734102528966443003991289197468027293841308786329407444322188519886123593745200690913810775203123209762324989556215011708304880864921976599251 : Int) * 1099511627776 < ((1255105738270 : Int)+1) * ((95462799072265625 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 4198294332922661714375930565691893241585219836032293044787146717924630414550886904562405800277170778316397613303381520446969769529815594400630370282730122152167604223 rfl
  have hBridge14 : (rdn q11EdgeS004G009082P04AtanPositive.lo) = N3.frac (1255105738270) 1099511627776 := root129_rdn_cert (1255105738270 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((477313995361328125 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt16 : ((1255105738272 : Int)-1) * ((477313995361328125 * 2 ^ 494 : Nat) : Int) < (27867789096519545632602285479721685165292241945498466920251825762596667079854605338513712561008667200603454751882426851308312817336027531647875619530627970942789861857 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 3421578093025987094270710848114098083266175841475223576240787444890319978574694269311785655660537620135545212649409127888608063221095884511778186782910381100244140031 rfl
  have hInt17 : (27867789096519545632602285479721685165292241945498466920251825762596667079854605338513712561008667200603454751882426851308312817336027531647875619530627970942789861857 : Int) * 1099511627776 ≤ (1255105738272 : Int) * ((477313995361328125 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 20991471116867045902705686238002772792158408071084433626962463465929969947664254056785295665953176935575288834635966102723449934083338284172569205217089618899755859968 rfl
  have hBridge18 : (rup q11EdgeS004G009082P04AtanPositive.hi) = N3.frac (1255105738272) 1099511627776 := root129_rup_cert (1255105738272 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS004G009082P04AtanValue.lo = N3.frac (627552869135) (549755813888) := rfl
  have hBridge20 : q11EdgeS004G009082P04AtanValue.hi = N3.frac (39222054321) (34359738368) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1255105738270 : Int) * 549755813888 = (627552869135 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS004G009082P04AtanPositive.lo) = q11EdgeS004G009082P04AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1255105738272 : Int) * 34359738368 = (39222054321 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS004G009082P04AtanPositive.hi) = q11EdgeS004G009082P04AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS004G009082P04 : EV := ⟨⟨((-41240922733 : Rat) / 1099511627776), ((-41240922729 : Rat) / 1099511627776)⟩, ⟨((496094642381 : Rat) / 1099511627776), ((992189284765 : Rat) / 2199023255552)⟩, ⟨((627552869135 : Rat) / 549755813888), ((39222054321 : Rat) / 34359738368)⟩⟩
theorem q11EdgeS004G009082P04AtU_exact : edge q11EdgeS004G009082P04U q11EdgeS004G009082Y = q11EdgeS004G009082P04 := by
  refine q11Edge082_exact q11EdgeS004G009082P04U q11EdgeS004G009082Y q11EdgeS004G009082P04LogArgument q11EdgeS004G009082P04AtanArgument q11EdgeS004G009082P04LogValue q11EdgeS004G009082P04AtanValue q11EdgeS004G009082P04
    q11EdgeS004G009082P04LogArgument_exact q11EdgeS004G009082P04AtanArgument_exact q11EdgeS004G009082P04LogValue_exact q11EdgeS004G009082P04AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G009082P04U = N3.frac (122497509510088781419) (85799672839270405000) := rfl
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
  have hInt17 : 0 < (85799672839270405000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 85799672839270404999 rfl
  have hInt18 : (0 : Int) * 85799672839270405000 ≤ (122497509510088781419 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 122497509510088781419 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS004G009082P04U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (17159934567854081 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 17159934567854080 rfl
  have hInt22 : (0 : Int) * 17159934567854081 ≤ (11214771486250000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 11214771486250000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS004G009082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS004G009082P04LogValue.lo = N3.frac (496094642381) (549755813888) := rfl
  have hBridge25 : q11EdgeS004G009082P04LogValue.hi = N3.frac (992189284765) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (496094642381 : Int) * (1099511627776 : Int) = (496094642381 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G009082P04LogValue.lo) = N3.frac (496094642381) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (992189284765 : Int) * (2199023255552 : Int) = (992189284765 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G009082P04LogValue.hi) = N3.frac (992189284765) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS004G009082P04AtanValue.lo = N3.frac (627552869135) (549755813888) := rfl
  have hBridge37 : q11EdgeS004G009082P04AtanValue.hi = N3.frac (39222054321) (34359738368) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((496094642381 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-603416985395 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G009082P04LogValue.lo) - (1 : Rat)) = N3.frac (-603416985395) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (85799672839270405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (18867547589230891723554553856000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (122497509510088781419 : Int) * (-603416985395 : Int) * (18867547589230891723554553856000 : Int) = (-14783415581394623164532414075101 : Int) * 85799672839270405000 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS004G009082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G009082P04LogValue.lo) - (1 : Rat))) = N3.frac (-14783415581394623164532414075101) (18867547589230891723554553856000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (17159934567854081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (589610862163465366361079808 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (11214771486250000 : Int) * (627552869135 : Int) * (589610862163465366361079808 : Int) = (439866376430598481368359375 : Int) * 17159934567854081 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS004G009082Y * q11EdgeS004G009082P04AtanValue.lo) = N3.frac (439866376430598481368359375) (589610862163465366361079808) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (18867547589230891723554553856000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (589610862163465366361079808 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (18867547589230891723554553856000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-14783415581394623164532414075101 : Int) * 589610862163465366361079808 + (439866376430598481368359375 : Int) * 18867547589230891723554553856000) * (18867547589230891723554553856000 : Int) = (-707691535615471760744914075101 : Int) * 18867547589230891723554553856000 * 589610862163465366361079808 := rfl
  have hBridge57 : ((q11EdgeS004G009082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G009082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS004G009082Y * q11EdgeS004G009082P04AtanValue.lo)) = N3.frac (-707691535615471760744914075101) (18867547589230891723554553856000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((992189284765 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1206833970787 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G009082P04LogValue.hi) - (1 : Rat)) = N3.frac (-1206833970787) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (85799672839270405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (188675475892308917235545538560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (122497509510088781419 : Int) * (-1206833970787 : Int) * (188675475892308917235545538560000 : Int) = (-147834155813578739116793874406753 : Int) * 85799672839270405000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS004G009082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G009082P04LogValue.hi) - (1 : Rat))) = N3.frac (-147834155813578739116793874406753) (188675475892308917235545538560000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (17159934567854081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (36850678885216585397567488 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (11214771486250000 : Int) * (39222054321 : Int) * (36850678885216585397567488 : Int) = (27491648526956212786640625 : Int) * 17159934567854081 * 34359738368 := rfl
  have hBridge72 : (q11EdgeS004G009082Y * q11EdgeS004G009082P04AtanValue.hi) = N3.frac (27491648526956212786640625) (36850678885216585397567488) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (188675475892308917235545538560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (36850678885216585397567488 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (188675475892308917235545538560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-147834155813578739116793874406753 : Int) * 36850678885216585397567488 + (27491648526956212786640625 : Int) * 188675475892308917235545538560000) * (188675475892308917235545538560000 : Int) = (-7076915355562929649193874406753 : Int) * 188675475892308917235545538560000 * 36850678885216585397567488 := rfl
  have hBridge77 : ((q11EdgeS004G009082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G009082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS004G009082Y * q11EdgeS004G009082P04AtanValue.hi)) = N3.frac (-7076915355562929649193874406753) (188675475892308917235545538560000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (18867547589230891723554553856000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-41240922733 : Int) * 18867547589230891723554553856000 ≤ (-707691535615471760744914075101 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 807194801001258658029186842624 rfl
  have hInt80 : (-707691535615471760744914075101 : Int) * 1099511627776 < ((-41240922733 : Int)+1) * 18867547589230891723554553856000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 18060352788229633065525367013375 rfl
  have hBridge81 : (rdn ((q11EdgeS004G009082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G009082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS004G009082Y * q11EdgeS004G009082P04AtanValue.lo))) = N3.frac (-41240922733) 1099511627776 := root129_rdn_cert (-41240922733 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (188675475892308917235545538560000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-41240922729 : Int)-1) * 188675475892308917235545538560000 < (-7076915355562929649193874406753 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 92723261612569269972098112028671 rfl
  have hInt84 : (-7076915355562929649193874406753 : Int) * 1099511627776 ≤ (-41240922729 : Int) * 188675475892308917235545538560000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 95952214279739647263447426531328 rfl
  have hBridge85 : (rup ((q11EdgeS004G009082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G009082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS004G009082Y * q11EdgeS004G009082P04AtanValue.hi))) = N3.frac (-41240922729) 1099511627776 := root129_rup_cert (-41240922729 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS004G009082P04.g.lo = N3.frac (-41240922733) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-41240922733 : Int) * 1099511627776 = (-41240922733 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS004G009082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G009082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS004G009082Y * q11EdgeS004G009082P04AtanValue.lo))) = q11EdgeS004G009082P04.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS004G009082P04.g.hi = N3.frac (-41240922729) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-41240922729 : Int) * 1099511627776 = (-41240922729 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS004G009082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G009082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS004G009082Y * q11EdgeS004G009082P04AtanValue.hi))) = q11EdgeS004G009082P04.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS004G009082P04.l.lo = N3.frac (496094642381) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (496094642381 : Int) * 1099511627776 = (496094642381 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G009082P04LogValue.lo) = q11EdgeS004G009082P04.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS004G009082P04.l.hi = N3.frac (992189284765) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (992189284765 : Int) * 2199023255552 = (992189284765 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G009082P04LogValue.hi) = q11EdgeS004G009082P04.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS004G009082P04.a.lo = N3.frac (627552869135) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (627552869135 : Int) * 549755813888 = (627552869135 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS004G009082P04AtanValue.lo = q11EdgeS004G009082P04.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS004G009082P04.a.hi = N3.frac (39222054321) (34359738368) := rfl
  have hInt112 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (39222054321 : Int) * 34359738368 = (39222054321 : Int) * 34359738368 := rfl
  have hBridge115 : q11EdgeS004G009082P04AtanValue.hi = q11EdgeS004G009082P04.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS004G009082P04_exact : edge (q11EdgeS004G009082X - pinnedEdge 4) q11EdgeS004G009082Y = q11EdgeS004G009082P04 := by
  rw [q11EdgeS004G009082P04U_exact]
  exact q11EdgeS004G009082P04AtU_exact

end Li2Lean.P0.Q11Data
end
