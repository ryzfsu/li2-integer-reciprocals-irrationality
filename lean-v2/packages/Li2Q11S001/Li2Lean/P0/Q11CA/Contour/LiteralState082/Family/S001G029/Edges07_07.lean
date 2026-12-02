/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S001G029.Coordinates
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
def q11EdgeS001G029082P07U : Rat := ((1996515045201241483 : Rat) / 1566948286385475625)
def q11EdgeS001G029082P07LogArgument : Rat := ((4022521167330653954925877854480039289 : Rat) / 2455326932206378535925648957469140625)
def q11EdgeS001G029082P07AtanArgument : Rat := ((1996515045201241483 : Rat) / 190915797187500000)
theorem q11EdgeS001G029082P07U_exact : q11EdgeS001G029082X - pinnedEdge 7 = q11EdgeS001G029082P07U := by
  have hBridge1 : q11EdgeS001G029082X = N3.frac (30074654939079212489) (12535586291083805000) := rfl
  have hBridge2 : pinnedEdge 7 = N3.frac (36) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (12535586291083805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1566948286385475625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((30074654939079212489 : Int) * 32 - (36 : Int) * 12535586291083805000) * (1566948286385475625 : Int) = (1996515045201241483 : Int) * 12535586291083805000 * 32 := rfl
  have hBridge7 : (q11EdgeS001G029082X - pinnedEdge 7) = N3.frac (1996515045201241483) (1566948286385475625) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS001G029082P07U = N3.frac (1996515045201241483) (1566948286385475625) := rfl
  have hInt9 : (1566948286385475625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1566948286385475625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1996515045201241483 : Int) * 1566948286385475625 = (1996515045201241483 : Int) * 1566948286385475625 := rfl
  have hBridge12 : (q11EdgeS001G029082X - pinnedEdge 7) = q11EdgeS001G029082P07U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS001G029082P07LogArgument_exact : q11EdgeS001G029082P07U ^ 2 + q11EdgeS001G029082Y ^ 2 = q11EdgeS001G029082P07LogArgument := by
  have hBridge1 : q11EdgeS001G029082P07U = N3.frac (1996515045201241483) (1566948286385475625) := rfl
  have hInt2 : (1566948286385475625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1566948286385475625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2455326932206378535925648957469140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1996515045201241483 : Int) * (1996515045201241483 : Int) * (2455326932206378535925648957469140625 : Int) = (3986072325714915322015721604480039289 : Int) * 1566948286385475625 * 1566948286385475625 := rfl
  have hBridge6 : (q11EdgeS001G029082P07U * q11EdgeS001G029082P07U) = N3.frac (3986072325714915322015721604480039289) (2455326932206378535925648957469140625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G029082P07U ^ 2) = (q11EdgeS001G029082P07U * q11EdgeS001G029082P07U) := pow_two q11EdgeS001G029082P07U
  have hBridge8 : (q11EdgeS001G029082P07U ^ 2) = N3.frac (3986072325714915322015721604480039289) (2455326932206378535925648957469140625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G029082Y = N3.frac (305465275500000) (2507117258216761) := rfl
  have hInt10 : (2507117258216761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (2507117258216761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6285636946448329051969661331121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (305465275500000 : Int) * (305465275500000 : Int) * (6285636946448329051969661331121 : Int) = (93309034536290900250000000000 : Int) * 2507117258216761 * 2507117258216761 := rfl
  have hBridge14 : (q11EdgeS001G029082Y * q11EdgeS001G029082Y) = N3.frac (93309034536290900250000000000) (6285636946448329051969661331121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS001G029082Y ^ 2) = (q11EdgeS001G029082Y * q11EdgeS001G029082Y) := pow_two q11EdgeS001G029082Y
  have hBridge16 : (q11EdgeS001G029082Y ^ 2) = N3.frac (93309034536290900250000000000) (6285636946448329051969661331121) := hBridge15.trans hBridge14
  have hInt17 : (2455326932206378535925648957469140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (6285636946448329051969661331121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2455326932206378535925648957469140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((3986072325714915322015721604480039289 : Int) * 6285636946448329051969661331121 + (93309034536290900250000000000 : Int) * 2455326932206378535925648957469140625) * (2455326932206378535925648957469140625 : Int) = (4022521167330653954925877854480039289 : Int) * 2455326932206378535925648957469140625 * 6285636946448329051969661331121 := rfl
  have hBridge21 : ((q11EdgeS001G029082P07U ^ 2) + (q11EdgeS001G029082Y ^ 2)) = N3.frac (4022521167330653954925877854480039289) (2455326932206378535925648957469140625) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS001G029082P07LogArgument = N3.frac (4022521167330653954925877854480039289) (2455326932206378535925648957469140625) := rfl
  have hInt23 : (2455326932206378535925648957469140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2455326932206378535925648957469140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4022521167330653954925877854480039289 : Int) * 2455326932206378535925648957469140625 = (4022521167330653954925877854480039289 : Int) * 2455326932206378535925648957469140625 := rfl
  have hBridge26 : ((q11EdgeS001G029082P07U ^ 2) + (q11EdgeS001G029082Y ^ 2)) = q11EdgeS001G029082P07LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS001G029082P07AtanArgument_exact : q11EdgeS001G029082P07U / q11EdgeS001G029082Y = q11EdgeS001G029082P07AtanArgument := by
  have hBridge1 : q11EdgeS001G029082P07U = N3.frac (1996515045201241483) (1566948286385475625) := rfl
  have hBridge2 : q11EdgeS001G029082Y = N3.frac (305465275500000) (2507117258216761) := rfl
  have hInt3 : (1566948286385475625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2507117258216761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (190915797187500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (305465275500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1996515045201241483 : Int) * 2507117258216761 * (190915797187500000 : Int) = (1996515045201241483 : Int) * 1566948286385475625 * (305465275500000 : Int) := rfl
  have hBridge8 : (q11EdgeS001G029082P07U / q11EdgeS001G029082Y) = N3.frac (1996515045201241483) (190915797187500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS001G029082P07AtanArgument = N3.frac (1996515045201241483) (190915797187500000) := rfl
  have hInt10 : (190915797187500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (190915797187500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1996515045201241483 : Int) * 190915797187500000 = (1996515045201241483 : Int) * 190915797187500000 := rfl
  have hBridge13 : (q11EdgeS001G029082P07U / q11EdgeS001G029082Y) = q11EdgeS001G029082P07AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS001G029082P07LogK : Int := 1
def q11EdgeS001G029082P07LogDown : Rat := ((450327891007 : Rat) / 549755813888)
def q11EdgeS001G029082P07LogUp : Rat := ((900655782015 : Rat) / 1099511627776)
def q11EdgeS001G029082P07LogY : Rat := ((-99427922881 : Rat) / 1000083704895)
theorem q11EdgeS001G029082P07LogK_exact : logRed q11EdgeS001G029082P07LogArgument = q11EdgeS001G029082P07LogK := by
  have hBridge1 : q11EdgeS001G029082P07LogArgument = N3.frac (4022521167330653954925877854480039289) (2455326932206378535925648957469140625) := rfl
  have hInt2 : (2455326932206378535925648957469140625 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-132534265268319277623071319397964266 : Int) * 4022521167330653954925877854480039289 + (217128676611453186854292854315103083 : Int) * 2455326932206378535925648957469140625 = 1 := rfl
  have hBridge4 : q11EdgeS001G029082P07LogArgument.num = (4022521167330653954925877854480039289 : Int) ∧ q11EdgeS001G029082P07LogArgument.den = (2455326932206378535925648957469140625 : Nat) := N3.canonical hInt2 (-132534265268319277623071319397964266) (217128676611453186854292854315103083) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 121 ≤ 4022521167330653954925877854480039289 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (4022521167330653954925877854480039289 : Nat) < 2 ^ (121 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 4022521167330653954925877854480039289 = 121 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 120 ≤ 2455326932206378535925648957469140625 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (2455326932206378535925648957469140625 : Nat) < 2 ^ (120 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 2455326932206378535925648957469140625 = 120 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (2455326932206378535925648957469140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4910653864412757071851297914938281250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (4022521167330653954925877854480039289 : Int) * 1 * (4910653864412757071851297914938281250 : Int) = (4022521167330653954925877854480039289 : Int) * 2455326932206378535925648957469140625 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS001G029082P07LogArgument / pow2z (1 : Int)) = N3.frac (4022521167330653954925877854480039289) (4910653864412757071851297914938281250) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (4910653864412757071851297914938281250 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4910653864412757071851297914938281249 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (4022521167330653954925877854480039289 : Int) * 3 ≤ (4 : Int) * 4910653864412757071851297914938281250 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7575051955659066422627558096313007133 rfl
  have hBridge42 : (q11EdgeS001G029082P07LogArgument / pow2z (1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (4910653864412757071851297914938281250 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4910653864412757071851297914938281249 rfl
  have hInt45 : (2 : Int) * 4910653864412757071851297914938281250 ≤ (4022521167330653954925877854480039289 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2246255773166447721075037733563555367 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS001G029082P07LogArgument / pow2z (1 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (121 : Int) - 120 = 1 := rfl
  have he : (Nat.log2 q11EdgeS001G029082P07LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS001G029082P07LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 4022521167330653954925877854480039289 : Int) - (Nat.log2 2455326932206378535925648957469140625 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS001G029082P07LogArgument (1) he hBridge42 hBridge46
theorem q11EdgeS001G029082P07LogDown_exact : rdn (q11EdgeS001G029082P07LogArgument / pow2z q11EdgeS001G029082P07LogK) = q11EdgeS001G029082P07LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G029082P07LogK = pow2z (1 : Int) := by simp only [q11EdgeS001G029082P07LogK]
  have hBridge8 : pow2z q11EdgeS001G029082P07LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G029082P07LogArgument = N3.frac (4022521167330653954925877854480039289) (2455326932206378535925648957469140625) := rfl
  have hInt10 : (2455326932206378535925648957469140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4910653864412757071851297914938281250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (4022521167330653954925877854480039289 : Int) * 1 * (4910653864412757071851297914938281250 : Int) = (4022521167330653954925877854480039289 : Int) * 2455326932206378535925648957469140625 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS001G029082P07LogArgument / pow2z q11EdgeS001G029082P07LogK) = N3.frac (4022521167330653954925877854480039289) (4910653864412757071851297914938281250) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (4910653864412757071851297914938281250 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (900655782014 : Int) * 4910653864412757071851297914938281250 ≤ (4022521167330653954925877854480039289 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2400157377084582905473100985000253764 rfl
  have hInt18 : (4022521167330653954925877854480039289 : Int) * 1099511627776 < ((900655782014 : Int)+1) * 4910653864412757071851297914938281250 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2510496487328174166378196929938027485 rfl
  have hBridge19 : (rdn (q11EdgeS001G029082P07LogArgument / pow2z q11EdgeS001G029082P07LogK)) = N3.frac (900655782014) 1099511627776 := root129_rdn_cert (900655782014 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G029082P07LogDown = N3.frac (450327891007) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (900655782014 : Int) * 549755813888 = (450327891007 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS001G029082P07LogArgument / pow2z q11EdgeS001G029082P07LogK)) = q11EdgeS001G029082P07LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G029082P07LogUp_exact : rup (q11EdgeS001G029082P07LogArgument / pow2z q11EdgeS001G029082P07LogK) = q11EdgeS001G029082P07LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G029082P07LogK = pow2z (1 : Int) := by simp only [q11EdgeS001G029082P07LogK]
  have hBridge8 : pow2z q11EdgeS001G029082P07LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G029082P07LogArgument = N3.frac (4022521167330653954925877854480039289) (2455326932206378535925648957469140625) := rfl
  have hInt10 : (2455326932206378535925648957469140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4910653864412757071851297914938281250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (4022521167330653954925877854480039289 : Int) * 1 * (4910653864412757071851297914938281250 : Int) = (4022521167330653954925877854480039289 : Int) * 2455326932206378535925648957469140625 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS001G029082P07LogArgument / pow2z q11EdgeS001G029082P07LogK) = N3.frac (4022521167330653954925877854480039289) (4910653864412757071851297914938281250) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (4910653864412757071851297914938281250 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((900655782015 : Int)-1) * 4910653864412757071851297914938281250 < (4022521167330653954925877854480039289 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2400157377084582905473100985000253763 rfl
  have hInt18 : (4022521167330653954925877854480039289 : Int) * 1099511627776 ≤ (900655782015 : Int) * 4910653864412757071851297914938281250 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2510496487328174166378196929938027486 rfl
  have hBridge19 : (rup (q11EdgeS001G029082P07LogArgument / pow2z q11EdgeS001G029082P07LogK)) = N3.frac (900655782015) 1099511627776 := root129_rup_cert (900655782015 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G029082P07LogUp = N3.frac (900655782015) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (900655782015 : Int) * 1099511627776 = (900655782015 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS001G029082P07LogArgument / pow2z q11EdgeS001G029082P07LogK)) = q11EdgeS001G029082P07LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G029082P07LogY_exact : logCoordinate q11EdgeS001G029082P07LogDown = q11EdgeS001G029082P07LogY := by
  have hBridge1 : q11EdgeS001G029082P07LogDown = N3.frac (450327891007) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((450327891007 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-99427922881 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS001G029082P07LogDown - (1 : Rat)) = N3.frac (-99427922881) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((450327891007 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (1000083704895 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS001G029082P07LogDown + (1 : Rat)) = N3.frac (1000083704895) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1000083704895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1000083704895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-99427922881 : Int) * 549755813888 * (1000083704895 : Int) = (-99427922881 : Int) * 549755813888 * (1000083704895 : Int) := rfl
  have hBridge19 : ((q11EdgeS001G029082P07LogDown - (1 : Rat)) / (q11EdgeS001G029082P07LogDown + (1 : Rat))) = N3.frac (-99427922881) (1000083704895) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS001G029082P07LogDown = ((q11EdgeS001G029082P07LogDown - (1 : Rat)) / (q11EdgeS001G029082P07LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS001G029082P07LogDown = N3.frac (-99427922881) (1000083704895) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS001G029082P07LogY = N3.frac (-99427922881) (1000083704895) := rfl
  have hInt23 : (1000083704895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1000083704895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-99427922881 : Int) * 1000083704895 = (-99427922881 : Int) * 1000083704895 := rfl
  have hBridge26 : logCoordinate q11EdgeS001G029082P07LogDown = q11EdgeS001G029082P07LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS001G029082P07LogH0 : Rat := ((11045700278610645472510055477926013335312299387724047822715067850703663972475701605431005678798419488209872398132344294276 : Rat) / 11009211007446442119310371903194606288637577830208549242144317677953339125136204837729102536595334433172398520021591796875)
def q11EdgeS001G029082P07LogH1 : Rat := ((3691037480776037309380221552125177887063975491140127912460138100518616209944823217886378447102841 : Rat) / 11007368189126218615477339521477511636804322488837268325281384571915788059769256393535126941796875)
def q11EdgeS001G029082P07LogH2 : Rat := ((2216765777734292503650138103404754007520602698138091474099110742601396256 : Rat) / 11005525679273092259150511865416764898802369957149054014327137639395796875)
def q11EdgeS001G029082P07LogH3 : Rat := ((11088961224667111279893082441860318888951873134647 : Rat) / 77025784344848003850386905782613758115805916898125)
def q11EdgeS001G029082P07LogH4 : Rat := ((1232312754599719407403636 : Rat) / 11001841584761603916571275)
def q11EdgeS001G029082P07LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G029082P07LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G029082P07LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G029082P07LogP1 : Rat := ((9885911848430083340161 : Rat) / 1000167416796509446961025)
def q11EdgeS001G029082P07LogP2 : Rat := ((97731253074930307080435059934540042435505921 : Rat) / 1000334861621402647407622153020957897607869050625)
def q11EdgeS001G029082P07LogP3 : Rat := ((966162552735372538301337276482902448613287967751917075925572593281 : Rat) / 1000502334479372023559137442310614990800215450649914001302467058126890625)
def q11EdgeS001G029082P07LogP4 : Rat := ((9551397827596074602905931304233689127177100130142047497385429816325885594842771226058241 : Rat) / 1000669835375110783225212683770682876073120226257933484116489506537798914524477853957738812890625)
def q11EdgeS001G029082P07LogP5 : Rat := ((94424276952901392356058680496347844555312109071173245222342809226855572800968757366358984444468077491200316801 : Rat) / 1000837364313312919937306536654055117148870711837140840194937970723030829557836803429918412417757675742945320001962890625)
def q11EdgeS001G029082P07LogP6 : Rat := ((933470078308131521092648306206652987931809856752641309789347908637698357435989639059303106565543910932907999390712971582915446344961 : Rat) / 1001004921298673213080237533088303525565613456577909196134860215149270247500503827042335155872886335578292530097692924818217082079163730712890625)
theorem q11EdgeS001G029082P07LogH6_exact : hsum (q11EdgeS001G029082P07LogY ^ 2) 6 0 = q11EdgeS001G029082P07LogH6 := by
  have hBridge1 : q11EdgeS001G029082P07LogY = N3.frac (-99427922881) (1000083704895) := rfl
  have hInt2 : (1000083704895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1000083704895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1000167416796509446961025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-99427922881 : Int) * (-99427922881 : Int) * (1000167416796509446961025 : Int) = (9885911848430083340161 : Int) * 1000083704895 * 1000083704895 := rfl
  have hBridge6 : (q11EdgeS001G029082P07LogY * q11EdgeS001G029082P07LogY) = N3.frac (9885911848430083340161) (1000167416796509446961025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G029082P07LogY ^ 2) = (q11EdgeS001G029082P07LogY * q11EdgeS001G029082P07LogY) := pow_two q11EdgeS001G029082P07LogY
  have hBridge8 : (q11EdgeS001G029082P07LogY ^ 2) = N3.frac (9885911848430083340161) (1000167416796509446961025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G029082P07LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS001G029082P07LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS001G029082P07LogH5_exact : hsum (q11EdgeS001G029082P07LogY ^ 2) 5 1 = q11EdgeS001G029082P07LogH5 := by
  have hBridge1 : q11EdgeS001G029082P07LogY = N3.frac (-99427922881) (1000083704895) := rfl
  have hInt2 : (1000083704895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1000083704895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1000167416796509446961025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-99427922881 : Int) * (-99427922881 : Int) * (1000167416796509446961025 : Int) = (9885911848430083340161 : Int) * 1000083704895 * 1000083704895 := rfl
  have hBridge6 : (q11EdgeS001G029082P07LogY * q11EdgeS001G029082P07LogY) = N3.frac (9885911848430083340161) (1000167416796509446961025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G029082P07LogY ^ 2) = (q11EdgeS001G029082P07LogY * q11EdgeS001G029082P07LogY) := pow_two q11EdgeS001G029082P07LogY
  have hBridge8 : (q11EdgeS001G029082P07LogY ^ 2) = N3.frac (9885911848430083340161) (1000167416796509446961025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G029082P07LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G029082P07LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (1000167416796509446961025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (9885911848430083340161 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1000167416796509446961025 * 1 := rfl
  have hBridge23 : ((q11EdgeS001G029082P07LogY ^ 2) * q11EdgeS001G029082P07LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G029082P07LogY ^ 2) * q11EdgeS001G029082P07LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G029082P07LogY ^ 2) * q11EdgeS001G029082P07LogH6)) = q11EdgeS001G029082P07LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G029082P07LogY ^ 2) 5 0 q11EdgeS001G029082P07LogH6 q11EdgeS001G029082P07LogH5 q11EdgeS001G029082P07LogH6_exact hBridge32
theorem q11EdgeS001G029082P07LogH4_exact : hsum (q11EdgeS001G029082P07LogY ^ 2) 4 2 = q11EdgeS001G029082P07LogH4 := by
  have hBridge1 : q11EdgeS001G029082P07LogY = N3.frac (-99427922881) (1000083704895) := rfl
  have hInt2 : (1000083704895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1000083704895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1000167416796509446961025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-99427922881 : Int) * (-99427922881 : Int) * (1000167416796509446961025 : Int) = (9885911848430083340161 : Int) * 1000083704895 * 1000083704895 := rfl
  have hBridge6 : (q11EdgeS001G029082P07LogY * q11EdgeS001G029082P07LogY) = N3.frac (9885911848430083340161) (1000167416796509446961025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G029082P07LogY ^ 2) = (q11EdgeS001G029082P07LogY * q11EdgeS001G029082P07LogY) := pow_two q11EdgeS001G029082P07LogY
  have hBridge8 : (q11EdgeS001G029082P07LogY ^ 2) = N3.frac (9885911848430083340161) (1000167416796509446961025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G029082P07LogH4 = N3.frac (1232312754599719407403636) (11001841584761603916571275) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G029082P07LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (1000167416796509446961025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (11001841584761603916571275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (9885911848430083340161 : Int) * (1 : Int) * (11001841584761603916571275 : Int) = (9885911848430083340161 : Int) * 1000167416796509446961025 * 11 := rfl
  have hBridge23 : ((q11EdgeS001G029082P07LogY ^ 2) * q11EdgeS001G029082P07LogH5) = N3.frac (9885911848430083340161) (11001841584761603916571275) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (11001841584761603916571275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11001841584761603916571275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 11001841584761603916571275 + (9885911848430083340161 : Int) * 9) * (11001841584761603916571275 : Int) = (1232312754599719407403636 : Int) * 9 * 11001841584761603916571275 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G029082P07LogY ^ 2) * q11EdgeS001G029082P07LogH5)) = N3.frac (1232312754599719407403636) (11001841584761603916571275) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11001841584761603916571275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11001841584761603916571275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1232312754599719407403636 : Int) * 11001841584761603916571275 = (1232312754599719407403636 : Int) * 11001841584761603916571275 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G029082P07LogY ^ 2) * q11EdgeS001G029082P07LogH5)) = q11EdgeS001G029082P07LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G029082P07LogY ^ 2) 4 1 q11EdgeS001G029082P07LogH5 q11EdgeS001G029082P07LogH4 q11EdgeS001G029082P07LogH5_exact hBridge32
theorem q11EdgeS001G029082P07LogH3_exact : hsum (q11EdgeS001G029082P07LogY ^ 2) 3 3 = q11EdgeS001G029082P07LogH3 := by
  have hBridge1 : q11EdgeS001G029082P07LogY = N3.frac (-99427922881) (1000083704895) := rfl
  have hInt2 : (1000083704895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1000083704895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1000167416796509446961025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-99427922881 : Int) * (-99427922881 : Int) * (1000167416796509446961025 : Int) = (9885911848430083340161 : Int) * 1000083704895 * 1000083704895 := rfl
  have hBridge6 : (q11EdgeS001G029082P07LogY * q11EdgeS001G029082P07LogY) = N3.frac (9885911848430083340161) (1000167416796509446961025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G029082P07LogY ^ 2) = (q11EdgeS001G029082P07LogY * q11EdgeS001G029082P07LogY) := pow_two q11EdgeS001G029082P07LogY
  have hBridge8 : (q11EdgeS001G029082P07LogY ^ 2) = N3.frac (9885911848430083340161) (1000167416796509446961025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G029082P07LogH3 = N3.frac (11088961224667111279893082441860318888951873134647) (77025784344848003850386905782613758115805916898125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G029082P07LogH4 = N3.frac (1232312754599719407403636) (11001841584761603916571275) := rfl
  have hInt19 : (1000167416796509446961025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11001841584761603916571275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (11003683477835429121483843683230536873686559556875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (9885911848430083340161 : Int) * (1232312754599719407403636 : Int) * (11003683477835429121483843683230536873686559556875 : Int) = (12182535261668879772748394089968859323616225396 : Int) * 1000167416796509446961025 * 11001841584761603916571275 := rfl
  have hBridge23 : ((q11EdgeS001G029082P07LogY ^ 2) * q11EdgeS001G029082P07LogH4) = N3.frac (12182535261668879772748394089968859323616225396) (11003683477835429121483843683230536873686559556875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (11003683477835429121483843683230536873686559556875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (77025784344848003850386905782613758115805916898125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 11003683477835429121483843683230536873686559556875 + (12182535261668879772748394089968859323616225396 : Int) * 7) * (77025784344848003850386905782613758115805916898125 : Int) = (11088961224667111279893082441860318888951873134647 : Int) * 7 * 11003683477835429121483843683230536873686559556875 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G029082P07LogY ^ 2) * q11EdgeS001G029082P07LogH4)) = N3.frac (11088961224667111279893082441860318888951873134647) (77025784344848003850386905782613758115805916898125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (77025784344848003850386905782613758115805916898125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (77025784344848003850386905782613758115805916898125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11088961224667111279893082441860318888951873134647 : Int) * 77025784344848003850386905782613758115805916898125 = (11088961224667111279893082441860318888951873134647 : Int) * 77025784344848003850386905782613758115805916898125 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G029082P07LogY ^ 2) * q11EdgeS001G029082P07LogH4)) = q11EdgeS001G029082P07LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G029082P07LogY ^ 2) 3 2 q11EdgeS001G029082P07LogH4 q11EdgeS001G029082P07LogH3 q11EdgeS001G029082P07LogH4_exact hBridge32
theorem q11EdgeS001G029082P07LogH2_exact : hsum (q11EdgeS001G029082P07LogY ^ 2) 2 4 = q11EdgeS001G029082P07LogH2 := by
  have hBridge1 : q11EdgeS001G029082P07LogY = N3.frac (-99427922881) (1000083704895) := rfl
  have hInt2 : (1000083704895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1000083704895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1000167416796509446961025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-99427922881 : Int) * (-99427922881 : Int) * (1000167416796509446961025 : Int) = (9885911848430083340161 : Int) * 1000083704895 * 1000083704895 := rfl
  have hBridge6 : (q11EdgeS001G029082P07LogY * q11EdgeS001G029082P07LogY) = N3.frac (9885911848430083340161) (1000167416796509446961025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G029082P07LogY ^ 2) = (q11EdgeS001G029082P07LogY * q11EdgeS001G029082P07LogY) := pow_two q11EdgeS001G029082P07LogY
  have hBridge8 : (q11EdgeS001G029082P07LogY ^ 2) = N3.frac (9885911848430083340161) (1000167416796509446961025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G029082P07LogH2 = N3.frac (2216765777734292503650138103404754007520602698138091474099110742601396256) (11005525679273092259150511865416764898802369957149054014327137639395796875) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G029082P07LogH3 = N3.frac (11088961224667111279893082441860318888951873134647) (77025784344848003850386905782613758115805916898125) := rfl
  have hInt19 : (1000167416796509446961025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (77025784344848003850386905782613758115805916898125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (11005525679273092259150511865416764898802369957149054014327137639395796875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (9885911848430083340161 : Int) * (11088961224667111279893082441860318888951873134647 : Int) * (11005525679273092259150511865416764898802369957149054014327137639395796875 : Int) = (15660641879674051820035730321401027760128706708280671233683214722236881 : Int) * 1000167416796509446961025 * 77025784344848003850386905782613758115805916898125 := rfl
  have hBridge23 : ((q11EdgeS001G029082P07LogY ^ 2) * q11EdgeS001G029082P07LogH3) = N3.frac (15660641879674051820035730321401027760128706708280671233683214722236881) (11005525679273092259150511865416764898802369957149054014327137639395796875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (11005525679273092259150511865416764898802369957149054014327137639395796875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11005525679273092259150511865416764898802369957149054014327137639395796875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 11005525679273092259150511865416764898802369957149054014327137639395796875 + (15660641879674051820035730321401027760128706708280671233683214722236881 : Int) * 5) * (11005525679273092259150511865416764898802369957149054014327137639395796875 : Int) = (2216765777734292503650138103404754007520602698138091474099110742601396256 : Int) * 5 * 11005525679273092259150511865416764898802369957149054014327137639395796875 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G029082P07LogY ^ 2) * q11EdgeS001G029082P07LogH3)) = N3.frac (2216765777734292503650138103404754007520602698138091474099110742601396256) (11005525679273092259150511865416764898802369957149054014327137639395796875) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11005525679273092259150511865416764898802369957149054014327137639395796875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11005525679273092259150511865416764898802369957149054014327137639395796875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2216765777734292503650138103404754007520602698138091474099110742601396256 : Int) * 11005525679273092259150511865416764898802369957149054014327137639395796875 = (2216765777734292503650138103404754007520602698138091474099110742601396256 : Int) * 11005525679273092259150511865416764898802369957149054014327137639395796875 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G029082P07LogY ^ 2) * q11EdgeS001G029082P07LogH3)) = q11EdgeS001G029082P07LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G029082P07LogY ^ 2) 2 3 q11EdgeS001G029082P07LogH3 q11EdgeS001G029082P07LogH2 q11EdgeS001G029082P07LogH3_exact hBridge32
theorem q11EdgeS001G029082P07LogH1_exact : hsum (q11EdgeS001G029082P07LogY ^ 2) 1 5 = q11EdgeS001G029082P07LogH1 := by
  have hBridge1 : q11EdgeS001G029082P07LogY = N3.frac (-99427922881) (1000083704895) := rfl
  have hInt2 : (1000083704895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1000083704895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1000167416796509446961025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-99427922881 : Int) * (-99427922881 : Int) * (1000167416796509446961025 : Int) = (9885911848430083340161 : Int) * 1000083704895 * 1000083704895 := rfl
  have hBridge6 : (q11EdgeS001G029082P07LogY * q11EdgeS001G029082P07LogY) = N3.frac (9885911848430083340161) (1000167416796509446961025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G029082P07LogY ^ 2) = (q11EdgeS001G029082P07LogY * q11EdgeS001G029082P07LogY) := pow_two q11EdgeS001G029082P07LogY
  have hBridge8 : (q11EdgeS001G029082P07LogY ^ 2) = N3.frac (9885911848430083340161) (1000167416796509446961025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G029082P07LogH1 = N3.frac (3691037480776037309380221552125177887063975491140127912460138100518616209944823217886378447102841) (11007368189126218615477339521477511636804322488837268325281384571915788059769256393535126941796875) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G029082P07LogH2 = N3.frac (2216765777734292503650138103404754007520602698138091474099110742601396256) (11005525679273092259150511865416764898802369957149054014327137639395796875) := rfl
  have hInt19 : (1000167416796509446961025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11005525679273092259150511865416764898802369957149054014327137639395796875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (11007368189126218615477339521477511636804322488837268325281384571915788059769256393535126941796875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (9885911848430083340161 : Int) * (2216765777734292503650138103404754007520602698138091474099110742601396256 : Int) * (11007368189126218615477339521477511636804322488837268325281384571915788059769256393535126941796875 : Int) = (21914751067297770887775044966007341462534661527705137366343243213353523355071086708002799837216 : Int) * 1000167416796509446961025 * 11005525679273092259150511865416764898802369957149054014327137639395796875 := rfl
  have hBridge23 : ((q11EdgeS001G029082P07LogY ^ 2) * q11EdgeS001G029082P07LogH2) = N3.frac (21914751067297770887775044966007341462534661527705137366343243213353523355071086708002799837216) (11007368189126218615477339521477511636804322488837268325281384571915788059769256393535126941796875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (11007368189126218615477339521477511636804322488837268325281384571915788059769256393535126941796875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11007368189126218615477339521477511636804322488837268325281384571915788059769256393535126941796875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 11007368189126218615477339521477511636804322488837268325281384571915788059769256393535126941796875 + (21914751067297770887775044966007341462534661527705137366343243213353523355071086708002799837216 : Int) * 3) * (11007368189126218615477339521477511636804322488837268325281384571915788059769256393535126941796875 : Int) = (3691037480776037309380221552125177887063975491140127912460138100518616209944823217886378447102841 : Int) * 3 * 11007368189126218615477339521477511636804322488837268325281384571915788059769256393535126941796875 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G029082P07LogY ^ 2) * q11EdgeS001G029082P07LogH2)) = N3.frac (3691037480776037309380221552125177887063975491140127912460138100518616209944823217886378447102841) (11007368189126218615477339521477511636804322488837268325281384571915788059769256393535126941796875) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11007368189126218615477339521477511636804322488837268325281384571915788059769256393535126941796875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11007368189126218615477339521477511636804322488837268325281384571915788059769256393535126941796875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3691037480776037309380221552125177887063975491140127912460138100518616209944823217886378447102841 : Int) * 11007368189126218615477339521477511636804322488837268325281384571915788059769256393535126941796875 = (3691037480776037309380221552125177887063975491140127912460138100518616209944823217886378447102841 : Int) * 11007368189126218615477339521477511636804322488837268325281384571915788059769256393535126941796875 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G029082P07LogY ^ 2) * q11EdgeS001G029082P07LogH2)) = q11EdgeS001G029082P07LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G029082P07LogY ^ 2) 1 4 q11EdgeS001G029082P07LogH2 q11EdgeS001G029082P07LogH1 q11EdgeS001G029082P07LogH2_exact hBridge32
theorem q11EdgeS001G029082P07LogH0_exact : hsum (q11EdgeS001G029082P07LogY ^ 2) 0 6 = q11EdgeS001G029082P07LogH0 := by
  have hBridge1 : q11EdgeS001G029082P07LogY = N3.frac (-99427922881) (1000083704895) := rfl
  have hInt2 : (1000083704895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1000083704895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1000167416796509446961025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-99427922881 : Int) * (-99427922881 : Int) * (1000167416796509446961025 : Int) = (9885911848430083340161 : Int) * 1000083704895 * 1000083704895 := rfl
  have hBridge6 : (q11EdgeS001G029082P07LogY * q11EdgeS001G029082P07LogY) = N3.frac (9885911848430083340161) (1000167416796509446961025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G029082P07LogY ^ 2) = (q11EdgeS001G029082P07LogY * q11EdgeS001G029082P07LogY) := pow_two q11EdgeS001G029082P07LogY
  have hBridge8 : (q11EdgeS001G029082P07LogY ^ 2) = N3.frac (9885911848430083340161) (1000167416796509446961025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G029082P07LogH0 = N3.frac (11045700278610645472510055477926013335312299387724047822715067850703663972475701605431005678798419488209872398132344294276) (11009211007446442119310371903194606288637577830208549242144317677953339125136204837729102536595334433172398520021591796875) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G029082P07LogH1 = N3.frac (3691037480776037309380221552125177887063975491140127912460138100518616209944823217886378447102841) (11007368189126218615477339521477511636804322488837268325281384571915788059769256393535126941796875) := rfl
  have hInt19 : (1000167416796509446961025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11007368189126218615477339521477511636804322488837268325281384571915788059769256393535126941796875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (11009211007446442119310371903194606288637577830208549242144317677953339125136204837729102536595334433172398520021591796875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (9885911848430083340161 : Int) * (3691037480776037309380221552125177887063975491140127912460138100518616209944823217886378447102841 : Int) * (11009211007446442119310371903194606288637577830208549242144317677953339125136204837729102536595334433172398520021591796875 : Int) = (36489271164203353199683574731407046674721557515498580570750172750324847339496767701903142203085055037473878110752497401 : Int) * 1000167416796509446961025 * 11007368189126218615477339521477511636804322488837268325281384571915788059769256393535126941796875 := rfl
  have hBridge23 : ((q11EdgeS001G029082P07LogY ^ 2) * q11EdgeS001G029082P07LogH1) = N3.frac (36489271164203353199683574731407046674721557515498580570750172750324847339496767701903142203085055037473878110752497401) (11009211007446442119310371903194606288637577830208549242144317677953339125136204837729102536595334433172398520021591796875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (11009211007446442119310371903194606288637577830208549242144317677953339125136204837729102536595334433172398520021591796875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11009211007446442119310371903194606288637577830208549242144317677953339125136204837729102536595334433172398520021591796875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 11009211007446442119310371903194606288637577830208549242144317677953339125136204837729102536595334433172398520021591796875 + (36489271164203353199683574731407046674721557515498580570750172750324847339496767701903142203085055037473878110752497401 : Int) * 1) * (11009211007446442119310371903194606288637577830208549242144317677953339125136204837729102536595334433172398520021591796875 : Int) = (11045700278610645472510055477926013335312299387724047822715067850703663972475701605431005678798419488209872398132344294276 : Int) * 1 * 11009211007446442119310371903194606288637577830208549242144317677953339125136204837729102536595334433172398520021591796875 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G029082P07LogY ^ 2) * q11EdgeS001G029082P07LogH1)) = N3.frac (11045700278610645472510055477926013335312299387724047822715067850703663972475701605431005678798419488209872398132344294276) (11009211007446442119310371903194606288637577830208549242144317677953339125136204837729102536595334433172398520021591796875) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11009211007446442119310371903194606288637577830208549242144317677953339125136204837729102536595334433172398520021591796875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11009211007446442119310371903194606288637577830208549242144317677953339125136204837729102536595334433172398520021591796875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11045700278610645472510055477926013335312299387724047822715067850703663972475701605431005678798419488209872398132344294276 : Int) * 11009211007446442119310371903194606288637577830208549242144317677953339125136204837729102536595334433172398520021591796875 = (11045700278610645472510055477926013335312299387724047822715067850703663972475701605431005678798419488209872398132344294276 : Int) * 11009211007446442119310371903194606288637577830208549242144317677953339125136204837729102536595334433172398520021591796875 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G029082P07LogY ^ 2) * q11EdgeS001G029082P07LogH1)) = q11EdgeS001G029082P07LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G029082P07LogY ^ 2) 0 5 q11EdgeS001G029082P07LogH1 q11EdgeS001G029082P07LogH0 q11EdgeS001G029082P07LogH1_exact hBridge32
theorem q11EdgeS001G029082P07LogP0_exact : (q11EdgeS001G029082P07LogY ^ 2) ^ (0 : Nat) = q11EdgeS001G029082P07LogP0 := by
  have hBridge1 : q11EdgeS001G029082P07LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G029082P07LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS001G029082P07LogP1_exact : (q11EdgeS001G029082P07LogY ^ 2) ^ (1 : Nat) = q11EdgeS001G029082P07LogP1 := by
  have hBridge1 : q11EdgeS001G029082P07LogP1 = N3.frac (9885911848430083340161) (1000167416796509446961025) := rfl
  have hBridge2 : q11EdgeS001G029082P07LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G029082P07LogY = N3.frac (-99427922881) (1000083704895) := rfl
  have hInt4 : (1000083704895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1000083704895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1000167416796509446961025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-99427922881 : Int) * (-99427922881 : Int) * (1000167416796509446961025 : Int) = (9885911848430083340161 : Int) * 1000083704895 * 1000083704895 := rfl
  have hBridge8 : (q11EdgeS001G029082P07LogY * q11EdgeS001G029082P07LogY) = N3.frac (9885911848430083340161) (1000167416796509446961025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G029082P07LogY ^ 2) = (q11EdgeS001G029082P07LogY * q11EdgeS001G029082P07LogY) := pow_two q11EdgeS001G029082P07LogY
  have hBridge10 : (q11EdgeS001G029082P07LogY ^ 2) = N3.frac (9885911848430083340161) (1000167416796509446961025) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1000167416796509446961025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1000167416796509446961025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (9885911848430083340161 : Int) * (1000167416796509446961025 : Int) = (9885911848430083340161 : Int) * 1 * 1000167416796509446961025 := rfl
  have hBridge15 : (q11EdgeS001G029082P07LogP0 * (q11EdgeS001G029082P07LogY ^ 2)) = N3.frac (9885911848430083340161) (1000167416796509446961025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1000167416796509446961025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1000167416796509446961025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (9885911848430083340161 : Int) * 1000167416796509446961025 = (9885911848430083340161 : Int) * 1000167416796509446961025 := rfl
  have hBridge19 : (q11EdgeS001G029082P07LogP0 * (q11EdgeS001G029082P07LogY ^ 2)) = q11EdgeS001G029082P07LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G029082P07LogY ^ 2) 0 q11EdgeS001G029082P07LogP0 q11EdgeS001G029082P07LogP1 q11EdgeS001G029082P07LogP0_exact hBridge19
theorem q11EdgeS001G029082P07LogP2_exact : (q11EdgeS001G029082P07LogY ^ 2) ^ (2 : Nat) = q11EdgeS001G029082P07LogP2 := by
  have hBridge1 : q11EdgeS001G029082P07LogP2 = N3.frac (97731253074930307080435059934540042435505921) (1000334861621402647407622153020957897607869050625) := rfl
  have hBridge2 : q11EdgeS001G029082P07LogP1 = N3.frac (9885911848430083340161) (1000167416796509446961025) := rfl
  have hBridge3 : q11EdgeS001G029082P07LogY = N3.frac (-99427922881) (1000083704895) := rfl
  have hInt4 : (1000083704895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1000083704895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1000167416796509446961025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-99427922881 : Int) * (-99427922881 : Int) * (1000167416796509446961025 : Int) = (9885911848430083340161 : Int) * 1000083704895 * 1000083704895 := rfl
  have hBridge8 : (q11EdgeS001G029082P07LogY * q11EdgeS001G029082P07LogY) = N3.frac (9885911848430083340161) (1000167416796509446961025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G029082P07LogY ^ 2) = (q11EdgeS001G029082P07LogY * q11EdgeS001G029082P07LogY) := pow_two q11EdgeS001G029082P07LogY
  have hBridge10 : (q11EdgeS001G029082P07LogY ^ 2) = N3.frac (9885911848430083340161) (1000167416796509446961025) := hBridge9.trans hBridge8
  have hInt11 : (1000167416796509446961025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1000167416796509446961025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1000334861621402647407622153020957897607869050625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9885911848430083340161 : Int) * (9885911848430083340161 : Int) * (1000334861621402647407622153020957897607869050625 : Int) = (97731253074930307080435059934540042435505921 : Int) * 1000167416796509446961025 * 1000167416796509446961025 := rfl
  have hBridge15 : (q11EdgeS001G029082P07LogP1 * (q11EdgeS001G029082P07LogY ^ 2)) = N3.frac (97731253074930307080435059934540042435505921) (1000334861621402647407622153020957897607869050625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1000334861621402647407622153020957897607869050625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1000334861621402647407622153020957897607869050625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (97731253074930307080435059934540042435505921 : Int) * 1000334861621402647407622153020957897607869050625 = (97731253074930307080435059934540042435505921 : Int) * 1000334861621402647407622153020957897607869050625 := rfl
  have hBridge19 : (q11EdgeS001G029082P07LogP1 * (q11EdgeS001G029082P07LogY ^ 2)) = q11EdgeS001G029082P07LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G029082P07LogY ^ 2) 1 q11EdgeS001G029082P07LogP1 q11EdgeS001G029082P07LogP2 q11EdgeS001G029082P07LogP1_exact hBridge19
theorem q11EdgeS001G029082P07LogP3_exact : (q11EdgeS001G029082P07LogY ^ 2) ^ (3 : Nat) = q11EdgeS001G029082P07LogP3 := by
  have hBridge1 : q11EdgeS001G029082P07LogP3 = N3.frac (966162552735372538301337276482902448613287967751917075925572593281) (1000502334479372023559137442310614990800215450649914001302467058126890625) := rfl
  have hBridge2 : q11EdgeS001G029082P07LogP2 = N3.frac (97731253074930307080435059934540042435505921) (1000334861621402647407622153020957897607869050625) := rfl
  have hBridge3 : q11EdgeS001G029082P07LogY = N3.frac (-99427922881) (1000083704895) := rfl
  have hInt4 : (1000083704895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1000083704895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1000167416796509446961025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-99427922881 : Int) * (-99427922881 : Int) * (1000167416796509446961025 : Int) = (9885911848430083340161 : Int) * 1000083704895 * 1000083704895 := rfl
  have hBridge8 : (q11EdgeS001G029082P07LogY * q11EdgeS001G029082P07LogY) = N3.frac (9885911848430083340161) (1000167416796509446961025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G029082P07LogY ^ 2) = (q11EdgeS001G029082P07LogY * q11EdgeS001G029082P07LogY) := pow_two q11EdgeS001G029082P07LogY
  have hBridge10 : (q11EdgeS001G029082P07LogY ^ 2) = N3.frac (9885911848430083340161) (1000167416796509446961025) := hBridge9.trans hBridge8
  have hInt11 : (1000334861621402647407622153020957897607869050625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1000167416796509446961025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1000502334479372023559137442310614990800215450649914001302467058126890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (97731253074930307080435059934540042435505921 : Int) * (9885911848430083340161 : Int) * (1000502334479372023559137442310614990800215450649914001302467058126890625 : Int) = (966162552735372538301337276482902448613287967751917075925572593281 : Int) * 1000334861621402647407622153020957897607869050625 * 1000167416796509446961025 := rfl
  have hBridge15 : (q11EdgeS001G029082P07LogP2 * (q11EdgeS001G029082P07LogY ^ 2)) = N3.frac (966162552735372538301337276482902448613287967751917075925572593281) (1000502334479372023559137442310614990800215450649914001302467058126890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1000502334479372023559137442310614990800215450649914001302467058126890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1000502334479372023559137442310614990800215450649914001302467058126890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (966162552735372538301337276482902448613287967751917075925572593281 : Int) * 1000502334479372023559137442310614990800215450649914001302467058126890625 = (966162552735372538301337276482902448613287967751917075925572593281 : Int) * 1000502334479372023559137442310614990800215450649914001302467058126890625 := rfl
  have hBridge19 : (q11EdgeS001G029082P07LogP2 * (q11EdgeS001G029082P07LogY ^ 2)) = q11EdgeS001G029082P07LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G029082P07LogY ^ 2) 2 q11EdgeS001G029082P07LogP2 q11EdgeS001G029082P07LogP3 q11EdgeS001G029082P07LogP2_exact hBridge19
theorem q11EdgeS001G029082P07LogP4_exact : (q11EdgeS001G029082P07LogY ^ 2) ^ (4 : Nat) = q11EdgeS001G029082P07LogP4 := by
  have hBridge1 : q11EdgeS001G029082P07LogP4 = N3.frac (9551397827596074602905931304233689127177100130142047497385429816325885594842771226058241) (1000669835375110783225212683770682876073120226257933484116489506537798914524477853957738812890625) := rfl
  have hBridge2 : q11EdgeS001G029082P07LogP3 = N3.frac (966162552735372538301337276482902448613287967751917075925572593281) (1000502334479372023559137442310614990800215450649914001302467058126890625) := rfl
  have hBridge3 : q11EdgeS001G029082P07LogY = N3.frac (-99427922881) (1000083704895) := rfl
  have hInt4 : (1000083704895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1000083704895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1000167416796509446961025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-99427922881 : Int) * (-99427922881 : Int) * (1000167416796509446961025 : Int) = (9885911848430083340161 : Int) * 1000083704895 * 1000083704895 := rfl
  have hBridge8 : (q11EdgeS001G029082P07LogY * q11EdgeS001G029082P07LogY) = N3.frac (9885911848430083340161) (1000167416796509446961025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G029082P07LogY ^ 2) = (q11EdgeS001G029082P07LogY * q11EdgeS001G029082P07LogY) := pow_two q11EdgeS001G029082P07LogY
  have hBridge10 : (q11EdgeS001G029082P07LogY ^ 2) = N3.frac (9885911848430083340161) (1000167416796509446961025) := hBridge9.trans hBridge8
  have hInt11 : (1000502334479372023559137442310614990800215450649914001302467058126890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1000167416796509446961025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1000669835375110783225212683770682876073120226257933484116489506537798914524477853957738812890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (966162552735372538301337276482902448613287967751917075925572593281 : Int) * (9885911848430083340161 : Int) * (1000669835375110783225212683770682876073120226257933484116489506537798914524477853957738812890625 : Int) = (9551397827596074602905931304233689127177100130142047497385429816325885594842771226058241 : Int) * 1000502334479372023559137442310614990800215450649914001302467058126890625 * 1000167416796509446961025 := rfl
  have hBridge15 : (q11EdgeS001G029082P07LogP3 * (q11EdgeS001G029082P07LogY ^ 2)) = N3.frac (9551397827596074602905931304233689127177100130142047497385429816325885594842771226058241) (1000669835375110783225212683770682876073120226257933484116489506537798914524477853957738812890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1000669835375110783225212683770682876073120226257933484116489506537798914524477853957738812890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1000669835375110783225212683770682876073120226257933484116489506537798914524477853957738812890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (9551397827596074602905931304233689127177100130142047497385429816325885594842771226058241 : Int) * 1000669835375110783225212683770682876073120226257933484116489506537798914524477853957738812890625 = (9551397827596074602905931304233689127177100130142047497385429816325885594842771226058241 : Int) * 1000669835375110783225212683770682876073120226257933484116489506537798914524477853957738812890625 := rfl
  have hBridge19 : (q11EdgeS001G029082P07LogP3 * (q11EdgeS001G029082P07LogY ^ 2)) = q11EdgeS001G029082P07LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G029082P07LogY ^ 2) 3 q11EdgeS001G029082P07LogP3 q11EdgeS001G029082P07LogP4 q11EdgeS001G029082P07LogP3_exact hBridge19
theorem q11EdgeS001G029082P07LogP5_exact : (q11EdgeS001G029082P07LogY ^ 2) ^ (5 : Nat) = q11EdgeS001G029082P07LogP5 := by
  have hBridge1 : q11EdgeS001G029082P07LogP5 = N3.frac (94424276952901392356058680496347844555312109071173245222342809226855572800968757366358984444468077491200316801) (1000837364313312919937306536654055117148870711837140840194937970723030829557836803429918412417757675742945320001962890625) := rfl
  have hBridge2 : q11EdgeS001G029082P07LogP4 = N3.frac (9551397827596074602905931304233689127177100130142047497385429816325885594842771226058241) (1000669835375110783225212683770682876073120226257933484116489506537798914524477853957738812890625) := rfl
  have hBridge3 : q11EdgeS001G029082P07LogY = N3.frac (-99427922881) (1000083704895) := rfl
  have hInt4 : (1000083704895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1000083704895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1000167416796509446961025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-99427922881 : Int) * (-99427922881 : Int) * (1000167416796509446961025 : Int) = (9885911848430083340161 : Int) * 1000083704895 * 1000083704895 := rfl
  have hBridge8 : (q11EdgeS001G029082P07LogY * q11EdgeS001G029082P07LogY) = N3.frac (9885911848430083340161) (1000167416796509446961025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G029082P07LogY ^ 2) = (q11EdgeS001G029082P07LogY * q11EdgeS001G029082P07LogY) := pow_two q11EdgeS001G029082P07LogY
  have hBridge10 : (q11EdgeS001G029082P07LogY ^ 2) = N3.frac (9885911848430083340161) (1000167416796509446961025) := hBridge9.trans hBridge8
  have hInt11 : (1000669835375110783225212683770682876073120226257933484116489506537798914524477853957738812890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1000167416796509446961025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1000837364313312919937306536654055117148870711837140840194937970723030829557836803429918412417757675742945320001962890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9551397827596074602905931304233689127177100130142047497385429816325885594842771226058241 : Int) * (9885911848430083340161 : Int) * (1000837364313312919937306536654055117148870711837140840194937970723030829557836803429918412417757675742945320001962890625 : Int) = (94424276952901392356058680496347844555312109071173245222342809226855572800968757366358984444468077491200316801 : Int) * 1000669835375110783225212683770682876073120226257933484116489506537798914524477853957738812890625 * 1000167416796509446961025 := rfl
  have hBridge15 : (q11EdgeS001G029082P07LogP4 * (q11EdgeS001G029082P07LogY ^ 2)) = N3.frac (94424276952901392356058680496347844555312109071173245222342809226855572800968757366358984444468077491200316801) (1000837364313312919937306536654055117148870711837140840194937970723030829557836803429918412417757675742945320001962890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1000837364313312919937306536654055117148870711837140840194937970723030829557836803429918412417757675742945320001962890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1000837364313312919937306536654055117148870711837140840194937970723030829557836803429918412417757675742945320001962890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (94424276952901392356058680496347844555312109071173245222342809226855572800968757366358984444468077491200316801 : Int) * 1000837364313312919937306536654055117148870711837140840194937970723030829557836803429918412417757675742945320001962890625 = (94424276952901392356058680496347844555312109071173245222342809226855572800968757366358984444468077491200316801 : Int) * 1000837364313312919937306536654055117148870711837140840194937970723030829557836803429918412417757675742945320001962890625 := rfl
  have hBridge19 : (q11EdgeS001G029082P07LogP4 * (q11EdgeS001G029082P07LogY ^ 2)) = q11EdgeS001G029082P07LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G029082P07LogY ^ 2) 4 q11EdgeS001G029082P07LogP4 q11EdgeS001G029082P07LogP5 q11EdgeS001G029082P07LogP4_exact hBridge19
theorem q11EdgeS001G029082P07LogP6_exact : (q11EdgeS001G029082P07LogY ^ 2) ^ (6 : Nat) = q11EdgeS001G029082P07LogP6 := by
  have hBridge1 : q11EdgeS001G029082P07LogP6 = N3.frac (933470078308131521092648306206652987931809856752641309789347908637698357435989639059303106565543910932907999390712971582915446344961) (1001004921298673213080237533088303525565613456577909196134860215149270247500503827042335155872886335578292530097692924818217082079163730712890625) := rfl
  have hBridge2 : q11EdgeS001G029082P07LogP5 = N3.frac (94424276952901392356058680496347844555312109071173245222342809226855572800968757366358984444468077491200316801) (1000837364313312919937306536654055117148870711837140840194937970723030829557836803429918412417757675742945320001962890625) := rfl
  have hBridge3 : q11EdgeS001G029082P07LogY = N3.frac (-99427922881) (1000083704895) := rfl
  have hInt4 : (1000083704895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1000083704895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1000167416796509446961025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-99427922881 : Int) * (-99427922881 : Int) * (1000167416796509446961025 : Int) = (9885911848430083340161 : Int) * 1000083704895 * 1000083704895 := rfl
  have hBridge8 : (q11EdgeS001G029082P07LogY * q11EdgeS001G029082P07LogY) = N3.frac (9885911848430083340161) (1000167416796509446961025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G029082P07LogY ^ 2) = (q11EdgeS001G029082P07LogY * q11EdgeS001G029082P07LogY) := pow_two q11EdgeS001G029082P07LogY
  have hBridge10 : (q11EdgeS001G029082P07LogY ^ 2) = N3.frac (9885911848430083340161) (1000167416796509446961025) := hBridge9.trans hBridge8
  have hInt11 : (1000837364313312919937306536654055117148870711837140840194937970723030829557836803429918412417757675742945320001962890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1000167416796509446961025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1001004921298673213080237533088303525565613456577909196134860215149270247500503827042335155872886335578292530097692924818217082079163730712890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (94424276952901392356058680496347844555312109071173245222342809226855572800968757366358984444468077491200316801 : Int) * (9885911848430083340161 : Int) * (1001004921298673213080237533088303525565613456577909196134860215149270247500503827042335155872886335578292530097692924818217082079163730712890625 : Int) = (933470078308131521092648306206652987931809856752641309789347908637698357435989639059303106565543910932907999390712971582915446344961 : Int) * 1000837364313312919937306536654055117148870711837140840194937970723030829557836803429918412417757675742945320001962890625 * 1000167416796509446961025 := rfl
  have hBridge15 : (q11EdgeS001G029082P07LogP5 * (q11EdgeS001G029082P07LogY ^ 2)) = N3.frac (933470078308131521092648306206652987931809856752641309789347908637698357435989639059303106565543910932907999390712971582915446344961) (1001004921298673213080237533088303525565613456577909196134860215149270247500503827042335155872886335578292530097692924818217082079163730712890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1001004921298673213080237533088303525565613456577909196134860215149270247500503827042335155872886335578292530097692924818217082079163730712890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1001004921298673213080237533088303525565613456577909196134860215149270247500503827042335155872886335578292530097692924818217082079163730712890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (933470078308131521092648306206652987931809856752641309789347908637698357435989639059303106565543910932907999390712971582915446344961 : Int) * 1001004921298673213080237533088303525565613456577909196134860215149270247500503827042335155872886335578292530097692924818217082079163730712890625 = (933470078308131521092648306206652987931809856752641309789347908637698357435989639059303106565543910932907999390712971582915446344961 : Int) * 1001004921298673213080237533088303525565613456577909196134860215149270247500503827042335155872886335578292530097692924818217082079163730712890625 := rfl
  have hBridge19 : (q11EdgeS001G029082P07LogP5 * (q11EdgeS001G029082P07LogY ^ 2)) = q11EdgeS001G029082P07LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G029082P07LogY ^ 2) 5 q11EdgeS001G029082P07LogP5 q11EdgeS001G029082P07LogP6 q11EdgeS001G029082P07LogP5_exact hBridge19
def q11EdgeS001G029082P07LogPositive : QI := ⟨((33923296833 : Rat) / 68719476736), ((271386374665 : Rat) / 549755813888)⟩
theorem q11EdgeS001G029082P07LogPositive_exact : logPos q11EdgeS001G029082P07LogArgument q11EdgeS001G029082P07LogK = q11EdgeS001G029082P07LogPositive := by
  refine q11LogPos082_exact q11EdgeS001G029082P07LogArgument q11EdgeS001G029082P07LogK q11EdgeS001G029082P07LogDown q11EdgeS001G029082P07LogUp q11EdgeS001G029082P07LogY q11EdgeS001G029082P07LogH0 q11EdgeS001G029082P07LogP6 q11EdgeS001G029082P07LogPositive
    q11EdgeS001G029082P07LogDown_exact q11EdgeS001G029082P07LogUp_exact q11EdgeS001G029082P07LogY_exact q11EdgeS001G029082P07LogH0_exact q11EdgeS001G029082P07LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G029082P07LogDown = N3.frac (450327891007) (549755813888) := rfl
  have hBridge5 : q11EdgeS001G029082P07LogUp = N3.frac (900655782015) (1099511627776) := rfl
  have hBridge6 : q11EdgeS001G029082P07LogY = N3.frac (-99427922881) (1000083704895) := rfl
  have hBridge7 : q11EdgeS001G029082P07LogH0 = N3.frac (11045700278610645472510055477926013335312299387724047822715067850703663972475701605431005678798419488209872398132344294276) (11009211007446442119310371903194606288637577830208549242144317677953339125136204837729102536595334433172398520021591796875) := rfl
  have hBridge8 : q11EdgeS001G029082P07LogP6 = N3.frac (933470078308131521092648306206652987931809856752641309789347908637698357435989639059303106565543910932907999390712971582915446344961) (1001004921298673213080237533088303525565613456577909196134860215149270247500503827042335155872886335578292530097692924818217082079163730712890625) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (450327891007 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 450327891006 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS001G029082P07LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1000083704895 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1000083704894 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-99427922881 : Int) * 1 < (0 : Int) * 1000083704895 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 99427922880 rfl
  have hBridge16 : q11EdgeS001G029082P07LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS001G029082P07LogY) = N3.frac (99427922881) (1000083704895) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-99427922881) (1000083704895))
  have hInt18 : (1000083704895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (11009211007446442119310371903194606288637577830208549242144317677953339125136204837729102536595334433172398520021591796875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11010132532297853267966092355347174143321534578353881176586733697639418853202573755615743143161604379298617100156608359614090283203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-99427922881 : Int) * (11045700278610645472510055477926013335312299387724047822715067850703663972475701605431005678798419488209872398132344294276 : Int) * (11010132532297853267966092355347174143321534578353881176586733697639418853202573755615743143161604379298617100156608359614090283203125 : Int) = (-1098251035468339471866361601556259251727208897573410145026069726296446323039452165871161923397842309618418681544353256923014497729156 : Int) * 1000083704895 * 11009211007446442119310371903194606288637577830208549242144317677953339125136204837729102536595334433172398520021591796875 := rfl
  have hBridge22 : (q11EdgeS001G029082P07LogY * q11EdgeS001G029082P07LogH0) = N3.frac (-1098251035468339471866361601556259251727208897573410145026069726296446323039452165871161923397842309618418681544353256923014497729156) (11010132532297853267966092355347174143321534578353881176586733697639418853202573755615743143161604379298617100156608359614090283203125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (11010132532297853267966092355347174143321534578353881176586733697639418853202573755615743143161604379298617100156608359614090283203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (11010132532297853267966092355347174143321534578353881176586733697639418853202573755615743143161604379298617100156608359614090283203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-1098251035468339471866361601556259251727208897573410145026069726296446323039452165871161923397842309618418681544353256923014497729156 : Int) * (11010132532297853267966092355347174143321534578353881176586733697639418853202573755615743143161604379298617100156608359614090283203125 : Int) = (-2196502070936678943732723203112518503454417795146820290052139452592892646078904331742323846795684619236837363088706513846028995458312 : Int) * 1 * 11010132532297853267966092355347174143321534578353881176586733697639418853202573755615743143161604379298617100156608359614090283203125 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS001G029082P07LogY * q11EdgeS001G029082P07LogH0)) = N3.frac (-2196502070936678943732723203112518503454417795146820290052139452592892646078904331742323846795684619236837363088706513846028995458312) (11010132532297853267966092355347174143321534578353881176586733697639418853202573755615743143161604379298617100156608359614090283203125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1000083704895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1001004921298673213080237533088303525565613456577909196134860215149270247500503827042335155872886335578292530097692924818217082079163730712890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1001088710310505001785177726997585741037949056067902637083442218029418994575897480727624832697663484162359045838204036544231233834106373494657755784912109375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (99427922881 : Int) * (933470078308131521092648306206652987931809856752641309789347908637698357435989639059303106565543910932907999390712971582915446344961 : Int) * (1001088710310505001785177726997585741037949056067902637083442218029418994575897480727624832697663484162359045838204036544231233834106373494657755784912109375 : Int) = (92812990957741931834405060645570366933212214123957277242790114215307706052485950726303414665202624748056309328487804326152461496330475630952641 : Int) * 1000083704895 * 1001004921298673213080237533088303525565613456577909196134860215149270247500503827042335155872886335578292530097692924818217082079163730712890625 := rfl
  have hBridge32 : ((-q11EdgeS001G029082P07LogY) * q11EdgeS001G029082P07LogP6) = N3.frac (92812990957741931834405060645570366933212214123957277242790114215307706052485950726303414665202624748056309328487804326152461496330475630952641) (1001088710310505001785177726997585741037949056067902637083442218029418994575897480727624832697663484162359045838204036544231233834106373494657755784912109375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1000083704895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1000083704895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (1000167416796509446961025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-99427922881 : Int) * (-99427922881 : Int) * (1000167416796509446961025 : Int) = (9885911848430083340161 : Int) * 1000083704895 * 1000083704895 := rfl
  have hBridge37 : (q11EdgeS001G029082P07LogY * q11EdgeS001G029082P07LogY) = N3.frac (9885911848430083340161) (1000167416796509446961025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS001G029082P07LogY ^ 2) = (q11EdgeS001G029082P07LogY * q11EdgeS001G029082P07LogY) := pow_two q11EdgeS001G029082P07LogY
  have hBridge39 : (q11EdgeS001G029082P07LogY ^ 2) = N3.frac (9885911848430083340161) (1000167416796509446961025) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1000167416796509446961025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1000167416796509446961025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 1000167416796509446961025 - (9885911848430083340161 : Int) * 1) * (1000167416796509446961025 : Int) = (990281504948079363620864 : Int) * 1 * 1000167416796509446961025 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS001G029082P07LogY ^ 2)) = N3.frac (990281504948079363620864) (1000167416796509446961025) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (1001088710310505001785177726997585741037949056067902637083442218029418994575897480727624832697663484162359045838204036544231233834106373494657755784912109375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (1000167416796509446961025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (991193692160156923161372503249948870001598117054627857303182066497908184796760055987979395358837734902882313080230399122168658757928245146104627200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (990281504948079363620864 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (92812990957741931834405060645570366933212214123957277242790114215307706052485950726303414665202624748056309328487804326152461496330475630952641 : Int) * 1000167416796509446961025 * (991193692160156923161372503249948870001598117054627857303182066497908184796760055987979395358837734902882313080230399122168658757928245146104627200000000000 : Int) = (92812990957741931834405060645570366933212214123957277242790114215307706052485950726303414665202624748056309328487804326152461496330475630952641 : Int) * 1001088710310505001785177726997585741037949056067902637083442218029418994575897480727624832697663484162359045838204036544231233834106373494657755784912109375 * (990281504948079363620864 : Int) := rfl
  have hBridge50 : (((-q11EdgeS001G029082P07LogY) * q11EdgeS001G029082P07LogP6) / ((1 : Rat) - (q11EdgeS001G029082P07LogY ^ 2))) = N3.frac (92812990957741931834405060645570366933212214123957277242790114215307706052485950726303414665202624748056309328487804326152461496330475630952641) (991193692160156923161372503249948870001598117054627857303182066497908184796760055987979395358837734902882313080230399122168658757928245146104627200000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (991193692160156923161372503249948870001598117054627857303182066497908184796760055987979395358837734902882313080230399122168658757928245146104627200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (495596846080078461580686251624974435000799058527313928651591033248954092398380027993989697679418867451441156540115199561084329378964122573052313600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (92812990957741931834405060645570366933212214123957277242790114215307706052485950726303414665202624748056309328487804326152461496330475630952641 : Int) * (495596846080078461580686251624974435000799058527313928651591033248954092398380027993989697679418867451441156540115199561084329378964122573052313600000000000 : Int) = (92812990957741931834405060645570366933212214123957277242790114215307706052485950726303414665202624748056309328487804326152461496330475630952641 : Int) * 1 * 991193692160156923161372503249948870001598117054627857303182066497908184796760055987979395358837734902882313080230399122168658757928245146104627200000000000 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS001G029082P07LogY) * q11EdgeS001G029082P07LogP6) / ((1 : Rat) - (q11EdgeS001G029082P07LogY ^ 2)))) = N3.frac (92812990957741931834405060645570366933212214123957277242790114215307706052485950726303414665202624748056309328487804326152461496330475630952641) (495596846080078461580686251624974435000799058527313928651591033248954092398380027993989697679418867451441156540115199561084329378964122573052313600000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge61 : (q11EdgeS001G029082P07LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS001G029082P07LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge62 : (q11EdgeS001G029082P07LogK : Rat) = N3.frac (1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS001G029082P07LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((900655782015 : Int) * 549755813888 - (450327891007 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge71 : (q11EdgeS001G029082P07LogUp - q11EdgeS001G029082P07LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (900655782014 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (450327891007 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 549755813888 * (900655782014 : Int) = (1 : Int) * 1099511627776 * (450327891007 : Int) := rfl
  have hBridge77 : ((q11EdgeS001G029082P07LogUp - q11EdgeS001G029082P07LogDown) / q11EdgeS001G029082P07LogDown) = N3.frac (1) (900655782014) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (11010132532297853267966092355347174143321534578353881176586733697639418853202573755615743143161604379298617100156608359614090283203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (495596846080078461580686251624974435000799058527313928651591033248954092398380027993989697679418867451441156540115199561084329378964122573052313600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (1090313061376172615477509753574943757001757928760090643033500273147699003276436061586777334894721508393170544388253439034385524633721069660715089920000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-2196502070936678943732723203112518503454417795146820290052139452592892646078904331742323846795684619236837363088706513846028995458312 : Int) * 495596846080078461580686251624974435000799058527313928651591033248954092398380027993989697679418867451441156540115199561084329378964122573052313600000000000 - (92812990957741931834405060645570366933212214123957277242790114215307706052485950726303414665202624748056309328487804326152461496330475630952641 : Int) * 11010132532297853267966092355347174143321534578353881176586733697639418853202573755615743143161604379298617100156608359614090283203125) * (1090313061376172615477509753574943757001757928760090643033500273147699003276436061586777334894721508393170544388253439034385524633721069660715089920000000000 : Int) = (-217515537643078928457139927817398250854678221655291617724866147766491085334666372115956385676721075240278551163924985952086952648304226192031455071536637967 : Int) * 11010132532297853267966092355347174143321534578353881176586733697639418853202573755615743143161604379298617100156608359614090283203125 * 495596846080078461580686251624974435000799058527313928651591033248954092398380027993989697679418867451441156540115199561084329378964122573052313600000000000 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS001G029082P07LogY * q11EdgeS001G029082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS001G029082P07LogY) * q11EdgeS001G029082P07LogP6) / ((1 : Rat) - (q11EdgeS001G029082P07LogY ^ 2))))) = N3.frac (-217515537643078928457139927817398250854678221655291617724866147766491085334666372115956385676721075240278551163924985952086952648304226192031455071536637967) (1090313061376172615477509753574943757001757928760090643033500273147699003276436061586777334894721508393170544388253439034385524633721069660715089920000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS001G029082P07LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (1090313061376172615477509753574943757001757928760090643033500273147699003276436061586777334894721508393170544388253439034385524633721069660715089920000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (53237942450008428490112780936276550634851461365238800929370130524789990394357229569666862055406323652010280487707687452850855695005911604527104000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-217515537643078928457139927817398250854678221655291617724866147766491085334666372115956385676721075240278551163924985952086952648304226192031455071536637967 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 1090313061376172615477509753574943757001757928760090643033500273147699003276436061586777334894721508393170544388253439034385524633721069660715089920000000000) * (53237942450008428490112780936276550634851461365238800929370130524789990394357229569666862055406323652010280487707687452850855695005911604527104000000000000000000000 : Int) = (26280853846557506038476454995133071051750627227545308187045566912569629307590252898165582841000763572817451614995925459327646566635908908367753234042925286510516493 : Int) * 1090313061376172615477509753574943757001757928760090643033500273147699003276436061586777334894721508393170544388253439034385524633721069660715089920000000000 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS001G029082P07LogY * q11EdgeS001G029082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS001G029082P07LogY) * q11EdgeS001G029082P07LogP6) / ((1 : Rat) - (q11EdgeS001G029082P07LogY ^ 2))))) + ((q11EdgeS001G029082P07LogK : Rat) * L2.lo)) = N3.frac (26280853846557506038476454995133071051750627227545308187045566912569629307590252898165582841000763572817451614995925459327646566635908908367753234042925286510516493) (53237942450008428490112780936276550634851461365238800929370130524789990394357229569666862055406323652010280487707687452850855695005911604527104000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (11010132532297853267966092355347174143321534578353881176586733697639418853202573755615743143161604379298617100156608359614090283203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (495596846080078461580686251624974435000799058527313928651591033248954092398380027993989697679418867451441156540115199561084329378964122573052313600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (1817188435626954359129182922624906261669596547933484405055833788579498338794060102644628891491202513988617573980422398390642541056201782767858483200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-2196502070936678943732723203112518503454417795146820290052139452592892646078904331742323846795684619236837363088706513846028995458312 : Int) * 495596846080078461580686251624974435000799058527313928651591033248954092398380027993989697679418867451441156540115199561084329378964122573052313600000000000 + (92812990957741931834405060645570366933212214123957277242790114215307706052485950726303414665202624748056309328487804326152461496330475630952641 : Int) * 11010132532297853267966092355347174143321534578353881176586733697639418853202573755615743143161604379298617100156608359614090283203125) * (1817188435626954359129182922624906261669596547933484405055833788579498338794060102644628891491202513988617573980422398390642541056201782767858483200000000000 : Int) = (-362525896071117585494876438862211447646396186734642473304534559577704681386865030348875745822542233692919432691722563651736010515448592269079334964600743911 : Int) * 11010132532297853267966092355347174143321534578353881176586733697639418853202573755615743143161604379298617100156608359614090283203125 * 495596846080078461580686251624974435000799058527313928651591033248954092398380027993989697679418867451441156540115199561084329378964122573052313600000000000 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS001G029082P07LogY * q11EdgeS001G029082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS001G029082P07LogY) * q11EdgeS001G029082P07LogP6) / ((1 : Rat) - (q11EdgeS001G029082P07LogY ^ 2))))) = N3.frac (-362525896071117585494876438862211447646396186734642473304534559577704681386865030348875745822542233692919432691722563651736010515448592269079334964600743911) (1817188435626954359129182922624906261669596547933484405055833788579498338794060102644628891491202513988617573980422398390642541056201782767858483200000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (1817188435626954359129182922624906261669596547933484405055833788579498338794060102644628891491202513988617573980422398390642541056201782767858483200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (900655782014 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (1817188435626954359129182922624906261669596547933484405055833788579498338794060102644628891491202513988617573980422398390642541056201782767858483200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-362525896071117585494876438862211447646396186734642473304534559577704681386865030348875745822542233692919432691722563651736010515448592269079334964600743911 : Int) * 900655782014 + (1 : Int) * 1817188435626954359129182922624906261669596547933484405055833788579498338794060102644628891491202513988617573980422398390642541056201782767858483200000000000) * (1817188435626954359129182922624906261669596547933484405055833788579498338794060102644628891491202513988617573980422398390642541056201782767858483200000000000 : Int) = (-362525896069099957371107054605489481092662566524654940170601201959865320442275272210211174979090606465501178319371504884239520301781489338000986164600743911 : Int) * 1817188435626954359129182922624906261669596547933484405055833788579498338794060102644628891491202513988617573980422398390642541056201782767858483200000000000 * 900655782014 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS001G029082P07LogY * q11EdgeS001G029082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS001G029082P07LogY) * q11EdgeS001G029082P07LogP6) / ((1 : Rat) - (q11EdgeS001G029082P07LogY ^ 2))))) + ((q11EdgeS001G029082P07LogUp - q11EdgeS001G029082P07LogDown) / q11EdgeS001G029082P07LogDown)) = N3.frac (-362525896069099957371107054605489481092662566524654940170601201959865320442275272210211174979090606465501178319371504884239520301781489338000986164600743911) (1817188435626954359129182922624906261669596547933484405055833788579498338794060102644628891491202513988617573980422398390642541056201782767858483200000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS001G029082P07LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (1817188435626954359129182922624906261669596547933484405055833788579498338794060102644628891491202513988617573980422398390642541056201782767858483200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (17745980816669476163370926978758850211617153788412933643123376841596663464785743189888954018468774550670093495902562484283618565001970534842368000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-362525896069099957371107054605489481092662566524654940170601201959865320442275272210211174979090606465501178319371504884239520301781489338000986164600743911 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 1817188435626954359129182922624906261669596547933484405055833788579498338794060102644628891491202513988617573980422398390642541056201782767858483200000000000) * (17745980816669476163370926978758850211617153788412933643123376841596663464785743189888954018468774550670093495902562484283618565001970534842368000000000000000000000 : Int) = (8760284615545518842831442161715592935455908807197290186363938718892545441598032038043758402933573981019954924842339810171982628520947273301380780120589559859962449 : Int) * 1817188435626954359129182922624906261669596547933484405055833788579498338794060102644628891491202513988617573980422398390642541056201782767858483200000000000 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS001G029082P07LogY * q11EdgeS001G029082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS001G029082P07LogY) * q11EdgeS001G029082P07LogP6) / ((1 : Rat) - (q11EdgeS001G029082P07LogY ^ 2))))) + ((q11EdgeS001G029082P07LogUp - q11EdgeS001G029082P07LogDown) / q11EdgeS001G029082P07LogDown)) + ((q11EdgeS001G029082P07LogK : Rat) * L2.hi)) = N3.frac (8760284615545518842831442161715592935455908807197290186363938718892545441598032038043758402933573981019954924842339810171982628520947273301380780120589559859962449) (17745980816669476163370926978758850211617153788412933643123376841596663464785743189888954018468774550670093495902562484283618565001970534842368000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (53237942450008428490112780936276550634851461365238800929370130524789990394357229569666862055406323652010280487707687452850855695005911604527104000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (542772749328 : Int) * 53237942450008428490112780936276550634851461365238800929370130524789990394357229569666862055406323652010280487707687452850855695005911604527104000000000000000000000 ≤ (26280853846557506038476454995133071051750627227545308187045566912569629307590252898165582841000763572817451614995925459327646566635908908367753234042925286510516493 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 14679470004998345174159750425464977278091399833743464061681248769490325192200523021112794048828257270755826208112841885320975370571496216638967227929164160924909568 rfl
  have hInt115 : (26280853846557506038476454995133071051750627227545308187045566912569629307590252898165582841000763572817451614995925459327646566635908908367753234042925286510516493 : Int) * 1099511627776 < ((542772749328 : Int)+1) * 53237942450008428490112780936276550634851461365238800929370130524789990394357229569666862055406323652010280487707687452850855695005911604527104000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 38558472445010083315953030510811573356760061531495336867688881755299665202156706548554068006578066381254454279594845567529880324434415387888136772070835839075090431 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS001G029082P07LogY * q11EdgeS001G029082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS001G029082P07LogY) * q11EdgeS001G029082P07LogP6) / ((1 : Rat) - (q11EdgeS001G029082P07LogY ^ 2))))) + ((q11EdgeS001G029082P07LogK : Rat) * L2.lo))) = N3.frac (542772749328) 1099511627776 := root129_rdn_cert (542772749328 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (17745980816669476163370926978758850211617153788412933643123376841596663464785743189888954018468774550670093495902562484283618565001970534842368000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((542772749330 : Int)-1) * 17745980816669476163370926978758850211617153788412933643123376841596663464785743189888954018468774550670093495902562484283618565001970534842368000000000000000000000 < (8760284615545518842831442161715592935455908807197290186363938718892545441598032038043758402933573981019954924842339810171982628520947273301380780120589559859962449 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 16119486837010079333267103773796380364211140164729296492305163628576141729125473514012615867897902123033948955891460871396614282029259986019096534418702910225383423 rfl
  have hInt119 : (8760284615545518842831442161715592935455908807197290186363938718892545441598032038043758402933573981019954924842339810171982628520947273301380780120589559859962449 : Int) * 1099511627776 ≤ (542772749330 : Int) * 17745980816669476163370926978758850211617153788412933643123376841596663464785743189888954018468774550670093495902562484283618565001970534842368000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1626493979659396830103823204962469847406013623683637150818213213020521735660269675876338150570872427636144540011101612887004282972710548823271465581297089774616576 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS001G029082P07LogY * q11EdgeS001G029082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS001G029082P07LogY) * q11EdgeS001G029082P07LogP6) / ((1 : Rat) - (q11EdgeS001G029082P07LogY ^ 2))))) + ((q11EdgeS001G029082P07LogUp - q11EdgeS001G029082P07LogDown) / q11EdgeS001G029082P07LogDown)) + ((q11EdgeS001G029082P07LogK : Rat) * L2.hi))) = N3.frac (542772749330) 1099511627776 := root129_rup_cert (542772749330 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS001G029082P07LogPositive.lo = N3.frac (33923296833) (68719476736) := rfl
  have hBridge122 : q11EdgeS001G029082P07LogPositive.hi = N3.frac (271386374665) (549755813888) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (542772749328 : Int) * 68719476736 = (33923296833 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS001G029082P07LogY * q11EdgeS001G029082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS001G029082P07LogY) * q11EdgeS001G029082P07LogP6) / ((1 : Rat) - (q11EdgeS001G029082P07LogY ^ 2))))) + ((q11EdgeS001G029082P07LogK : Rat) * L2.lo))) = q11EdgeS001G029082P07LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (542772749330 : Int) * 549755813888 = (271386374665 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS001G029082P07LogY * q11EdgeS001G029082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS001G029082P07LogY) * q11EdgeS001G029082P07LogP6) / ((1 : Rat) - (q11EdgeS001G029082P07LogY ^ 2))))) + ((q11EdgeS001G029082P07LogUp - q11EdgeS001G029082P07LogDown) / q11EdgeS001G029082P07LogDown)) + ((q11EdgeS001G029082P07LogK : Rat) * L2.hi))) = q11EdgeS001G029082P07LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS001G029082P07LogValue : QI := ⟨((33923296833 : Rat) / 68719476736), ((271386374665 : Rat) / 549755813888)⟩
theorem q11EdgeS001G029082P07LogValue_exact : logI q11EdgeS001G029082P07LogArgument = q11EdgeS001G029082P07LogValue := by
  refine q11LogI082_exact q11EdgeS001G029082P07LogArgument q11EdgeS001G029082P07LogK q11EdgeS001G029082P07LogPositive q11EdgeS001G029082P07LogValue q11EdgeS001G029082P07LogK_exact q11EdgeS001G029082P07LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G029082P07LogArgument = N3.frac (4022521167330653954925877854480039289) (2455326932206378535925648957469140625) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (2455326932206378535925648957469140625 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2455326932206378535925648957469140624 rfl
  have hInt7 : (0 : Int) * 2455326932206378535925648957469140625 < (4022521167330653954925877854480039289 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4022521167330653954925877854480039288 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS001G029082P07LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G029082P07LogPositive.lo = N3.frac (33923296833) (68719476736) := rfl
  have hBridge10 : q11EdgeS001G029082P07LogPositive.hi = N3.frac (271386374665) (549755813888) := rfl
  have hBridge11 : q11EdgeS001G029082P07LogValue.lo = N3.frac (33923296833) (68719476736) := rfl
  have hBridge12 : q11EdgeS001G029082P07LogValue.hi = N3.frac (271386374665) (549755813888) := rfl
  have hInt13 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (33923296833 : Int) * 68719476736 = (33923296833 : Int) * 68719476736 := rfl
  have hBridge16 : q11EdgeS001G029082P07LogPositive.lo = q11EdgeS001G029082P07LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (271386374665 : Int) * 549755813888 = (271386374665 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS001G029082P07LogPositive.hi = q11EdgeS001G029082P07LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS001G029082P07AtanMagnitude : Rat := ((1996515045201241483 : Rat) / 190915797187500000)
def q11EdgeS001G029082P07AtanReduced : Rat := ((190915797187500000 : Rat) / 1996515045201241483)
def q11EdgeS001G029082P07AtanRatio : Rat := ((190915797187500000 : Rat) / 1996515045201241483)
def q11EdgeS001G029082P07AtanDown : Rat := ((52570137009 : Rat) / 549755813888)
def q11EdgeS001G029082P07AtanUp : Rat := ((105140274019 : Rat) / 1099511627776)
def q11EdgeS001G029082P07AtanIndex : Nat := 0
theorem q11EdgeS001G029082P07AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS001G029082P07AtanArgument = q11EdgeS001G029082P07AtanMagnitude := by
  have hBridge1 : q11EdgeS001G029082P07AtanArgument = N3.frac (1996515045201241483) (190915797187500000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (190915797187500000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 190915797187499999 rfl
  have hInt5 : (0 : Int) * 190915797187500000 ≤ (1996515045201241483 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1996515045201241483 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS001G029082P07AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS001G029082P07AtanMagnitude = N3.frac (1996515045201241483) (190915797187500000) := rfl
  have hInt8 : (190915797187500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (190915797187500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1996515045201241483 : Int) * 190915797187500000 = (1996515045201241483 : Int) * 190915797187500000 := rfl
  have hBridge11 : q11EdgeS001G029082P07AtanArgument = q11EdgeS001G029082P07AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS001G029082P07AtanReduced_exact : q11AtanPArg082 q11EdgeS001G029082P07AtanMagnitude = q11EdgeS001G029082P07AtanReduced := by
  have hBridge1 : q11EdgeS001G029082P07AtanMagnitude = N3.frac (1996515045201241483) (190915797187500000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (190915797187500000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 190915797187499999 rfl
  have hInt5 : (1 : Int) * 190915797187500000 < (1996515045201241483 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1805599248013741482 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS001G029082P07AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (190915797187500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (1996515045201241483 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1996515045201241483 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 190915797187500000 * (1996515045201241483 : Int) = (190915797187500000 : Int) * 1 * (1996515045201241483 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS001G029082P07AtanMagnitude) = N3.frac (190915797187500000) (1996515045201241483) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS001G029082P07AtanReduced = N3.frac (190915797187500000) (1996515045201241483) := rfl
  have hInt14 : (1996515045201241483 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1996515045201241483 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (190915797187500000 : Int) * 1996515045201241483 = (190915797187500000 : Int) * 1996515045201241483 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS001G029082P07AtanMagnitude) = q11EdgeS001G029082P07AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS001G029082P07AtanIndex_exact : atIdx q11EdgeS001G029082P07AtanReduced = q11EdgeS001G029082P07AtanIndex := by
  have hBridge1 : q11EdgeS001G029082P07AtanReduced = N3.frac (190915797187500000) (1996515045201241483) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (1996515045201241483 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1996515045201241482 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (190915797187500000 : Int) * 8 < (1 : Int) * 1996515045201241483 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 469188667701241482 rfl
  have hBridge13 : q11EdgeS001G029082P07AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS001G029082P07AtanIndex]
theorem q11EdgeS001G029082P07AtanRatio_exact : (q11EdgeS001G029082P07AtanReduced - (q11EdgeS001G029082P07AtanIndex : Rat) / 4) / (1 + q11EdgeS001G029082P07AtanReduced * ((q11EdgeS001G029082P07AtanIndex : Rat) / 4)) = q11EdgeS001G029082P07AtanRatio := by
  have hBridge1 : q11EdgeS001G029082P07AtanReduced = N3.frac (190915797187500000) (1996515045201241483) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS001G029082P07AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS001G029082P07AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS001G029082P07AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS001G029082P07AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (1996515045201241483 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1996515045201241483 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((190915797187500000 : Int) * 1 - (0 : Int) * 1996515045201241483) * (1996515045201241483 : Int) = (190915797187500000 : Int) * 1996515045201241483 * 1 := rfl
  have hBridge16 : (q11EdgeS001G029082P07AtanReduced - ((q11EdgeS001G029082P07AtanIndex : Rat) / (4 : Rat))) = N3.frac (190915797187500000) (1996515045201241483) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (1996515045201241483 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (190915797187500000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1996515045201241483 * 1 := rfl
  have hBridge22 : (q11EdgeS001G029082P07AtanReduced * ((q11EdgeS001G029082P07AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS001G029082P07AtanReduced * ((q11EdgeS001G029082P07AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1996515045201241483 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1996515045201241483 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (190915797187500000 : Int) * 1 * (1996515045201241483 : Int) = (190915797187500000 : Int) * 1996515045201241483 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS001G029082P07AtanReduced - ((q11EdgeS001G029082P07AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G029082P07AtanReduced * ((q11EdgeS001G029082P07AtanIndex : Rat) / (4 : Rat))))) = N3.frac (190915797187500000) (1996515045201241483) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS001G029082P07AtanRatio = N3.frac (190915797187500000) (1996515045201241483) := rfl
  have hInt35 : (1996515045201241483 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (1996515045201241483 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (190915797187500000 : Int) * 1996515045201241483 = (190915797187500000 : Int) * 1996515045201241483 := rfl
  have hBridge38 : ((q11EdgeS001G029082P07AtanReduced - ((q11EdgeS001G029082P07AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G029082P07AtanReduced * ((q11EdgeS001G029082P07AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS001G029082P07AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS001G029082P07AtanDown_exact : rdn q11EdgeS001G029082P07AtanRatio = q11EdgeS001G029082P07AtanDown := by
  have hBridge1 : q11EdgeS001G029082P07AtanRatio = N3.frac (190915797187500000) (1996515045201241483) := rfl
  have hInt2 : 0 < (1996515045201241483 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (105140274018 : Int) * 1996515045201241483 ≤ (190915797187500000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 262622203591311306 rfl
  have hInt4 : (190915797187500000 : Int) * 1099511627776 < ((105140274018 : Int)+1) * 1996515045201241483 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1733892841609930176 rfl
  have hBridge5 : (rdn q11EdgeS001G029082P07AtanRatio) = N3.frac (105140274018) 1099511627776 := root129_rdn_cert (105140274018 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G029082P07AtanDown = N3.frac (52570137009) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (105140274018 : Int) * 549755813888 = (52570137009 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS001G029082P07AtanRatio) = q11EdgeS001G029082P07AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS001G029082P07AtanUp_exact : rup q11EdgeS001G029082P07AtanRatio = q11EdgeS001G029082P07AtanUp := by
  have hBridge1 : q11EdgeS001G029082P07AtanRatio = N3.frac (190915797187500000) (1996515045201241483) := rfl
  have hInt2 : 0 < (1996515045201241483 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((105140274019 : Int)-1) * 1996515045201241483 < (190915797187500000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 262622203591311305 rfl
  have hInt4 : (190915797187500000 : Int) * 1099511627776 ≤ (105140274019 : Int) * 1996515045201241483 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1733892841609930177 rfl
  have hBridge5 : (rup q11EdgeS001G029082P07AtanRatio) = N3.frac (105140274019) 1099511627776 := root129_rup_cert (105140274019 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G029082P07AtanUp = N3.frac (105140274019) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (105140274019 : Int) * 1099511627776 = (105140274019 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS001G029082P07AtanRatio) = q11EdgeS001G029082P07AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS001G029082P07AtanH0 : Rat := ((967922349130318991433564782497819274487428217673063856758691988558125863379758851414144567232100549462688745180051825213 : Rat) / (385 * 2 ^ 390))
def q11EdgeS001G029082P07AtanH1 : Rat := ((3194814361763036121297165881743115589471617447629796540335628512582540870193705241677838575937001 : Rat) / (1155 * 2 ^ 312))
def q11EdgeS001G029082P07AtanH2 : Rat := ((2111951701017199129054170088848792863138665315100146523980064637039679613 : Rat) / (385 * 2 ^ 234))
def q11EdgeS001G029082P07AtanH3 : Rat := ((997689788070939489434841969857502678808456956231 : Rat) / (77 * 2 ^ 156))
def q11EdgeS001G029082P07AtanH4 : Rat := ((3299673430193924947247255 : Rat) / (99 * 2 ^ 78))
def q11EdgeS001G029082P07AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G029082P07AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G029082P07AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G029082P07AtanP1 : Rat := ((2763619305145031466081 : Rat) / (1 * 2 ^ 78))
def q11EdgeS001G029082P07AtanP2 : Rat := ((7637591663770306544008842713563604253498561 : Rat) / (1 * 2 ^ 156))
def q11EdgeS001G029082P07AtanP3 : Rat := ((21107395766810379367115301384025352866125000838247488875253809441 : Rat) / (1 * 2 ^ 234))
def q11EdgeS001G029082P07AtanP4 : Rat := ((58332806422493679246545931586526208869753498179169406816402551796233656209208429070721 : Rat) / (1 * 2 ^ 312))
def q11EdgeS001G029082P07AtanP5 : Rat := ((161209669952491610642305622098815428634212820537546097361211985880779735475778840482624193189534567061714401 : Rat) / (1 * 2 ^ 390))
def q11EdgeS001G029082P07AtanP6 : Rat := ((445522156056764722801263258852627542660420288184305184832781459383926845148974720583783308659160473841009018767099356982340732481 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS001G029082P07AtanH6_exact : hsum (-q11EdgeS001G029082P07AtanDown ^ 2) 6 0 = q11EdgeS001G029082P07AtanH6 := by
  have hBridge1 : q11EdgeS001G029082P07AtanDown = N3.frac (52570137009) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (52570137009 : Int) * (52570137009 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2763619305145031466081 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G029082P07AtanDown * q11EdgeS001G029082P07AtanDown) = N3.frac (2763619305145031466081) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G029082P07AtanDown ^ 2) = (q11EdgeS001G029082P07AtanDown * q11EdgeS001G029082P07AtanDown) := pow_two q11EdgeS001G029082P07AtanDown
  have hBridge8 : (q11EdgeS001G029082P07AtanDown ^ 2) = N3.frac (2763619305145031466081) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G029082P07AtanDown ^ 2)) = N3.frac (-2763619305145031466081) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2763619305145031466081) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G029082P07AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS001G029082P07AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS001G029082P07AtanH5_exact : hsum (-q11EdgeS001G029082P07AtanDown ^ 2) 5 1 = q11EdgeS001G029082P07AtanH5 := by
  have hBridge1 : q11EdgeS001G029082P07AtanDown = N3.frac (52570137009) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (52570137009 : Int) * (52570137009 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2763619305145031466081 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G029082P07AtanDown * q11EdgeS001G029082P07AtanDown) = N3.frac (2763619305145031466081) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G029082P07AtanDown ^ 2) = (q11EdgeS001G029082P07AtanDown * q11EdgeS001G029082P07AtanDown) := pow_two q11EdgeS001G029082P07AtanDown
  have hBridge8 : (q11EdgeS001G029082P07AtanDown ^ 2) = N3.frac (2763619305145031466081) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G029082P07AtanDown ^ 2)) = N3.frac (-2763619305145031466081) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2763619305145031466081) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G029082P07AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G029082P07AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-2763619305145031466081 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS001G029082P07AtanDown ^ 2)) * q11EdgeS001G029082P07AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G029082P07AtanDown ^ 2)) * q11EdgeS001G029082P07AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G029082P07AtanDown ^ 2)) * q11EdgeS001G029082P07AtanH6)) = q11EdgeS001G029082P07AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G029082P07AtanDown ^ 2) 5 0 q11EdgeS001G029082P07AtanH6 q11EdgeS001G029082P07AtanH5 q11EdgeS001G029082P07AtanH6_exact hBridge33
private theorem root158SharedFracBridge_2ee702f15c5aa558 : q11EdgeS001G029082P07AtanH4 = N3.frac (3299673430193924947247255) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS001G029082P07AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G029082P07AtanH4_exact : hsum (-q11EdgeS001G029082P07AtanDown ^ 2) 4 2 = q11EdgeS001G029082P07AtanH4 := by
  have hBridge1 : q11EdgeS001G029082P07AtanDown = N3.frac (52570137009) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (52570137009 : Int) * (52570137009 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2763619305145031466081 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G029082P07AtanDown * q11EdgeS001G029082P07AtanDown) = N3.frac (2763619305145031466081) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G029082P07AtanDown ^ 2) = (q11EdgeS001G029082P07AtanDown * q11EdgeS001G029082P07AtanDown) := pow_two q11EdgeS001G029082P07AtanDown
  have hBridge8 : (q11EdgeS001G029082P07AtanDown ^ 2) = N3.frac (2763619305145031466081) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G029082P07AtanDown ^ 2)) = N3.frac (-2763619305145031466081) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2763619305145031466081) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G029082P07AtanH4 = N3.frac (3299673430193924947247255) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_2ee702f15c5aa558
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G029082P07AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-2763619305145031466081 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-2763619305145031466081 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS001G029082P07AtanDown ^ 2)) * q11EdgeS001G029082P07AtanH5) = N3.frac (-2763619305145031466081) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-2763619305145031466081 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3299673430193924947247255 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G029082P07AtanDown ^ 2)) * q11EdgeS001G029082P07AtanH5)) = N3.frac (3299673430193924947247255) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3299673430193924947247255 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3299673430193924947247255 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G029082P07AtanDown ^ 2)) * q11EdgeS001G029082P07AtanH5)) = q11EdgeS001G029082P07AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G029082P07AtanDown ^ 2) 4 1 q11EdgeS001G029082P07AtanH5 q11EdgeS001G029082P07AtanH4 q11EdgeS001G029082P07AtanH5_exact hBridge33
private theorem root158SharedFracBridge_5b407cd8ce4ad0b9 : q11EdgeS001G029082P07AtanH3 = N3.frac (997689788070939489434841969857502678808456956231) (((77 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS001G029082P07AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G029082P07AtanH3_exact : hsum (-q11EdgeS001G029082P07AtanDown ^ 2) 3 3 = q11EdgeS001G029082P07AtanH3 := by
  have hBridge1 : q11EdgeS001G029082P07AtanDown = N3.frac (52570137009) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (52570137009 : Int) * (52570137009 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2763619305145031466081 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G029082P07AtanDown * q11EdgeS001G029082P07AtanDown) = N3.frac (2763619305145031466081) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G029082P07AtanDown ^ 2) = (q11EdgeS001G029082P07AtanDown * q11EdgeS001G029082P07AtanDown) := pow_two q11EdgeS001G029082P07AtanDown
  have hBridge8 : (q11EdgeS001G029082P07AtanDown ^ 2) = N3.frac (2763619305145031466081) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G029082P07AtanDown ^ 2)) = N3.frac (-2763619305145031466081) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2763619305145031466081) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G029082P07AtanH3 = N3.frac (997689788070939489434841969857502678808456956231) (((77 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_5b407cd8ce4ad0b9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G029082P07AtanH4 = N3.frac (3299673430193924947247255) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_2ee702f15c5aa558
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-2763619305145031466081 : Int) * (3299673430193924947247255 : Int) * (((11 * 2 ^ 156 : Nat) : Int) : Int) = (-1013226799150895261455907519277413886428095295 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G029082P07AtanDown ^ 2)) * q11EdgeS001G029082P07AtanH4) = N3.frac (-1013226799150895261455907519277413886428095295) (((11 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 156 : Nat) : Int) + (-1013226799150895261455907519277413886428095295 : Int) * 7) * (((77 * 2 ^ 156 : Nat) : Int) : Int) = (997689788070939489434841969857502678808456956231 : Int) * 7 * ((11 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G029082P07AtanDown ^ 2)) * q11EdgeS001G029082P07AtanH4)) = N3.frac (997689788070939489434841969857502678808456956231) (((77 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (997689788070939489434841969857502678808456956231 : Int) * ((77 * 2 ^ 156 : Nat) : Int) = (997689788070939489434841969857502678808456956231 : Int) * ((77 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G029082P07AtanDown ^ 2)) * q11EdgeS001G029082P07AtanH4)) = q11EdgeS001G029082P07AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G029082P07AtanDown ^ 2) 3 2 q11EdgeS001G029082P07AtanH4 q11EdgeS001G029082P07AtanH3 q11EdgeS001G029082P07AtanH4_exact hBridge33
private theorem root158SharedFracBridge_a7fa863798dd46a1 : q11EdgeS001G029082P07AtanH2 = N3.frac (2111951701017199129054170088848792863138665315100146523980064637039679613) (((385 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS001G029082P07AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G029082P07AtanH2_exact : hsum (-q11EdgeS001G029082P07AtanDown ^ 2) 2 4 = q11EdgeS001G029082P07AtanH2 := by
  have hBridge1 : q11EdgeS001G029082P07AtanDown = N3.frac (52570137009) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (52570137009 : Int) * (52570137009 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2763619305145031466081 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G029082P07AtanDown * q11EdgeS001G029082P07AtanDown) = N3.frac (2763619305145031466081) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G029082P07AtanDown ^ 2) = (q11EdgeS001G029082P07AtanDown * q11EdgeS001G029082P07AtanDown) := pow_two q11EdgeS001G029082P07AtanDown
  have hBridge8 : (q11EdgeS001G029082P07AtanDown ^ 2) = N3.frac (2763619305145031466081) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G029082P07AtanDown ^ 2)) = N3.frac (-2763619305145031466081) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2763619305145031466081) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G029082P07AtanH2 = N3.frac (2111951701017199129054170088848792863138665315100146523980064637039679613) (((385 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_a7fa863798dd46a1
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G029082P07AtanH3 = N3.frac (997689788070939489434841969857502678808456956231) (((77 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_5b407cd8ce4ad0b9
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-2763619305145031466081 : Int) * (997689788070939489434841969857502678808456956231 : Int) * (((77 * 2 ^ 234 : Nat) : Int) : Int) = (-2757234758858903495146943346506195243255249665666507001998564778100711 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((77 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G029082P07AtanDown ^ 2)) * q11EdgeS001G029082P07AtanH3) = N3.frac (-2757234758858903495146943346506195243255249665666507001998564778100711) (((77 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 234 : Nat) : Int) + (-2757234758858903495146943346506195243255249665666507001998564778100711 : Int) * 5) * (((385 * 2 ^ 234 : Nat) : Int) : Int) = (2111951701017199129054170088848792863138665315100146523980064637039679613 : Int) * 5 * ((77 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G029082P07AtanDown ^ 2)) * q11EdgeS001G029082P07AtanH3)) = N3.frac (2111951701017199129054170088848792863138665315100146523980064637039679613) (((385 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (2111951701017199129054170088848792863138665315100146523980064637039679613 : Int) * ((385 * 2 ^ 234 : Nat) : Int) = (2111951701017199129054170088848792863138665315100146523980064637039679613 : Int) * ((385 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G029082P07AtanDown ^ 2)) * q11EdgeS001G029082P07AtanH3)) = q11EdgeS001G029082P07AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G029082P07AtanDown ^ 2) 2 3 q11EdgeS001G029082P07AtanH3 q11EdgeS001G029082P07AtanH2 q11EdgeS001G029082P07AtanH3_exact hBridge33
private theorem root158SharedFracBridge_0218245a85b54f04 : q11EdgeS001G029082P07AtanH1 = N3.frac (3194814361763036121297165881743115589471617447629796540335628512582540870193705241677838575937001) (((1155 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS001G029082P07AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G029082P07AtanH1_exact : hsum (-q11EdgeS001G029082P07AtanDown ^ 2) 1 5 = q11EdgeS001G029082P07AtanH1 := by
  have hBridge1 : q11EdgeS001G029082P07AtanDown = N3.frac (52570137009) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (52570137009 : Int) * (52570137009 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2763619305145031466081 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G029082P07AtanDown * q11EdgeS001G029082P07AtanDown) = N3.frac (2763619305145031466081) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G029082P07AtanDown ^ 2) = (q11EdgeS001G029082P07AtanDown * q11EdgeS001G029082P07AtanDown) := pow_two q11EdgeS001G029082P07AtanDown
  have hBridge8 : (q11EdgeS001G029082P07AtanDown ^ 2) = N3.frac (2763619305145031466081) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G029082P07AtanDown ^ 2)) = N3.frac (-2763619305145031466081) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2763619305145031466081) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G029082P07AtanH1 = N3.frac (3194814361763036121297165881743115589471617447629796540335628512582540870193705241677838575937001) (((1155 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_0218245a85b54f04
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G029082P07AtanH2 = N3.frac (2111951701017199129054170088848792863138665315100146523980064637039679613) (((385 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_a7fa863798dd46a1
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-2763619305145031466081 : Int) * (2111951701017199129054170088848792863138665315100146523980064637039679613 : Int) * (((385 * 2 ^ 312 : Nat) : Int) : Int) = (-5836630492465019101574077016979131793368716815212763155846510143781421427028736835043916706653 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((385 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G029082P07AtanDown ^ 2)) * q11EdgeS001G029082P07AtanH2) = N3.frac (-5836630492465019101574077016979131793368716815212763155846510143781421427028736835043916706653) (((385 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 312 : Nat) : Int) + (-5836630492465019101574077016979131793368716815212763155846510143781421427028736835043916706653 : Int) * 3) * (((1155 * 2 ^ 312 : Nat) : Int) : Int) = (3194814361763036121297165881743115589471617447629796540335628512582540870193705241677838575937001 : Int) * 3 * ((385 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G029082P07AtanDown ^ 2)) * q11EdgeS001G029082P07AtanH2)) = N3.frac (3194814361763036121297165881743115589471617447629796540335628512582540870193705241677838575937001) (((1155 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (3194814361763036121297165881743115589471617447629796540335628512582540870193705241677838575937001 : Int) * ((1155 * 2 ^ 312 : Nat) : Int) = (3194814361763036121297165881743115589471617447629796540335628512582540870193705241677838575937001 : Int) * ((1155 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G029082P07AtanDown ^ 2)) * q11EdgeS001G029082P07AtanH2)) = q11EdgeS001G029082P07AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G029082P07AtanDown ^ 2) 1 4 q11EdgeS001G029082P07AtanH2 q11EdgeS001G029082P07AtanH1 q11EdgeS001G029082P07AtanH2_exact hBridge33
private theorem root158SharedFracBridge_d118e9cad0bc9db2 : q11EdgeS001G029082P07AtanH0 = N3.frac (967922349130318991433564782497819274487428217673063856758691988558125863379758851414144567232100549462688745180051825213) (((385 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS001G029082P07AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G029082P07AtanH0_exact : hsum (-q11EdgeS001G029082P07AtanDown ^ 2) 0 6 = q11EdgeS001G029082P07AtanH0 := by
  have hBridge1 : q11EdgeS001G029082P07AtanDown = N3.frac (52570137009) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (52570137009 : Int) * (52570137009 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2763619305145031466081 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G029082P07AtanDown * q11EdgeS001G029082P07AtanDown) = N3.frac (2763619305145031466081) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G029082P07AtanDown ^ 2) = (q11EdgeS001G029082P07AtanDown * q11EdgeS001G029082P07AtanDown) := pow_two q11EdgeS001G029082P07AtanDown
  have hBridge8 : (q11EdgeS001G029082P07AtanDown ^ 2) = N3.frac (2763619305145031466081) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G029082P07AtanDown ^ 2)) = N3.frac (-2763619305145031466081) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2763619305145031466081) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G029082P07AtanH0 = N3.frac (967922349130318991433564782497819274487428217673063856758691988558125863379758851414144567232100549462688745180051825213) (((385 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_d118e9cad0bc9db2
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G029082P07AtanH1 = N3.frac (3194814361763036121297165881743115589471617447629796540335628512582540870193705241677838575937001) (((1155 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_0218245a85b54f04
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-2763619305145031466081 : Int) * (3194814361763036121297165881743115589471617447629796540335628512582540870193705241677838575937001 : Int) * (((385 * 2 ^ 390 : Nat) : Int) : Int) = (-2943083548840976356990765569719369669736557951204749139553960922488721069932418051102953288263771926786568501108121027 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1155 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G029082P07AtanDown ^ 2)) * q11EdgeS001G029082P07AtanH1) = N3.frac (-2943083548840976356990765569719369669736557951204749139553960922488721069932418051102953288263771926786568501108121027) (((385 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 390 : Nat) : Int) + (-2943083548840976356990765569719369669736557951204749139553960922488721069932418051102953288263771926786568501108121027 : Int) * 1) * (((385 * 2 ^ 390 : Nat) : Int) : Int) = (967922349130318991433564782497819274487428217673063856758691988558125863379758851414144567232100549462688745180051825213 : Int) * 1 * ((385 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G029082P07AtanDown ^ 2)) * q11EdgeS001G029082P07AtanH1)) = N3.frac (967922349130318991433564782497819274487428217673063856758691988558125863379758851414144567232100549462688745180051825213) (((385 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (967922349130318991433564782497819274487428217673063856758691988558125863379758851414144567232100549462688745180051825213 : Int) * ((385 * 2 ^ 390 : Nat) : Int) = (967922349130318991433564782497819274487428217673063856758691988558125863379758851414144567232100549462688745180051825213 : Int) * ((385 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G029082P07AtanDown ^ 2)) * q11EdgeS001G029082P07AtanH1)) = q11EdgeS001G029082P07AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G029082P07AtanDown ^ 2) 0 5 q11EdgeS001G029082P07AtanH1 q11EdgeS001G029082P07AtanH0 q11EdgeS001G029082P07AtanH1_exact hBridge33
theorem q11EdgeS001G029082P07AtanP0_exact : (q11EdgeS001G029082P07AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS001G029082P07AtanP0 := by
  have hBridge1 : q11EdgeS001G029082P07AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G029082P07AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_4826030695fdee36 : q11EdgeS001G029082P07AtanP1 = N3.frac (2763619305145031466081) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS001G029082P07AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G029082P07AtanP1_exact : (q11EdgeS001G029082P07AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS001G029082P07AtanP1 := by
  have hBridge1 : q11EdgeS001G029082P07AtanP1 = N3.frac (2763619305145031466081) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_4826030695fdee36
  have hBridge2 : q11EdgeS001G029082P07AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G029082P07AtanDown = N3.frac (52570137009) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (52570137009 : Int) * (52570137009 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2763619305145031466081 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G029082P07AtanDown * q11EdgeS001G029082P07AtanDown) = N3.frac (2763619305145031466081) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G029082P07AtanDown ^ 2) = (q11EdgeS001G029082P07AtanDown * q11EdgeS001G029082P07AtanDown) := pow_two q11EdgeS001G029082P07AtanDown
  have hBridge10 : (q11EdgeS001G029082P07AtanDown ^ 2) = N3.frac (2763619305145031466081) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (2763619305145031466081 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2763619305145031466081 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G029082P07AtanP0 * (q11EdgeS001G029082P07AtanDown ^ 2)) = N3.frac (2763619305145031466081) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2763619305145031466081 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (2763619305145031466081 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G029082P07AtanP0 * (q11EdgeS001G029082P07AtanDown ^ 2)) = q11EdgeS001G029082P07AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G029082P07AtanDown ^ 2) 0 q11EdgeS001G029082P07AtanP0 q11EdgeS001G029082P07AtanP1 q11EdgeS001G029082P07AtanP0_exact hBridge19
private theorem root158SharedFracBridge_cbf4e4c53ff8d299 : q11EdgeS001G029082P07AtanP2 = N3.frac (7637591663770306544008842713563604253498561) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS001G029082P07AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G029082P07AtanP2_exact : (q11EdgeS001G029082P07AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS001G029082P07AtanP2 := by
  have hBridge1 : q11EdgeS001G029082P07AtanP2 = N3.frac (7637591663770306544008842713563604253498561) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_cbf4e4c53ff8d299
  have hBridge2 : q11EdgeS001G029082P07AtanP1 = N3.frac (2763619305145031466081) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_4826030695fdee36
  have hBridge3 : q11EdgeS001G029082P07AtanDown = N3.frac (52570137009) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (52570137009 : Int) * (52570137009 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2763619305145031466081 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G029082P07AtanDown * q11EdgeS001G029082P07AtanDown) = N3.frac (2763619305145031466081) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G029082P07AtanDown ^ 2) = (q11EdgeS001G029082P07AtanDown * q11EdgeS001G029082P07AtanDown) := pow_two q11EdgeS001G029082P07AtanDown
  have hBridge10 : (q11EdgeS001G029082P07AtanDown ^ 2) = N3.frac (2763619305145031466081) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2763619305145031466081 : Int) * (2763619305145031466081 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (7637591663770306544008842713563604253498561 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G029082P07AtanP1 * (q11EdgeS001G029082P07AtanDown ^ 2)) = N3.frac (7637591663770306544008842713563604253498561) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (7637591663770306544008842713563604253498561 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (7637591663770306544008842713563604253498561 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G029082P07AtanP1 * (q11EdgeS001G029082P07AtanDown ^ 2)) = q11EdgeS001G029082P07AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G029082P07AtanDown ^ 2) 1 q11EdgeS001G029082P07AtanP1 q11EdgeS001G029082P07AtanP2 q11EdgeS001G029082P07AtanP1_exact hBridge19
private theorem root158SharedFracBridge_8a5df7efca41d76e : q11EdgeS001G029082P07AtanP3 = N3.frac (21107395766810379367115301384025352866125000838247488875253809441) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS001G029082P07AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G029082P07AtanP3_exact : (q11EdgeS001G029082P07AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS001G029082P07AtanP3 := by
  have hBridge1 : q11EdgeS001G029082P07AtanP3 = N3.frac (21107395766810379367115301384025352866125000838247488875253809441) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_8a5df7efca41d76e
  have hBridge2 : q11EdgeS001G029082P07AtanP2 = N3.frac (7637591663770306544008842713563604253498561) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_cbf4e4c53ff8d299
  have hBridge3 : q11EdgeS001G029082P07AtanDown = N3.frac (52570137009) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (52570137009 : Int) * (52570137009 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2763619305145031466081 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G029082P07AtanDown * q11EdgeS001G029082P07AtanDown) = N3.frac (2763619305145031466081) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G029082P07AtanDown ^ 2) = (q11EdgeS001G029082P07AtanDown * q11EdgeS001G029082P07AtanDown) := pow_two q11EdgeS001G029082P07AtanDown
  have hBridge10 : (q11EdgeS001G029082P07AtanDown ^ 2) = N3.frac (2763619305145031466081) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (7637591663770306544008842713563604253498561 : Int) * (2763619305145031466081 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (21107395766810379367115301384025352866125000838247488875253809441 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G029082P07AtanP2 * (q11EdgeS001G029082P07AtanDown ^ 2)) = N3.frac (21107395766810379367115301384025352866125000838247488875253809441) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (21107395766810379367115301384025352866125000838247488875253809441 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (21107395766810379367115301384025352866125000838247488875253809441 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G029082P07AtanP2 * (q11EdgeS001G029082P07AtanDown ^ 2)) = q11EdgeS001G029082P07AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G029082P07AtanDown ^ 2) 2 q11EdgeS001G029082P07AtanP2 q11EdgeS001G029082P07AtanP3 q11EdgeS001G029082P07AtanP2_exact hBridge19
private theorem root158SharedFracBridge_959c617ea240710f : q11EdgeS001G029082P07AtanP4 = N3.frac (58332806422493679246545931586526208869753498179169406816402551796233656209208429070721) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS001G029082P07AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G029082P07AtanP4_exact : (q11EdgeS001G029082P07AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS001G029082P07AtanP4 := by
  have hBridge1 : q11EdgeS001G029082P07AtanP4 = N3.frac (58332806422493679246545931586526208869753498179169406816402551796233656209208429070721) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_959c617ea240710f
  have hBridge2 : q11EdgeS001G029082P07AtanP3 = N3.frac (21107395766810379367115301384025352866125000838247488875253809441) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_8a5df7efca41d76e
  have hBridge3 : q11EdgeS001G029082P07AtanDown = N3.frac (52570137009) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (52570137009 : Int) * (52570137009 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2763619305145031466081 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G029082P07AtanDown * q11EdgeS001G029082P07AtanDown) = N3.frac (2763619305145031466081) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G029082P07AtanDown ^ 2) = (q11EdgeS001G029082P07AtanDown * q11EdgeS001G029082P07AtanDown) := pow_two q11EdgeS001G029082P07AtanDown
  have hBridge10 : (q11EdgeS001G029082P07AtanDown ^ 2) = N3.frac (2763619305145031466081) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (21107395766810379367115301384025352866125000838247488875253809441 : Int) * (2763619305145031466081 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (58332806422493679246545931586526208869753498179169406816402551796233656209208429070721 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G029082P07AtanP3 * (q11EdgeS001G029082P07AtanDown ^ 2)) = N3.frac (58332806422493679246545931586526208869753498179169406816402551796233656209208429070721) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (58332806422493679246545931586526208869753498179169406816402551796233656209208429070721 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (58332806422493679246545931586526208869753498179169406816402551796233656209208429070721 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G029082P07AtanP3 * (q11EdgeS001G029082P07AtanDown ^ 2)) = q11EdgeS001G029082P07AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G029082P07AtanDown ^ 2) 3 q11EdgeS001G029082P07AtanP3 q11EdgeS001G029082P07AtanP4 q11EdgeS001G029082P07AtanP3_exact hBridge19
private theorem root158SharedFracBridge_d20e7f144b74ea81 : q11EdgeS001G029082P07AtanP5 = N3.frac (161209669952491610642305622098815428634212820537546097361211985880779735475778840482624193189534567061714401) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS001G029082P07AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G029082P07AtanP5_exact : (q11EdgeS001G029082P07AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS001G029082P07AtanP5 := by
  have hBridge1 : q11EdgeS001G029082P07AtanP5 = N3.frac (161209669952491610642305622098815428634212820537546097361211985880779735475778840482624193189534567061714401) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_d20e7f144b74ea81
  have hBridge2 : q11EdgeS001G029082P07AtanP4 = N3.frac (58332806422493679246545931586526208869753498179169406816402551796233656209208429070721) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_959c617ea240710f
  have hBridge3 : q11EdgeS001G029082P07AtanDown = N3.frac (52570137009) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (52570137009 : Int) * (52570137009 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2763619305145031466081 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G029082P07AtanDown * q11EdgeS001G029082P07AtanDown) = N3.frac (2763619305145031466081) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G029082P07AtanDown ^ 2) = (q11EdgeS001G029082P07AtanDown * q11EdgeS001G029082P07AtanDown) := pow_two q11EdgeS001G029082P07AtanDown
  have hBridge10 : (q11EdgeS001G029082P07AtanDown ^ 2) = N3.frac (2763619305145031466081) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (58332806422493679246545931586526208869753498179169406816402551796233656209208429070721 : Int) * (2763619305145031466081 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (161209669952491610642305622098815428634212820537546097361211985880779735475778840482624193189534567061714401 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G029082P07AtanP4 * (q11EdgeS001G029082P07AtanDown ^ 2)) = N3.frac (161209669952491610642305622098815428634212820537546097361211985880779735475778840482624193189534567061714401) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (161209669952491610642305622098815428634212820537546097361211985880779735475778840482624193189534567061714401 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (161209669952491610642305622098815428634212820537546097361211985880779735475778840482624193189534567061714401 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G029082P07AtanP4 * (q11EdgeS001G029082P07AtanDown ^ 2)) = q11EdgeS001G029082P07AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G029082P07AtanDown ^ 2) 4 q11EdgeS001G029082P07AtanP4 q11EdgeS001G029082P07AtanP5 q11EdgeS001G029082P07AtanP4_exact hBridge19
private theorem root158SharedFracBridge_d3c4a3adc9538e10 : q11EdgeS001G029082P07AtanP6 = N3.frac (445522156056764722801263258852627542660420288184305184832781459383926845148974720583783308659160473841009018767099356982340732481) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS001G029082P07AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G029082P07AtanP6_exact : (q11EdgeS001G029082P07AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS001G029082P07AtanP6 := by
  have hBridge1 : q11EdgeS001G029082P07AtanP6 = N3.frac (445522156056764722801263258852627542660420288184305184832781459383926845148974720583783308659160473841009018767099356982340732481) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_d3c4a3adc9538e10
  have hBridge2 : q11EdgeS001G029082P07AtanP5 = N3.frac (161209669952491610642305622098815428634212820537546097361211985880779735475778840482624193189534567061714401) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_d20e7f144b74ea81
  have hBridge3 : q11EdgeS001G029082P07AtanDown = N3.frac (52570137009) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (52570137009 : Int) * (52570137009 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2763619305145031466081 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G029082P07AtanDown * q11EdgeS001G029082P07AtanDown) = N3.frac (2763619305145031466081) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G029082P07AtanDown ^ 2) = (q11EdgeS001G029082P07AtanDown * q11EdgeS001G029082P07AtanDown) := pow_two q11EdgeS001G029082P07AtanDown
  have hBridge10 : (q11EdgeS001G029082P07AtanDown ^ 2) = N3.frac (2763619305145031466081) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (161209669952491610642305622098815428634212820537546097361211985880779735475778840482624193189534567061714401 : Int) * (2763619305145031466081 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (445522156056764722801263258852627542660420288184305184832781459383926845148974720583783308659160473841009018767099356982340732481 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G029082P07AtanP5 * (q11EdgeS001G029082P07AtanDown ^ 2)) = N3.frac (445522156056764722801263258852627542660420288184305184832781459383926845148974720583783308659160473841009018767099356982340732481) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (445522156056764722801263258852627542660420288184305184832781459383926845148974720583783308659160473841009018767099356982340732481 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (445522156056764722801263258852627542660420288184305184832781459383926845148974720583783308659160473841009018767099356982340732481 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G029082P07AtanP5 * (q11EdgeS001G029082P07AtanDown ^ 2)) = q11EdgeS001G029082P07AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G029082P07AtanDown ^ 2) 5 q11EdgeS001G029082P07AtanP5 q11EdgeS001G029082P07AtanP6 q11EdgeS001G029082P07AtanP5_exact hBridge19
def q11EdgeS001G029082P07AtanSeries : QI := ⟨((15378688080830026124239275955776613605887907871829221711140413489993045989600258352822488290247855559920629341117326554610484337616386717651800855360645643 : Rat) / (385 * 2 ^ 507)), ((15378688080978126413725962039422472457081440494362042533378142705631973130966804392267372303985978564045314078759889485186307496100562615338450513901049333 : Rat) / (385 * 2 ^ 507))⟩
def q11EdgeS001G029082P07AtanShifted : QI := ⟨((15378688080830026124239275955776613605887907871829221711140413489993045989600258352822488290247855559920629341117326554610484337616386717651800855360645643 : Rat) / (385 * 2 ^ 507)), ((15378688080978126413725962039422472457081440494362042533378142705631973130966804392267372303985978564045314078759889485186307496100562615338450513901049333 : Rat) / (385 * 2 ^ 507))⟩
def q11EdgeS001G029082P07AtanPositive : QI := ⟨((4539693670510022298692142826480585203805115767257642667345082646815309622517333397733856764164051857631984056988307739498806068020142654048315540216919394687532065832863 : Rat) / (7343292236328125 * 2 ^ 507)), ((4539693670512847087554242465027175402473877641720364325161853387625397557116165128243495958293466126401208652790455904532104591683724629969628268918574016781654764601441 : Rat) / (7343292236328125 * 2 ^ 507))⟩
def q11EdgeS001G029082P07AtanValue : QI := ⟨((1622287274611 : Rat) / 1099511627776), ((1622287274613 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_36ec06014fa909d6 : q11EdgeS001G029082P07AtanSeries.lo = N3.frac (15378688080830026124239275955776613605887907871829221711140413489993045989600258352822488290247855559920629341117326554610484337616386717651800855360645643) (((385 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G029082P07AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_a7e40864bf3bfbcc : q11EdgeS001G029082P07AtanSeries.hi = N3.frac (15378688080978126413725962039422472457081440494362042533378142705631973130966804392267372303985978564045314078759889485186307496100562615338450513901049333) (((385 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G029082P07AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G029082P07AtanSeries_exact : atser q11EdgeS001G029082P07AtanRatio = q11EdgeS001G029082P07AtanSeries := by
  refine q11Atser082_exact q11EdgeS001G029082P07AtanRatio q11EdgeS001G029082P07AtanDown q11EdgeS001G029082P07AtanUp q11EdgeS001G029082P07AtanH0 q11EdgeS001G029082P07AtanP6 q11EdgeS001G029082P07AtanSeries
    q11EdgeS001G029082P07AtanDown_exact q11EdgeS001G029082P07AtanUp_exact q11EdgeS001G029082P07AtanH0_exact q11EdgeS001G029082P07AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G029082P07AtanDown = N3.frac (52570137009) (549755813888) := rfl
  have hBridge5 : q11EdgeS001G029082P07AtanUp = N3.frac (105140274019) (1099511627776) := rfl
  have hBridge6 : q11EdgeS001G029082P07AtanH0 = N3.frac (967922349130318991433564782497819274487428217673063856758691988558125863379758851414144567232100549462688745180051825213) (((385 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_d118e9cad0bc9db2
  have hBridge7 : q11EdgeS001G029082P07AtanP6 = N3.frac (445522156056764722801263258852627542660420288184305184832781459383926845148974720583783308659160473841009018767099356982340732481) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_d3c4a3adc9538e10
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt10 : (0 : Int) * 549755813888 ≤ (52570137009 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 52570137009 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS001G029082P07AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (52570137009 : Int) * (967922349130318991433564782497819274487428217673063856758691988558125863379758851414144567232100549462688745180051825213 : Int) * (((385 * 2 ^ 429 : Nat) : Int) : Int) = (50883810507854001375537197937187644503525079651125642118610388490131336998140338616222053299924537788117728667637612825167930607917 : Int) * 549755813888 * ((385 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS001G029082P07AtanDown * q11EdgeS001G029082P07AtanH0) = N3.frac (50883810507854001375537197937187644503525079651125642118610388490131336998140338616222053299924537788117728667637612825167930607917) (((385 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (52570137009 : Int) * (445522156056764722801263258852627542660420288184305184832781459383926845148974720583783308659160473841009018767099356982340732481 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (23421160784449200658940315796160462057305286911372187410128390074368002981914728076966980999779402192739204599391065458077453100047586489329 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS001G029082P07AtanDown * q11EdgeS001G029082P07AtanP6) = N3.frac (23421160784449200658940315796160462057305286911372187410128390074368002981914728076966980999779402192739204599391065458077453100047586489329) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (23421160784449200658940315796160462057305286911372187410128390074368002981914728076966980999779402192739204599391065458077453100047586489329 : Int) * 1 * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (1801627752649938512226178138166189389023483608567091339240645390336000229378056005920536999983030937903015738414697342929034853849814345333 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS001G029082P07AtanDown * q11EdgeS001G029082P07AtanP6) / (13 : Rat)) = N3.frac (1801627752649938512226178138166189389023483608567091339240645390336000229378056005920536999983030937903015738414697342929034853849814345333) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((385 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt30 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt31 : (((385 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : ((50883810507854001375537197937187644503525079651125642118610388490131336998140338616222053299924537788117728667637612825167930607917 : Int) * ((1 * 2 ^ 507 : Nat) : Int) - (1801627752649938512226178138166189389023483608567091339240645390336000229378056005920536999983030937903015738414697342929034853849814345333 : Int) * ((385 * 2 ^ 429 : Nat) : Int)) * (((385 * 2 ^ 507 : Nat) : Int) : Int) = (15378688080830026124239275955776613605887907871829221711140413489993045989600258352822488290247855559920629341117326554610484337616386717651800855360645643 : Int) * ((385 * 2 ^ 429 : Nat) : Int) * ((1 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS001G029082P07AtanDown * q11EdgeS001G029082P07AtanH0) - ((q11EdgeS001G029082P07AtanDown * q11EdgeS001G029082P07AtanP6) / (13 : Rat))) = N3.frac (15378688080830026124239275955776613605887907871829221711140413489993045989600258352822488290247855559920629341117326554610484337616386717651800855360645643) (((385 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((385 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt35 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt36 : (((385 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt37 : ((50883810507854001375537197937187644503525079651125642118610388490131336998140338616222053299924537788117728667637612825167930607917 : Int) * ((1 * 2 ^ 507 : Nat) : Int) + (1801627752649938512226178138166189389023483608567091339240645390336000229378056005920536999983030937903015738414697342929034853849814345333 : Int) * ((385 * 2 ^ 429 : Nat) : Int)) * (((385 * 2 ^ 507 : Nat) : Int) : Int) = (15378688080831413377608816408431027763054295837658769793519010150324261286550817072999109393372414373410616274939511876729063654570442074489265212406552053 : Int) * ((385 * 2 ^ 429 : Nat) : Int) * ((1 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS001G029082P07AtanDown * q11EdgeS001G029082P07AtanH0) + ((q11EdgeS001G029082P07AtanDown * q11EdgeS001G029082P07AtanP6) / (13 : Rat))) = N3.frac (15378688080831413377608816408431027763054295837658769793519010150324261286550817072999109393372414373410616274939511876729063654570442074489265212406552053) (((385 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((105140274019 : Int) * 549755813888 - (52570137009 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge43 : (q11EdgeS001G029082P07AtanUp - q11EdgeS001G029082P07AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((385 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((385 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt47 : ((15378688080831413377608816408431027763054295837658769793519010150324261286550817072999109393372414373410616274939511876729063654570442074489265212406552053 : Int) * 1099511627776 + (1 : Int) * ((385 * 2 ^ 507 : Nat) : Int)) * (((385 * 2 ^ 507 : Nat) : Int) : Int) = (15378688080978126413725962039422472457081440494362042533378142705631973130966804392267372303985978564045314078759889485186307496100562615338450513901049333 : Int) * ((385 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS001G029082P07AtanDown * q11EdgeS001G029082P07AtanH0) + ((q11EdgeS001G029082P07AtanDown * q11EdgeS001G029082P07AtanP6) / (13 : Rat))) + (q11EdgeS001G029082P07AtanUp - q11EdgeS001G029082P07AtanDown)) = N3.frac (15378688080978126413725962039422472457081440494362042533378142705631973130966804392267372303985978564045314078759889485186307496100562615338450513901049333) (((385 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS001G029082P07AtanSeries.lo = N3.frac (15378688080830026124239275955776613605887907871829221711140413489993045989600258352822488290247855559920629341117326554610484337616386717651800855360645643) (((385 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_36ec06014fa909d6
  have hBridge52 : q11EdgeS001G029082P07AtanSeries.hi = N3.frac (15378688080978126413725962039422472457081440494362042533378142705631973130966804392267372303985978564045314078759889485186307496100562615338450513901049333) (((385 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_a7e40864bf3bfbcc
  have hInt53 : (((385 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt54 : (((385 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt55 : (15378688080830026124239275955776613605887907871829221711140413489993045989600258352822488290247855559920629341117326554610484337616386717651800855360645643 : Int) * ((385 * 2 ^ 507 : Nat) : Int) = (15378688080830026124239275955776613605887907871829221711140413489993045989600258352822488290247855559920629341117326554610484337616386717651800855360645643 : Int) * ((385 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS001G029082P07AtanDown * q11EdgeS001G029082P07AtanH0) - ((q11EdgeS001G029082P07AtanDown * q11EdgeS001G029082P07AtanP6) / (13 : Rat))) = q11EdgeS001G029082P07AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((385 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt58 : (((385 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt59 : (15378688080978126413725962039422472457081440494362042533378142705631973130966804392267372303985978564045314078759889485186307496100562615338450513901049333 : Int) * ((385 * 2 ^ 507 : Nat) : Int) = (15378688080978126413725962039422472457081440494362042533378142705631973130966804392267372303985978564045314078759889485186307496100562615338450513901049333 : Int) * ((385 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS001G029082P07AtanDown * q11EdgeS001G029082P07AtanH0) + ((q11EdgeS001G029082P07AtanDown * q11EdgeS001G029082P07AtanP6) / (13 : Rat))) + (q11EdgeS001G029082P07AtanUp - q11EdgeS001G029082P07AtanDown)) = q11EdgeS001G029082P07AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_4b9b3216577c22f4 : q11EdgeS001G029082P07AtanShifted.lo = N3.frac (15378688080830026124239275955776613605887907871829221711140413489993045989600258352822488290247855559920629341117326554610484337616386717651800855360645643) (((385 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G029082P07AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_e8a6432385f82abd : q11EdgeS001G029082P07AtanShifted.hi = N3.frac (15378688080978126413725962039422472457081440494362042533378142705631973130966804392267372303985978564045314078759889485186307496100562615338450513901049333) (((385 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G029082P07AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G029082P07AtanShifted_exact : atanS q11EdgeS001G029082P07AtanReduced = q11EdgeS001G029082P07AtanShifted := by
  refine q11AtanS082_exact q11EdgeS001G029082P07AtanReduced q11EdgeS001G029082P07AtanRatio q11EdgeS001G029082P07AtanIndex q11EdgeS001G029082P07AtanSeries q11EdgeS001G029082P07AtanShifted
    q11EdgeS001G029082P07AtanIndex_exact q11EdgeS001G029082P07AtanRatio_exact q11EdgeS001G029082P07AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G029082P07AtanSeries.lo = N3.frac (15378688080830026124239275955776613605887907871829221711140413489993045989600258352822488290247855559920629341117326554610484337616386717651800855360645643) (((385 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_36ec06014fa909d6
  have hBridge5 : q11EdgeS001G029082P07AtanSeries.hi = N3.frac (15378688080978126413725962039422472457081440494362042533378142705631973130966804392267372303985978564045314078759889485186307496100562615338450513901049333) (((385 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_a7e40864bf3bfbcc
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((385 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt8 : (((385 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt9 : ((0 : Int) * ((385 * 2 ^ 507 : Nat) : Int) + (15378688080830026124239275955776613605887907871829221711140413489993045989600258352822488290247855559920629341117326554610484337616386717651800855360645643 : Int) * 1) * (((385 * 2 ^ 507 : Nat) : Int) : Int) = (15378688080830026124239275955776613605887907871829221711140413489993045989600258352822488290247855559920629341117326554610484337616386717651800855360645643 : Int) * 1 * ((385 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS001G029082P07AtanSeries.lo) = N3.frac (15378688080830026124239275955776613605887907871829221711140413489993045989600258352822488290247855559920629341117326554610484337616386717651800855360645643) (((385 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((385 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt13 : (((385 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : ((0 : Int) * ((385 * 2 ^ 507 : Nat) : Int) + (15378688080978126413725962039422472457081440494362042533378142705631973130966804392267372303985978564045314078759889485186307496100562615338450513901049333 : Int) * 1) * (((385 * 2 ^ 507 : Nat) : Int) : Int) = (15378688080978126413725962039422472457081440494362042533378142705631973130966804392267372303985978564045314078759889485186307496100562615338450513901049333 : Int) * 1 * ((385 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS001G029082P07AtanSeries.hi) = N3.frac (15378688080978126413725962039422472457081440494362042533378142705631973130966804392267372303985978564045314078759889485186307496100562615338450513901049333) (((385 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS001G029082P07AtanShifted.lo = N3.frac (15378688080830026124239275955776613605887907871829221711140413489993045989600258352822488290247855559920629341117326554610484337616386717651800855360645643) (((385 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_4b9b3216577c22f4
  have hBridge17 : q11EdgeS001G029082P07AtanShifted.hi = N3.frac (15378688080978126413725962039422472457081440494362042533378142705631973130966804392267372303985978564045314078759889485186307496100562615338450513901049333) (((385 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_e8a6432385f82abd
  have hInt18 : (((385 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt19 : (((385 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt20 : (15378688080830026124239275955776613605887907871829221711140413489993045989600258352822488290247855559920629341117326554610484337616386717651800855360645643 : Int) * ((385 * 2 ^ 507 : Nat) : Int) = (15378688080830026124239275955776613605887907871829221711140413489993045989600258352822488290247855559920629341117326554610484337616386717651800855360645643 : Int) * ((385 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS001G029082P07AtanSeries.lo) = q11EdgeS001G029082P07AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((385 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (((385 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt24 : (15378688080978126413725962039422472457081440494362042533378142705631973130966804392267372303985978564045314078759889485186307496100562615338450513901049333 : Int) * ((385 * 2 ^ 507 : Nat) : Int) = (15378688080978126413725962039422472457081440494362042533378142705631973130966804392267372303985978564045314078759889485186307496100562615338450513901049333 : Int) * ((385 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS001G029082P07AtanSeries.hi) = q11EdgeS001G029082P07AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS001G029082P07AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_0e6ceb84f177a0de : q11EdgeS001G029082P07AtanPositive.lo = N3.frac (4539693670510022298692142826480585203805115767257642667345082646815309622517333397733856764164051857631984056988307739498806068020142654048315540216919394687532065832863) (((7343292236328125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G029082P07AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_6c394b8ea7e4cf7f : q11EdgeS001G029082P07AtanPositive.hi = N3.frac (4539693670512847087554242465027175402473877641720364325161853387625397557116165128243495958293466126401208652790455904532104591683724629969628268918574016781654764601441) (((7343292236328125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G029082P07AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G029082P07AtanPositive_exact : atanP q11EdgeS001G029082P07AtanMagnitude = q11EdgeS001G029082P07AtanPositive := by
  refine q11AtanP082_exact q11EdgeS001G029082P07AtanMagnitude q11EdgeS001G029082P07AtanReduced q11EdgeS001G029082P07AtanShifted q11EdgeS001G029082P07AtanPositive
    q11EdgeS001G029082P07AtanReduced_exact q11EdgeS001G029082P07AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G029082P07AtanMagnitude = N3.frac (1996515045201241483) (190915797187500000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (190915797187500000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 190915797187499999 rfl
  have hInt7 : (1 : Int) * 190915797187500000 < (1996515045201241483 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1805599248013741482 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS001G029082P07AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS001G029082P07AtanShifted.lo = N3.frac (15378688080830026124239275955776613605887907871829221711140413489993045989600258352822488290247855559920629341117326554610484337616386717651800855360645643) (((385 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_4b9b3216577c22f4
  have hBridge24 : q11EdgeS001G029082P07AtanShifted.hi = N3.frac (15378688080978126413725962039422472457081440494362042533378142705631973130966804392267372303985978564045314078759889485186307496100562615338450513901049333) (((385 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_e8a6432385f82abd
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((385 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (((7343292236328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7343292236328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 7343292236328124)
  have hInt33 : ((157079632679489661923 : Int) * ((385 * 2 ^ 507 : Nat) : Int) - (15378688080978126413725962039422472457081440494362042533378142705631973130966804392267372303985978564045314078759889485186307496100562615338450513901049333 : Int) * 100000000000000000000) * (((7343292236328125 * 2 ^ 507 : Nat) : Int) : Int) = (4539693670510022298692142826480585203805115767257642667345082646815309622517333397733856764164051857631984056988307739498806068020142654048315540216919394687532065832863 : Int) * 100000000000000000000 * ((385 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G029082P07AtanShifted.hi) = N3.frac (4539693670510022298692142826480585203805115767257642667345082646815309622517333397733856764164051857631984056988307739498806068020142654048315540216919394687532065832863) (((7343292236328125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((385 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt42 : (((7343292236328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7343292236328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 7343292236328124)
  have hInt43 : ((314159265358979323847 : Int) * ((385 * 2 ^ 507 : Nat) : Int) - (15378688080830026124239275955776613605887907871829221711140413489993045989600258352822488290247855559920629341117326554610484337616386717651800855360645643 : Int) * 200000000000000000000) * (((7343292236328125 * 2 ^ 507 : Nat) : Int) : Int) = (4539693670512847087554242465027175402473877641720364325161853387625397557116165128243495958293466126401208652790455904532104591683724629969628268918574016781654764601441 : Int) * 200000000000000000000 * ((385 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G029082P07AtanShifted.lo) = N3.frac (4539693670512847087554242465027175402473877641720364325161853387625397557116165128243495958293466126401208652790455904532104591683724629969628268918574016781654764601441) (((7343292236328125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS001G029082P07AtanPositive.lo = N3.frac (4539693670510022298692142826480585203805115767257642667345082646815309622517333397733856764164051857631984056988307739498806068020142654048315540216919394687532065832863) (((7343292236328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_0e6ceb84f177a0de
  have hBridge46 : q11EdgeS001G029082P07AtanPositive.hi = N3.frac (4539693670512847087554242465027175402473877641720364325161853387625397557116165128243495958293466126401208652790455904532104591683724629969628268918574016781654764601441) (((7343292236328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_6c394b8ea7e4cf7f
  have hInt47 : (((7343292236328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7343292236328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 7343292236328124)
  have hInt48 : (((7343292236328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7343292236328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 7343292236328124)
  have hInt49 : (4539693670510022298692142826480585203805115767257642667345082646815309622517333397733856764164051857631984056988307739498806068020142654048315540216919394687532065832863 : Int) * ((7343292236328125 * 2 ^ 507 : Nat) : Int) = (4539693670510022298692142826480585203805115767257642667345082646815309622517333397733856764164051857631984056988307739498806068020142654048315540216919394687532065832863 : Int) * ((7343292236328125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G029082P07AtanShifted.hi) = q11EdgeS001G029082P07AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((7343292236328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7343292236328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 7343292236328124)
  have hInt52 : (((7343292236328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7343292236328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 7343292236328124)
  have hInt53 : (4539693670512847087554242465027175402473877641720364325161853387625397557116165128243495958293466126401208652790455904532104591683724629969628268918574016781654764601441 : Int) * ((7343292236328125 * 2 ^ 507 : Nat) : Int) = (4539693670512847087554242465027175402473877641720364325161853387625397557116165128243495958293466126401208652790455904532104591683724629969628268918574016781654764601441 : Int) * ((7343292236328125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G029082P07AtanShifted.lo) = q11EdgeS001G029082P07AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS001G029082P07AtanValue_exact : atanI q11EdgeS001G029082P07AtanArgument = q11EdgeS001G029082P07AtanValue := by
  refine q11AtanI082_exact q11EdgeS001G029082P07AtanArgument q11EdgeS001G029082P07AtanMagnitude q11EdgeS001G029082P07AtanPositive q11EdgeS001G029082P07AtanValue
    q11EdgeS001G029082P07AtanMagnitude_exact q11EdgeS001G029082P07AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G029082P07AtanArgument = N3.frac (1996515045201241483) (190915797187500000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (190915797187500000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 190915797187499999 rfl
  have hInt7 : (0 : Int) * 190915797187500000 ≤ (1996515045201241483 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1996515045201241483 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS001G029082P07AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G029082P07AtanPositive.lo = N3.frac (4539693670510022298692142826480585203805115767257642667345082646815309622517333397733856764164051857631984056988307739498806068020142654048315540216919394687532065832863) (((7343292236328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_0e6ceb84f177a0de
  have hBridge10 : q11EdgeS001G029082P07AtanPositive.hi = N3.frac (4539693670512847087554242465027175402473877641720364325161853387625397557116165128243495958293466126401208652790455904532104591683724629969628268918574016781654764601441) (((7343292236328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_6c394b8ea7e4cf7f
  have hInt11 : 0 < ((7343292236328125 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 7343292236328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 7343292236328124)
  have hInt12 : (1622287274611 : Int) * ((7343292236328125 * 2 ^ 507 : Nat) : Int) ≤ (4539693670510022298692142826480585203805115767257642667345082646815309622517333397733856764164051857631984056988307739498806068020142654048315540216919394687532065832863 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 974371715262076213568688218001548626929745531393509167503832610831968671953801882344705639175558645130992100505557107586353632955349549391868963191388596087190284402688 rfl
  have hInt13 : (4539693670510022298692142826480585203805115767257642667345082646815309622517333397733856764164051857631984056988307739498806068020142654048315540216919394687532065832863 : Int) * 1099511627776 < ((1622287274611 : Int)+1) * ((7343292236328125 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 2102423655929365729681014011682596084016072798017086398782952488574797713826959112845868056003819041644133322807701259939399891874156984606010634274211403912809715597311 rfl
  have hBridge14 : (rdn q11EdgeS001G029082P07AtanPositive.lo) = N3.frac (1622287274611) 1099511627776 := root129_rdn_cert (1622287274611 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((7343292236328125 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 7343292236328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 7343292236328124)
  have hInt16 : ((1622287274613 : Int)-1) * ((7343292236328125 * 2 ^ 507 : Nat) : Int) < (4539693670512847087554242465027175402473877641720364325161853387625397557116165128243495958293466126401208652790455904532104591683724629969628268918574016781654764601441 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1003464543961322641781610141015000749019982619309785181126225363884507846745393282835277799887076382111452050485843735943273464182838640898537968988771001796497785225215 rfl
  have hInt17 : (4539693670512847087554242465027175402473877641720364325161853387625397557116165128243495958293466126401208652790455904532104591683724629969628268918574016781654764601441 : Int) * 1099511627776 ≤ (1622287274613 : Int) * ((7343292236328125 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 2073330827230119301468092088669143961925835710100810385160559735522258539035367712355295895292301304663673372827414631582480060646667893099341628476828998203502214774784 rfl
  have hBridge18 : (rup q11EdgeS001G029082P07AtanPositive.hi) = N3.frac (1622287274613) 1099511627776 := root129_rup_cert (1622287274613 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS001G029082P07AtanValue.lo = N3.frac (1622287274611) (1099511627776) := rfl
  have hBridge20 : q11EdgeS001G029082P07AtanValue.hi = N3.frac (1622287274613) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1622287274611 : Int) * 1099511627776 = (1622287274611 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS001G029082P07AtanPositive.lo) = q11EdgeS001G029082P07AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1622287274613 : Int) * 1099511627776 = (1622287274613 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS001G029082P07AtanPositive.hi) = q11EdgeS001G029082P07AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS001G029082P07 : EV := ⟨⟨((-53593195709 : Rat) / 68719476736), ((-428745565671 : Rat) / 549755813888)⟩, ⟨((33923296833 : Rat) / 137438953472), ((271386374665 : Rat) / 1099511627776)⟩, ⟨((1622287274611 : Rat) / 1099511627776), ((1622287274613 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS001G029082P07AtU_exact : edge q11EdgeS001G029082P07U q11EdgeS001G029082Y = q11EdgeS001G029082P07 := by
  refine q11Edge082_exact q11EdgeS001G029082P07U q11EdgeS001G029082Y q11EdgeS001G029082P07LogArgument q11EdgeS001G029082P07AtanArgument q11EdgeS001G029082P07LogValue q11EdgeS001G029082P07AtanValue q11EdgeS001G029082P07
    q11EdgeS001G029082P07LogArgument_exact q11EdgeS001G029082P07AtanArgument_exact q11EdgeS001G029082P07LogValue_exact q11EdgeS001G029082P07AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G029082P07U = N3.frac (1996515045201241483) (1566948286385475625) := rfl
  have hBridge5 : q11EdgeS001G029082Y = N3.frac (305465275500000) (2507117258216761) := rfl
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
  have hInt17 : 0 < (1566948286385475625 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1566948286385475624 rfl
  have hInt18 : (0 : Int) * 1566948286385475625 ≤ (1996515045201241483 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1996515045201241483 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS001G029082P07U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (2507117258216761 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2507117258216760 rfl
  have hInt22 : (0 : Int) * 2507117258216761 ≤ (305465275500000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 305465275500000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS001G029082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS001G029082P07LogValue.lo = N3.frac (33923296833) (68719476736) := rfl
  have hBridge25 : q11EdgeS001G029082P07LogValue.hi = N3.frac (271386374665) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (33923296833 : Int) * (137438953472 : Int) = (33923296833 : Int) * 2 * 68719476736 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G029082P07LogValue.lo) = N3.frac (33923296833) (137438953472) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (271386374665 : Int) * (1099511627776 : Int) = (271386374665 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G029082P07LogValue.hi) = N3.frac (271386374665) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS001G029082P07AtanValue.lo = N3.frac (1622287274611) (1099511627776) := rfl
  have hBridge37 : q11EdgeS001G029082P07AtanValue.hi = N3.frac (1622287274613) (1099511627776) := rfl
  have hInt38 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((33923296833 : Int) * 1 - (1 : Int) * 137438953472) * (137438953472 : Int) = (-103515656639 : Int) * 137438953472 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G029082P07LogValue.lo) - (1 : Rat)) = N3.frac (-103515656639) (137438953472) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (1566948286385475625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (215359732625563515480965120000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (1996515045201241483 : Int) * (-103515656639 : Int) * (215359732625563515480965120000 : Int) = (-206670565893649278010751155637 : Int) * 1566948286385475625 * 137438953472 := rfl
  have hBridge47 : (q11EdgeS001G029082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G029082P07LogValue.lo) - (1 : Rat))) = N3.frac (-206670565893649278010751155637) (215359732625563515480965120000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (2507117258216761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (86143893050225406192386048 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (305465275500000 : Int) * (1622287274611 : Int) * (86143893050225406192386048 : Int) = (15486013414974789697828125 : Int) * 2507117258216761 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS001G029082Y * q11EdgeS001G029082P07AtanValue.lo) = N3.frac (15486013414974789697828125) (86143893050225406192386048) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (215359732625563515480965120000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (86143893050225406192386048 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (215359732625563515480965120000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-206670565893649278010751155637 : Int) * 86143893050225406192386048 + (15486013414974789697828125 : Int) * 215359732625563515480965120000) * (215359732625563515480965120000 : Int) = (-167955532356212303766180843137 : Int) * 215359732625563515480965120000 * 86143893050225406192386048 := rfl
  have hBridge57 : ((q11EdgeS001G029082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G029082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS001G029082Y * q11EdgeS001G029082P07AtanValue.lo)) = N3.frac (-167955532356212303766180843137) (215359732625563515480965120000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((271386374665 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-828125253111 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G029082P07LogValue.hi) - (1 : Rat)) = N3.frac (-828125253111) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (1566948286385475625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (1722877861004508123847720960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (1996515045201241483 : Int) * (-828125253111 : Int) * (1722877861004508123847720960000 : Int) = (-1653364527147197709040808003613 : Int) * 1566948286385475625 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS001G029082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G029082P07LogValue.hi) - (1 : Rat))) = N3.frac (-1653364527147197709040808003613) (1722877861004508123847720960000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (2507117258216761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (86143893050225406192386048 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (305465275500000 : Int) * (1622287274613 : Int) * (86143893050225406192386048 : Int) = (15486013414993881277546875 : Int) * 2507117258216761 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS001G029082Y * q11EdgeS001G029082P07AtanValue.hi) = N3.frac (15486013414993881277546875) (86143893050225406192386048) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (1722877861004508123847720960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (86143893050225406192386048 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1722877861004508123847720960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-1653364527147197709040808003613 : Int) * 86143893050225406192386048 + (15486013414993881277546875 : Int) * 1722877861004508123847720960000) * (1722877861004508123847720960000 : Int) = (-1343644258847320083489870503613 : Int) * 1722877861004508123847720960000 * 86143893050225406192386048 := rfl
  have hBridge77 : ((q11EdgeS001G029082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G029082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS001G029082Y * q11EdgeS001G029082P07AtanValue.hi)) = N3.frac (-1343644258847320083489870503613) (1722877861004508123847720960000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (215359732625563515480965120000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-857491131344 : Int) * 215359732625563515480965120000 ≤ (-167955532356212303766180843137 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 72179645510164909451733106688 rfl
  have hInt80 : (-167955532356212303766180843137 : Int) * 1099511627776 < ((-857491131344 : Int)+1) * 215359732625563515480965120000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 143180087115398606029232013311 rfl
  have hBridge81 : (rdn ((q11EdgeS001G029082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G029082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS001G029082Y * q11EdgeS001G029082P07AtanValue.lo))) = N3.frac (-857491131344) 1099511627776 := root129_rdn_cert (-857491131344 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (1722877861004508123847720960000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-857491131342 : Int)-1) * 1722877861004508123847720960000 < (-1343644258847320083489870503613 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1469579088172864007595530125311 rfl
  have hInt84 : (-1343644258847320083489870503613 : Int) * 1099511627776 ≤ (-857491131342 : Int) * 1722877861004508123847720960000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 253298772831644116252190834688 rfl
  have hBridge85 : (rup ((q11EdgeS001G029082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G029082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS001G029082Y * q11EdgeS001G029082P07AtanValue.hi))) = N3.frac (-857491131342) 1099511627776 := root129_rup_cert (-857491131342 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS001G029082P07.g.lo = N3.frac (-53593195709) (68719476736) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-857491131344 : Int) * 68719476736 = (-53593195709 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS001G029082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G029082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS001G029082Y * q11EdgeS001G029082P07AtanValue.lo))) = q11EdgeS001G029082P07.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS001G029082P07.g.hi = N3.frac (-428745565671) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-857491131342 : Int) * 549755813888 = (-428745565671 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS001G029082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G029082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS001G029082Y * q11EdgeS001G029082P07AtanValue.hi))) = q11EdgeS001G029082P07.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS001G029082P07.l.lo = N3.frac (33923296833) (137438953472) := rfl
  have hInt97 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (33923296833 : Int) * 137438953472 = (33923296833 : Int) * 137438953472 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G029082P07LogValue.lo) = q11EdgeS001G029082P07.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS001G029082P07.l.hi = N3.frac (271386374665) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (271386374665 : Int) * 1099511627776 = (271386374665 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G029082P07LogValue.hi) = q11EdgeS001G029082P07.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS001G029082P07.a.lo = N3.frac (1622287274611) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1622287274611 : Int) * 1099511627776 = (1622287274611 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS001G029082P07AtanValue.lo = q11EdgeS001G029082P07.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS001G029082P07.a.hi = N3.frac (1622287274613) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1622287274613 : Int) * 1099511627776 = (1622287274613 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS001G029082P07AtanValue.hi = q11EdgeS001G029082P07.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS001G029082P07_exact : edge (q11EdgeS001G029082X - pinnedEdge 7) q11EdgeS001G029082Y = q11EdgeS001G029082P07 := by
  rw [q11EdgeS001G029082P07U_exact]
  exact q11EdgeS001G029082P07AtU_exact

end Li2Lean.P0.Q11Data
end
