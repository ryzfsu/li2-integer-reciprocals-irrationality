/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S000G029.Coordinates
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
def q11EdgeS000G029082P07U : Rat := ((800466839980989645923 : Rat) / 625320075297216400625)
def q11EdgeS000G029082P07LogArgument : Rat := ((641796228700484112963243342702132910521929 : Rat) / 391025196569716388948447682550480500390625)
def q11EdgeS000G029082P07AtanArgument : Rat := ((800466839980989645923 : Rat) / 32389300568750000000)
theorem q11EdgeS000G029082P07U_exact : q11EdgeS000G029082X - pinnedEdge 7 = q11EdgeS000G029082P07U := by
  have hBridge1 : q11EdgeS000G029082X = N3.frac (12031615397522864773009) (5002560602377731205000) := rfl
  have hBridge2 : pinnedEdge 7 = N3.frac (36) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5002560602377731205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (625320075297216400625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12031615397522864773009 : Int) * 32 - (36 : Int) * 5002560602377731205000) * (625320075297216400625 : Int) = (800466839980989645923 : Int) * 5002560602377731205000 * 32 := rfl
  have hBridge7 : (q11EdgeS000G029082X - pinnedEdge 7) = N3.frac (800466839980989645923) (625320075297216400625) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS000G029082P07U = N3.frac (800466839980989645923) (625320075297216400625) := rfl
  have hInt9 : (625320075297216400625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (625320075297216400625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (800466839980989645923 : Int) * 625320075297216400625 = (800466839980989645923 : Int) * 625320075297216400625 := rfl
  have hBridge12 : (q11EdgeS000G029082X - pinnedEdge 7) = q11EdgeS000G029082P07U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS000G029082P07LogArgument_exact : q11EdgeS000G029082P07U ^ 2 + q11EdgeS000G029082Y ^ 2 = q11EdgeS000G029082P07LogArgument := by
  have hBridge1 : q11EdgeS000G029082P07U = N3.frac (800466839980989645923) (625320075297216400625) := rfl
  have hInt2 : (625320075297216400625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (625320075297216400625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (391025196569716388948447682550480500390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (800466839980989645923 : Int) * (800466839980989645923 : Int) * (391025196569716388948447682550480500390625 : Int) = (640747161909151283889766780202132910521929 : Int) * 625320075297216400625 * 625320075297216400625 := rfl
  have hBridge6 : (q11EdgeS000G029082P07U * q11EdgeS000G029082P07U) = N3.frac (640747161909151283889766780202132910521929) (391025196569716388948447682550480500390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G029082P07U ^ 2) = (q11EdgeS000G029082P07U * q11EdgeS000G029082P07U) := pow_two q11EdgeS000G029082P07U
  have hBridge8 : (q11EdgeS000G029082P07U ^ 2) = N3.frac (640747161909151283889766780202132910521929) (391025196569716388948447682550480500390625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G029082Y = N3.frac (51822880910000000) (1000512120475546241) := rfl
  have hInt10 : (1000512120475546241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1000512120475546241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1001024503218473955708026067329230081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (51822880910000000 : Int) * (51822880910000000 : Int) * (1001024503218473955708026067329230081 : Int) = (2685610985812042428100000000000000 : Int) * 1000512120475546241 * 1000512120475546241 := rfl
  have hBridge14 : (q11EdgeS000G029082Y * q11EdgeS000G029082Y) = N3.frac (2685610985812042428100000000000000) (1001024503218473955708026067329230081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS000G029082Y ^ 2) = (q11EdgeS000G029082Y * q11EdgeS000G029082Y) := pow_two q11EdgeS000G029082Y
  have hBridge16 : (q11EdgeS000G029082Y ^ 2) = N3.frac (2685610985812042428100000000000000) (1001024503218473955708026067329230081) := hBridge15.trans hBridge14
  have hInt17 : (391025196569716388948447682550480500390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1001024503218473955708026067329230081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (391025196569716388948447682550480500390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((640747161909151283889766780202132910521929 : Int) * 1001024503218473955708026067329230081 + (2685610985812042428100000000000000 : Int) * 391025196569716388948447682550480500390625) * (391025196569716388948447682550480500390625 : Int) = (641796228700484112963243342702132910521929 : Int) * 391025196569716388948447682550480500390625 * 1001024503218473955708026067329230081 := rfl
  have hBridge21 : ((q11EdgeS000G029082P07U ^ 2) + (q11EdgeS000G029082Y ^ 2)) = N3.frac (641796228700484112963243342702132910521929) (391025196569716388948447682550480500390625) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS000G029082P07LogArgument = N3.frac (641796228700484112963243342702132910521929) (391025196569716388948447682550480500390625) := rfl
  have hInt23 : (391025196569716388948447682550480500390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (391025196569716388948447682550480500390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (641796228700484112963243342702132910521929 : Int) * 391025196569716388948447682550480500390625 = (641796228700484112963243342702132910521929 : Int) * 391025196569716388948447682550480500390625 := rfl
  have hBridge26 : ((q11EdgeS000G029082P07U ^ 2) + (q11EdgeS000G029082Y ^ 2)) = q11EdgeS000G029082P07LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS000G029082P07AtanArgument_exact : q11EdgeS000G029082P07U / q11EdgeS000G029082Y = q11EdgeS000G029082P07AtanArgument := by
  have hBridge1 : q11EdgeS000G029082P07U = N3.frac (800466839980989645923) (625320075297216400625) := rfl
  have hBridge2 : q11EdgeS000G029082Y = N3.frac (51822880910000000) (1000512120475546241) := rfl
  have hInt3 : (625320075297216400625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1000512120475546241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (32389300568750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (51822880910000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (800466839980989645923 : Int) * 1000512120475546241 * (32389300568750000000 : Int) = (800466839980989645923 : Int) * 625320075297216400625 * (51822880910000000 : Int) := rfl
  have hBridge8 : (q11EdgeS000G029082P07U / q11EdgeS000G029082Y) = N3.frac (800466839980989645923) (32389300568750000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS000G029082P07AtanArgument = N3.frac (800466839980989645923) (32389300568750000000) := rfl
  have hInt10 : (32389300568750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (32389300568750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (800466839980989645923 : Int) * 32389300568750000000 = (800466839980989645923 : Int) * 32389300568750000000 := rfl
  have hBridge13 : (q11EdgeS000G029082P07U / q11EdgeS000G029082Y) = q11EdgeS000G029082P07AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS000G029082P07LogK : Int := 1
def q11EdgeS000G029082P07LogDown : Rat := ((56395216209 : Rat) / 68719476736)
def q11EdgeS000G029082P07LogUp : Rat := ((902323459345 : Rat) / 1099511627776)
def q11EdgeS000G029082P07LogY : Rat := ((-12324260527 : Rat) / 125114692945)
theorem q11EdgeS000G029082P07LogK_exact : logRed q11EdgeS000G029082P07LogArgument = q11EdgeS000G029082P07LogK := by
  have hBridge1 : q11EdgeS000G029082P07LogArgument = N3.frac (641796228700484112963243342702132910521929) (391025196569716388948447682550480500390625) := rfl
  have hInt2 : (391025196569716388948447682550480500390625 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (4725931397946805038976520060441375389294 : Int) * 641796228700484112963243342702132910521929 + (-7756750651639129440285655095249609611773 : Int) * 391025196569716388948447682550480500390625 = 1 := rfl
  have hBridge4 : q11EdgeS000G029082P07LogArgument.num = (641796228700484112963243342702132910521929 : Int) ∧ q11EdgeS000G029082P07LogArgument.den = (391025196569716388948447682550480500390625 : Nat) := N3.canonical hInt2 (4725931397946805038976520060441375389294) (-7756750651639129440285655095249609611773) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 138 ≤ 641796228700484112963243342702132910521929 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (641796228700484112963243342702132910521929 : Nat) < 2 ^ (138 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 641796228700484112963243342702132910521929 = 138 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 138 ≤ 391025196569716388948447682550480500390625 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (391025196569716388948447682550480500390625 : Nat) < 2 ^ (138 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 391025196569716388948447682550480500390625 = 138 := N3.log2 hInt8 hInt9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : 0 ≤ (0 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 0 rfl
  have hInt13 : ((2 : Int) ^ 0) = 1 := rfl
  have hBridge14 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (0 : Int) = (1 : Rat) := hBridge14
  have hBridge16 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge15.trans hBridge11
  have hInt17 : (391025196569716388948447682550480500390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (391025196569716388948447682550480500390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (641796228700484112963243342702132910521929 : Int) * 1 * (391025196569716388948447682550480500390625 : Int) = (641796228700484112963243342702132910521929 : Int) * 391025196569716388948447682550480500390625 * (1 : Int) := rfl
  have hBridge22 : (q11EdgeS000G029082P07LogArgument / pow2z (0 : Int)) = N3.frac (641796228700484112963243342702132910521929) (391025196569716388948447682550480500390625) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (391025196569716388948447682550480500390625 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 391025196569716388948447682550480500390624 rfl
  have hInt41 : (4 : Int) * 391025196569716388948447682550480500390625 < (641796228700484112963243342702132910521929 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 361287899822586783095939297904476730003286 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS000G029082P07LogArgument / pow2z (0 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (138 : Int) - 138 = 0 := rfl
  have he : (Nat.log2 q11EdgeS000G029082P07LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS000G029082P07LogArgument.den : Int) = 0 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 641796228700484112963243342702132910521929 : Int) - (Nat.log2 391025196569716388948447682550480500390625 : Int)) = 0
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS000G029082P07LogArgument (0) he hBridge42
theorem q11EdgeS000G029082P07LogDown_exact : rdn (q11EdgeS000G029082P07LogArgument / pow2z q11EdgeS000G029082P07LogK) = q11EdgeS000G029082P07LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G029082P07LogK = pow2z (1 : Int) := by simp only [q11EdgeS000G029082P07LogK]
  have hBridge8 : pow2z q11EdgeS000G029082P07LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G029082P07LogArgument = N3.frac (641796228700484112963243342702132910521929) (391025196569716388948447682550480500390625) := rfl
  have hInt10 : (391025196569716388948447682550480500390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (782050393139432777896895365100961000781250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (641796228700484112963243342702132910521929 : Int) * 1 * (782050393139432777896895365100961000781250 : Int) = (641796228700484112963243342702132910521929 : Int) * 391025196569716388948447682550480500390625 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS000G029082P07LogArgument / pow2z q11EdgeS000G029082P07LogK) = N3.frac (641796228700484112963243342702132910521929) (782050393139432777896895365100961000781250) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (782050393139432777896895365100961000781250 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (902323459344 : Int) * 782050393139432777896895365100961000781250 ≤ (641796228700484112963243342702132910521929 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 59067513572903795318546711296925920999904 rfl
  have hInt18 : (641796228700484112963243342702132910521929 : Int) * 1099511627776 < ((902323459344 : Int)+1) * 782050393139432777896895365100961000781250 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 722982879566528982578348653804035079781345 rfl
  have hBridge19 : (rdn (q11EdgeS000G029082P07LogArgument / pow2z q11EdgeS000G029082P07LogK)) = N3.frac (902323459344) 1099511627776 := root129_rdn_cert (902323459344 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G029082P07LogDown = N3.frac (56395216209) (68719476736) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (902323459344 : Int) * 68719476736 = (56395216209 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS000G029082P07LogArgument / pow2z q11EdgeS000G029082P07LogK)) = q11EdgeS000G029082P07LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G029082P07LogUp_exact : rup (q11EdgeS000G029082P07LogArgument / pow2z q11EdgeS000G029082P07LogK) = q11EdgeS000G029082P07LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G029082P07LogK = pow2z (1 : Int) := by simp only [q11EdgeS000G029082P07LogK]
  have hBridge8 : pow2z q11EdgeS000G029082P07LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G029082P07LogArgument = N3.frac (641796228700484112963243342702132910521929) (391025196569716388948447682550480500390625) := rfl
  have hInt10 : (391025196569716388948447682550480500390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (782050393139432777896895365100961000781250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (641796228700484112963243342702132910521929 : Int) * 1 * (782050393139432777896895365100961000781250 : Int) = (641796228700484112963243342702132910521929 : Int) * 391025196569716388948447682550480500390625 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS000G029082P07LogArgument / pow2z q11EdgeS000G029082P07LogK) = N3.frac (641796228700484112963243342702132910521929) (782050393139432777896895365100961000781250) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (782050393139432777896895365100961000781250 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((902323459345 : Int)-1) * 782050393139432777896895365100961000781250 < (641796228700484112963243342702132910521929 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 59067513572903795318546711296925920999903 rfl
  have hInt18 : (641796228700484112963243342702132910521929 : Int) * 1099511627776 ≤ (902323459345 : Int) * 782050393139432777896895365100961000781250 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 722982879566528982578348653804035079781346 rfl
  have hBridge19 : (rup (q11EdgeS000G029082P07LogArgument / pow2z q11EdgeS000G029082P07LogK)) = N3.frac (902323459345) 1099511627776 := root129_rup_cert (902323459345 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G029082P07LogUp = N3.frac (902323459345) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (902323459345 : Int) * 1099511627776 = (902323459345 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS000G029082P07LogArgument / pow2z q11EdgeS000G029082P07LogK)) = q11EdgeS000G029082P07LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G029082P07LogY_exact : logCoordinate q11EdgeS000G029082P07LogDown = q11EdgeS000G029082P07LogY := by
  have hBridge1 : q11EdgeS000G029082P07LogDown = N3.frac (56395216209) (68719476736) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((56395216209 : Int) * 1 - (1 : Int) * 68719476736) * (68719476736 : Int) = (-12324260527 : Int) * 68719476736 * 1 := rfl
  have hBridge7 : (q11EdgeS000G029082P07LogDown - (1 : Rat)) = N3.frac (-12324260527) (68719476736) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((56395216209 : Int) * 1 + (1 : Int) * 68719476736) * (68719476736 : Int) = (125114692945 : Int) * 68719476736 * 1 := rfl
  have hBridge13 : (q11EdgeS000G029082P07LogDown + (1 : Rat)) = N3.frac (125114692945) (68719476736) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (125114692945 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (125114692945 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-12324260527 : Int) * 68719476736 * (125114692945 : Int) = (-12324260527 : Int) * 68719476736 * (125114692945 : Int) := rfl
  have hBridge19 : ((q11EdgeS000G029082P07LogDown - (1 : Rat)) / (q11EdgeS000G029082P07LogDown + (1 : Rat))) = N3.frac (-12324260527) (125114692945) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS000G029082P07LogDown = ((q11EdgeS000G029082P07LogDown - (1 : Rat)) / (q11EdgeS000G029082P07LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS000G029082P07LogDown = N3.frac (-12324260527) (125114692945) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS000G029082P07LogY = N3.frac (-12324260527) (125114692945) := rfl
  have hInt23 : (125114692945 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (125114692945 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-12324260527 : Int) * 125114692945 = (-12324260527 : Int) * 125114692945 := rfl
  have hBridge26 : logCoordinate q11EdgeS000G029082P07LogDown = q11EdgeS000G029082P07LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS000G029082P07LogH0 : Rat := ((653471979873004234281315036169507174501220388141410027805371980628065531736115810956674024669202297565435089154812 : Rat) / 651352941461932937051145622851108324255781483620273465054703841098960910683529413884875577116670504802055595703125)
def q11EdgeS000G029082P07LogH1 : Rat := ((13951377437683266793520428451993963460567414640343298415751867798459786069695157753588946503 : Rat) / 41610194889812511232167309060821198005198370025610278431540281778090876236215169069583203125)
def q11EdgeS000G029082P07LogH2 : Rat := ((535347077708824563552450126305943045679472468819227908966078725131232 : Rat) / 2658172257397210256419582975597236494438550927721879378669835202703125)
def q11EdgeS000G029082P07LogH3 : Rat := ((24443280282480704944847227172977958826001047983 : Rat) / 169811263050011115226764533083192399559181883125)
def q11EdgeS000G029082P07LogH4 : Rat := ((173557536875774293362836 : Rat) / 1549714952681441644529475)
def q11EdgeS000G029082P07LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G029082P07LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G029082P07LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G029082P07LogP1 : Rat := ((151887397537370317729 : Rat) / 15653686390721632773025)
def q11EdgeS000G029082P07LogP2 : Rat := ((23069781530675166858608381202166411717441 : Rat) / 245037897619063658335879557118603751167650625)
def q11EdgeS000G029082P07LogP3 : Rat := ((3504009078449942577772224437881263661982928638810098740811489 : Rat) / 3835746403170577570591028824815637077111906100608772552193124390625)
def q11EdgeS000G029082P07LogP4 : Rat := ((532214819873081044749239358608838871864627967001407495866150972747865663223588481 : Rat) / 60043571269570723278740705715470704192205440152395784172496799102584236993095482062890625)
def q11EdgeS000G029082P07LogP5 : Rat := ((80836723921342597112282548380112098706638794282906729187323605103487055174512475031343009402514479649 : Rat) / 939903234432803660968464102238251550152642833506888116962054604760405354521687465923341381120736659166025390625)
def q11EdgeS000G029082P07LogP6 : Rat := ((12278079621859615838387639216471104152201085829472683535489565552888808067254645341504505362561421764908324033506234397121 : Rat) / 14712950469436023014683131505300531535194184120761966997717611370256534512093985726864341309510124421293170985305749280254277587890625)
theorem q11EdgeS000G029082P07LogH6_exact : hsum (q11EdgeS000G029082P07LogY ^ 2) 6 0 = q11EdgeS000G029082P07LogH6 := by
  have hBridge1 : q11EdgeS000G029082P07LogY = N3.frac (-12324260527) (125114692945) := rfl
  have hInt2 : (125114692945 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (125114692945 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (15653686390721632773025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-12324260527 : Int) * (-12324260527 : Int) * (15653686390721632773025 : Int) = (151887397537370317729 : Int) * 125114692945 * 125114692945 := rfl
  have hBridge6 : (q11EdgeS000G029082P07LogY * q11EdgeS000G029082P07LogY) = N3.frac (151887397537370317729) (15653686390721632773025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G029082P07LogY ^ 2) = (q11EdgeS000G029082P07LogY * q11EdgeS000G029082P07LogY) := pow_two q11EdgeS000G029082P07LogY
  have hBridge8 : (q11EdgeS000G029082P07LogY ^ 2) = N3.frac (151887397537370317729) (15653686390721632773025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G029082P07LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS000G029082P07LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS000G029082P07LogH5_exact : hsum (q11EdgeS000G029082P07LogY ^ 2) 5 1 = q11EdgeS000G029082P07LogH5 := by
  have hBridge1 : q11EdgeS000G029082P07LogY = N3.frac (-12324260527) (125114692945) := rfl
  have hInt2 : (125114692945 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (125114692945 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (15653686390721632773025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-12324260527 : Int) * (-12324260527 : Int) * (15653686390721632773025 : Int) = (151887397537370317729 : Int) * 125114692945 * 125114692945 := rfl
  have hBridge6 : (q11EdgeS000G029082P07LogY * q11EdgeS000G029082P07LogY) = N3.frac (151887397537370317729) (15653686390721632773025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G029082P07LogY ^ 2) = (q11EdgeS000G029082P07LogY * q11EdgeS000G029082P07LogY) := pow_two q11EdgeS000G029082P07LogY
  have hBridge8 : (q11EdgeS000G029082P07LogY ^ 2) = N3.frac (151887397537370317729) (15653686390721632773025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G029082P07LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G029082P07LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (15653686390721632773025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (151887397537370317729 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 15653686390721632773025 * 1 := rfl
  have hBridge23 : ((q11EdgeS000G029082P07LogY ^ 2) * q11EdgeS000G029082P07LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G029082P07LogY ^ 2) * q11EdgeS000G029082P07LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G029082P07LogY ^ 2) * q11EdgeS000G029082P07LogH6)) = q11EdgeS000G029082P07LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G029082P07LogY ^ 2) 5 0 q11EdgeS000G029082P07LogH6 q11EdgeS000G029082P07LogH5 q11EdgeS000G029082P07LogH6_exact hBridge32
theorem q11EdgeS000G029082P07LogH4_exact : hsum (q11EdgeS000G029082P07LogY ^ 2) 4 2 = q11EdgeS000G029082P07LogH4 := by
  have hBridge1 : q11EdgeS000G029082P07LogY = N3.frac (-12324260527) (125114692945) := rfl
  have hInt2 : (125114692945 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (125114692945 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (15653686390721632773025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-12324260527 : Int) * (-12324260527 : Int) * (15653686390721632773025 : Int) = (151887397537370317729 : Int) * 125114692945 * 125114692945 := rfl
  have hBridge6 : (q11EdgeS000G029082P07LogY * q11EdgeS000G029082P07LogY) = N3.frac (151887397537370317729) (15653686390721632773025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G029082P07LogY ^ 2) = (q11EdgeS000G029082P07LogY * q11EdgeS000G029082P07LogY) := pow_two q11EdgeS000G029082P07LogY
  have hBridge8 : (q11EdgeS000G029082P07LogY ^ 2) = N3.frac (151887397537370317729) (15653686390721632773025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G029082P07LogH4 = N3.frac (173557536875774293362836) (1549714952681441644529475) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G029082P07LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (15653686390721632773025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (172190550297937960503275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (151887397537370317729 : Int) * (1 : Int) * (172190550297937960503275 : Int) = (151887397537370317729 : Int) * 15653686390721632773025 * 11 := rfl
  have hBridge23 : ((q11EdgeS000G029082P07LogY ^ 2) * q11EdgeS000G029082P07LogH5) = N3.frac (151887397537370317729) (172190550297937960503275) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (172190550297937960503275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1549714952681441644529475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 172190550297937960503275 + (151887397537370317729 : Int) * 9) * (1549714952681441644529475 : Int) = (173557536875774293362836 : Int) * 9 * 172190550297937960503275 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G029082P07LogY ^ 2) * q11EdgeS000G029082P07LogH5)) = N3.frac (173557536875774293362836) (1549714952681441644529475) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1549714952681441644529475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1549714952681441644529475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (173557536875774293362836 : Int) * 1549714952681441644529475 = (173557536875774293362836 : Int) * 1549714952681441644529475 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G029082P07LogY ^ 2) * q11EdgeS000G029082P07LogH5)) = q11EdgeS000G029082P07LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G029082P07LogY ^ 2) 4 1 q11EdgeS000G029082P07LogH5 q11EdgeS000G029082P07LogH4 q11EdgeS000G029082P07LogH5_exact hBridge32
theorem q11EdgeS000G029082P07LogH3_exact : hsum (q11EdgeS000G029082P07LogY ^ 2) 3 3 = q11EdgeS000G029082P07LogH3 := by
  have hBridge1 : q11EdgeS000G029082P07LogY = N3.frac (-12324260527) (125114692945) := rfl
  have hInt2 : (125114692945 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (125114692945 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (15653686390721632773025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-12324260527 : Int) * (-12324260527 : Int) * (15653686390721632773025 : Int) = (151887397537370317729 : Int) * 125114692945 * 125114692945 := rfl
  have hBridge6 : (q11EdgeS000G029082P07LogY * q11EdgeS000G029082P07LogY) = N3.frac (151887397537370317729) (15653686390721632773025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G029082P07LogY ^ 2) = (q11EdgeS000G029082P07LogY * q11EdgeS000G029082P07LogY) := pow_two q11EdgeS000G029082P07LogY
  have hBridge8 : (q11EdgeS000G029082P07LogY ^ 2) = N3.frac (151887397537370317729) (15653686390721632773025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G029082P07LogH3 = N3.frac (24443280282480704944847227172977958826001047983) (169811263050011115226764533083192399559181883125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G029082P07LogH4 = N3.frac (173557536875774293362836) (1549714952681441644529475) := rfl
  have hInt19 : (15653686390721632773025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1549714952681441644529475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (24258751864287302175252076154741771365597411875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (151887397537370317729 : Int) * (173557536875774293362836 : Int) * (24258751864287302175252076154741771365597411875 : Int) = (26361202599057538513593002605169637200519444 : Int) * 15653686390721632773025 * 1549714952681441644529475 := rfl
  have hBridge23 : ((q11EdgeS000G029082P07LogY ^ 2) * q11EdgeS000G029082P07LogH4) = N3.frac (26361202599057538513593002605169637200519444) (24258751864287302175252076154741771365597411875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (24258751864287302175252076154741771365597411875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (169811263050011115226764533083192399559181883125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 24258751864287302175252076154741771365597411875 + (26361202599057538513593002605169637200519444 : Int) * 7) * (169811263050011115226764533083192399559181883125 : Int) = (24443280282480704944847227172977958826001047983 : Int) * 7 * 24258751864287302175252076154741771365597411875 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G029082P07LogY ^ 2) * q11EdgeS000G029082P07LogH4)) = N3.frac (24443280282480704944847227172977958826001047983) (169811263050011115226764533083192399559181883125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (169811263050011115226764533083192399559181883125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (169811263050011115226764533083192399559181883125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (24443280282480704944847227172977958826001047983 : Int) * 169811263050011115226764533083192399559181883125 = (24443280282480704944847227172977958826001047983 : Int) * 169811263050011115226764533083192399559181883125 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G029082P07LogY ^ 2) * q11EdgeS000G029082P07LogH4)) = q11EdgeS000G029082P07LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G029082P07LogY ^ 2) 3 2 q11EdgeS000G029082P07LogH4 q11EdgeS000G029082P07LogH3 q11EdgeS000G029082P07LogH4_exact hBridge32
theorem q11EdgeS000G029082P07LogH2_exact : hsum (q11EdgeS000G029082P07LogY ^ 2) 2 4 = q11EdgeS000G029082P07LogH2 := by
  have hBridge1 : q11EdgeS000G029082P07LogY = N3.frac (-12324260527) (125114692945) := rfl
  have hInt2 : (125114692945 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (125114692945 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (15653686390721632773025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-12324260527 : Int) * (-12324260527 : Int) * (15653686390721632773025 : Int) = (151887397537370317729 : Int) * 125114692945 * 125114692945 := rfl
  have hBridge6 : (q11EdgeS000G029082P07LogY * q11EdgeS000G029082P07LogY) = N3.frac (151887397537370317729) (15653686390721632773025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G029082P07LogY ^ 2) = (q11EdgeS000G029082P07LogY * q11EdgeS000G029082P07LogY) := pow_two q11EdgeS000G029082P07LogY
  have hBridge8 : (q11EdgeS000G029082P07LogY ^ 2) = N3.frac (151887397537370317729) (15653686390721632773025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G029082P07LogH2 = N3.frac (535347077708824563552450126305943045679472468819227908966078725131232) (2658172257397210256419582975597236494438550927721879378669835202703125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G029082P07LogH3 = N3.frac (24443280282480704944847227172977958826001047983) (169811263050011115226764533083192399559181883125) := rfl
  have hInt19 : (15653686390721632773025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (169811263050011115226764533083192399559181883125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2658172257397210256419582975597236494438550927721879378669835202703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (151887397537370317729 : Int) * (24443280282480704944847227172977958826001047983 : Int) * (2658172257397210256419582975597236494438550927721879378669835202703125 : Int) = (3712626229382512268533531186495746791762283274852033232111684590607 : Int) * 15653686390721632773025 * 169811263050011115226764533083192399559181883125 := rfl
  have hBridge23 : ((q11EdgeS000G029082P07LogY ^ 2) * q11EdgeS000G029082P07LogH3) = N3.frac (3712626229382512268533531186495746791762283274852033232111684590607) (2658172257397210256419582975597236494438550927721879378669835202703125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2658172257397210256419582975597236494438550927721879378669835202703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2658172257397210256419582975597236494438550927721879378669835202703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2658172257397210256419582975597236494438550927721879378669835202703125 + (3712626229382512268533531186495746791762283274852033232111684590607 : Int) * 5) * (2658172257397210256419582975597236494438550927721879378669835202703125 : Int) = (535347077708824563552450126305943045679472468819227908966078725131232 : Int) * 5 * 2658172257397210256419582975597236494438550927721879378669835202703125 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G029082P07LogY ^ 2) * q11EdgeS000G029082P07LogH3)) = N3.frac (535347077708824563552450126305943045679472468819227908966078725131232) (2658172257397210256419582975597236494438550927721879378669835202703125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2658172257397210256419582975597236494438550927721879378669835202703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2658172257397210256419582975597236494438550927721879378669835202703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (535347077708824563552450126305943045679472468819227908966078725131232 : Int) * 2658172257397210256419582975597236494438550927721879378669835202703125 = (535347077708824563552450126305943045679472468819227908966078725131232 : Int) * 2658172257397210256419582975597236494438550927721879378669835202703125 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G029082P07LogY ^ 2) * q11EdgeS000G029082P07LogH3)) = q11EdgeS000G029082P07LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G029082P07LogY ^ 2) 2 3 q11EdgeS000G029082P07LogH3 q11EdgeS000G029082P07LogH2 q11EdgeS000G029082P07LogH3_exact hBridge32
theorem q11EdgeS000G029082P07LogH1_exact : hsum (q11EdgeS000G029082P07LogY ^ 2) 1 5 = q11EdgeS000G029082P07LogH1 := by
  have hBridge1 : q11EdgeS000G029082P07LogY = N3.frac (-12324260527) (125114692945) := rfl
  have hInt2 : (125114692945 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (125114692945 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (15653686390721632773025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-12324260527 : Int) * (-12324260527 : Int) * (15653686390721632773025 : Int) = (151887397537370317729 : Int) * 125114692945 * 125114692945 := rfl
  have hBridge6 : (q11EdgeS000G029082P07LogY * q11EdgeS000G029082P07LogY) = N3.frac (151887397537370317729) (15653686390721632773025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G029082P07LogY ^ 2) = (q11EdgeS000G029082P07LogY * q11EdgeS000G029082P07LogY) := pow_two q11EdgeS000G029082P07LogY
  have hBridge8 : (q11EdgeS000G029082P07LogY ^ 2) = N3.frac (151887397537370317729) (15653686390721632773025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G029082P07LogH1 = N3.frac (13951377437683266793520428451993963460567414640343298415751867798459786069695157753588946503) (41610194889812511232167309060821198005198370025610278431540281778090876236215169069583203125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G029082P07LogH2 = N3.frac (535347077708824563552450126305943045679472468819227908966078725131232) (2658172257397210256419582975597236494438550927721879378669835202703125) := rfl
  have hInt19 : (15653686390721632773025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2658172257397210256419582975597236494438550927721879378669835202703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (41610194889812511232167309060821198005198370025610278431540281778090876236215169069583203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (151887397537370317729 : Int) * (535347077708824563552450126305943045679472468819227908966078725131232 : Int) * (41610194889812511232167309060821198005198370025610278431540281778090876236215169069583203125 : Int) = (81312474412429716131325431720230792167957965139872271905107205762827324290101397061212128 : Int) * 15653686390721632773025 * 2658172257397210256419582975597236494438550927721879378669835202703125 := rfl
  have hBridge23 : ((q11EdgeS000G029082P07LogY ^ 2) * q11EdgeS000G029082P07LogH2) = N3.frac (81312474412429716131325431720230792167957965139872271905107205762827324290101397061212128) (41610194889812511232167309060821198005198370025610278431540281778090876236215169069583203125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (41610194889812511232167309060821198005198370025610278431540281778090876236215169069583203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (41610194889812511232167309060821198005198370025610278431540281778090876236215169069583203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 41610194889812511232167309060821198005198370025610278431540281778090876236215169069583203125 + (81312474412429716131325431720230792167957965139872271905107205762827324290101397061212128 : Int) * 3) * (41610194889812511232167309060821198005198370025610278431540281778090876236215169069583203125 : Int) = (13951377437683266793520428451993963460567414640343298415751867798459786069695157753588946503 : Int) * 3 * 41610194889812511232167309060821198005198370025610278431540281778090876236215169069583203125 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G029082P07LogY ^ 2) * q11EdgeS000G029082P07LogH2)) = N3.frac (13951377437683266793520428451993963460567414640343298415751867798459786069695157753588946503) (41610194889812511232167309060821198005198370025610278431540281778090876236215169069583203125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (41610194889812511232167309060821198005198370025610278431540281778090876236215169069583203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (41610194889812511232167309060821198005198370025610278431540281778090876236215169069583203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (13951377437683266793520428451993963460567414640343298415751867798459786069695157753588946503 : Int) * 41610194889812511232167309060821198005198370025610278431540281778090876236215169069583203125 = (13951377437683266793520428451993963460567414640343298415751867798459786069695157753588946503 : Int) * 41610194889812511232167309060821198005198370025610278431540281778090876236215169069583203125 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G029082P07LogY ^ 2) * q11EdgeS000G029082P07LogH2)) = q11EdgeS000G029082P07LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G029082P07LogY ^ 2) 1 4 q11EdgeS000G029082P07LogH2 q11EdgeS000G029082P07LogH1 q11EdgeS000G029082P07LogH2_exact hBridge32
theorem q11EdgeS000G029082P07LogH0_exact : hsum (q11EdgeS000G029082P07LogY ^ 2) 0 6 = q11EdgeS000G029082P07LogH0 := by
  have hBridge1 : q11EdgeS000G029082P07LogY = N3.frac (-12324260527) (125114692945) := rfl
  have hInt2 : (125114692945 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (125114692945 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (15653686390721632773025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-12324260527 : Int) * (-12324260527 : Int) * (15653686390721632773025 : Int) = (151887397537370317729 : Int) * 125114692945 * 125114692945 := rfl
  have hBridge6 : (q11EdgeS000G029082P07LogY * q11EdgeS000G029082P07LogY) = N3.frac (151887397537370317729) (15653686390721632773025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G029082P07LogY ^ 2) = (q11EdgeS000G029082P07LogY * q11EdgeS000G029082P07LogY) := pow_two q11EdgeS000G029082P07LogY
  have hBridge8 : (q11EdgeS000G029082P07LogY ^ 2) = N3.frac (151887397537370317729) (15653686390721632773025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G029082P07LogH0 = N3.frac (653471979873004234281315036169507174501220388141410027805371980628065531736115810956674024669202297565435089154812) (651352941461932937051145622851108324255781483620273465054703841098960910683529413884875577116670504802055595703125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G029082P07LogH1 = N3.frac (13951377437683266793520428451993963460567414640343298415751867798459786069695157753588946503) (41610194889812511232167309060821198005198370025610278431540281778090876236215169069583203125) := rfl
  have hInt19 : (15653686390721632773025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (41610194889812511232167309060821198005198370025610278431540281778090876236215169069583203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (651352941461932937051145622851108324255781483620273465054703841098960910683529413884875577116670504802055595703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (151887397537370317729 : Int) * (13951377437683266793520428451993963460567414640343298415751867798459786069695157753588946503 : Int) * (651352941461932937051145622851108324255781483620273465054703841098960910683529413884875577116670504802055595703125 : Int) = (2119038411071297230169413318398850245438904521136562750668139529104621052586397071798447552531792763379493451687 : Int) * 15653686390721632773025 * 41610194889812511232167309060821198005198370025610278431540281778090876236215169069583203125 := rfl
  have hBridge23 : ((q11EdgeS000G029082P07LogY ^ 2) * q11EdgeS000G029082P07LogH1) = N3.frac (2119038411071297230169413318398850245438904521136562750668139529104621052586397071798447552531792763379493451687) (651352941461932937051145622851108324255781483620273465054703841098960910683529413884875577116670504802055595703125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (651352941461932937051145622851108324255781483620273465054703841098960910683529413884875577116670504802055595703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (651352941461932937051145622851108324255781483620273465054703841098960910683529413884875577116670504802055595703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 651352941461932937051145622851108324255781483620273465054703841098960910683529413884875577116670504802055595703125 + (2119038411071297230169413318398850245438904521136562750668139529104621052586397071798447552531792763379493451687 : Int) * 1) * (651352941461932937051145622851108324255781483620273465054703841098960910683529413884875577116670504802055595703125 : Int) = (653471979873004234281315036169507174501220388141410027805371980628065531736115810956674024669202297565435089154812 : Int) * 1 * 651352941461932937051145622851108324255781483620273465054703841098960910683529413884875577116670504802055595703125 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G029082P07LogY ^ 2) * q11EdgeS000G029082P07LogH1)) = N3.frac (653471979873004234281315036169507174501220388141410027805371980628065531736115810956674024669202297565435089154812) (651352941461932937051145622851108324255781483620273465054703841098960910683529413884875577116670504802055595703125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (651352941461932937051145622851108324255781483620273465054703841098960910683529413884875577116670504802055595703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (651352941461932937051145622851108324255781483620273465054703841098960910683529413884875577116670504802055595703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (653471979873004234281315036169507174501220388141410027805371980628065531736115810956674024669202297565435089154812 : Int) * 651352941461932937051145622851108324255781483620273465054703841098960910683529413884875577116670504802055595703125 = (653471979873004234281315036169507174501220388141410027805371980628065531736115810956674024669202297565435089154812 : Int) * 651352941461932937051145622851108324255781483620273465054703841098960910683529413884875577116670504802055595703125 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G029082P07LogY ^ 2) * q11EdgeS000G029082P07LogH1)) = q11EdgeS000G029082P07LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G029082P07LogY ^ 2) 0 5 q11EdgeS000G029082P07LogH1 q11EdgeS000G029082P07LogH0 q11EdgeS000G029082P07LogH1_exact hBridge32
theorem q11EdgeS000G029082P07LogP0_exact : (q11EdgeS000G029082P07LogY ^ 2) ^ (0 : Nat) = q11EdgeS000G029082P07LogP0 := by
  have hBridge1 : q11EdgeS000G029082P07LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G029082P07LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS000G029082P07LogP1_exact : (q11EdgeS000G029082P07LogY ^ 2) ^ (1 : Nat) = q11EdgeS000G029082P07LogP1 := by
  have hBridge1 : q11EdgeS000G029082P07LogP1 = N3.frac (151887397537370317729) (15653686390721632773025) := rfl
  have hBridge2 : q11EdgeS000G029082P07LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G029082P07LogY = N3.frac (-12324260527) (125114692945) := rfl
  have hInt4 : (125114692945 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (125114692945 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (15653686390721632773025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-12324260527 : Int) * (-12324260527 : Int) * (15653686390721632773025 : Int) = (151887397537370317729 : Int) * 125114692945 * 125114692945 := rfl
  have hBridge8 : (q11EdgeS000G029082P07LogY * q11EdgeS000G029082P07LogY) = N3.frac (151887397537370317729) (15653686390721632773025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G029082P07LogY ^ 2) = (q11EdgeS000G029082P07LogY * q11EdgeS000G029082P07LogY) := pow_two q11EdgeS000G029082P07LogY
  have hBridge10 : (q11EdgeS000G029082P07LogY ^ 2) = N3.frac (151887397537370317729) (15653686390721632773025) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (15653686390721632773025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (15653686390721632773025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (151887397537370317729 : Int) * (15653686390721632773025 : Int) = (151887397537370317729 : Int) * 1 * 15653686390721632773025 := rfl
  have hBridge15 : (q11EdgeS000G029082P07LogP0 * (q11EdgeS000G029082P07LogY ^ 2)) = N3.frac (151887397537370317729) (15653686390721632773025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (15653686390721632773025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (15653686390721632773025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (151887397537370317729 : Int) * 15653686390721632773025 = (151887397537370317729 : Int) * 15653686390721632773025 := rfl
  have hBridge19 : (q11EdgeS000G029082P07LogP0 * (q11EdgeS000G029082P07LogY ^ 2)) = q11EdgeS000G029082P07LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G029082P07LogY ^ 2) 0 q11EdgeS000G029082P07LogP0 q11EdgeS000G029082P07LogP1 q11EdgeS000G029082P07LogP0_exact hBridge19
theorem q11EdgeS000G029082P07LogP2_exact : (q11EdgeS000G029082P07LogY ^ 2) ^ (2 : Nat) = q11EdgeS000G029082P07LogP2 := by
  have hBridge1 : q11EdgeS000G029082P07LogP2 = N3.frac (23069781530675166858608381202166411717441) (245037897619063658335879557118603751167650625) := rfl
  have hBridge2 : q11EdgeS000G029082P07LogP1 = N3.frac (151887397537370317729) (15653686390721632773025) := rfl
  have hBridge3 : q11EdgeS000G029082P07LogY = N3.frac (-12324260527) (125114692945) := rfl
  have hInt4 : (125114692945 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (125114692945 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (15653686390721632773025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-12324260527 : Int) * (-12324260527 : Int) * (15653686390721632773025 : Int) = (151887397537370317729 : Int) * 125114692945 * 125114692945 := rfl
  have hBridge8 : (q11EdgeS000G029082P07LogY * q11EdgeS000G029082P07LogY) = N3.frac (151887397537370317729) (15653686390721632773025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G029082P07LogY ^ 2) = (q11EdgeS000G029082P07LogY * q11EdgeS000G029082P07LogY) := pow_two q11EdgeS000G029082P07LogY
  have hBridge10 : (q11EdgeS000G029082P07LogY ^ 2) = N3.frac (151887397537370317729) (15653686390721632773025) := hBridge9.trans hBridge8
  have hInt11 : (15653686390721632773025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (15653686390721632773025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (245037897619063658335879557118603751167650625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (151887397537370317729 : Int) * (151887397537370317729 : Int) * (245037897619063658335879557118603751167650625 : Int) = (23069781530675166858608381202166411717441 : Int) * 15653686390721632773025 * 15653686390721632773025 := rfl
  have hBridge15 : (q11EdgeS000G029082P07LogP1 * (q11EdgeS000G029082P07LogY ^ 2)) = N3.frac (23069781530675166858608381202166411717441) (245037897619063658335879557118603751167650625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (245037897619063658335879557118603751167650625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (245037897619063658335879557118603751167650625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (23069781530675166858608381202166411717441 : Int) * 245037897619063658335879557118603751167650625 = (23069781530675166858608381202166411717441 : Int) * 245037897619063658335879557118603751167650625 := rfl
  have hBridge19 : (q11EdgeS000G029082P07LogP1 * (q11EdgeS000G029082P07LogY ^ 2)) = q11EdgeS000G029082P07LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G029082P07LogY ^ 2) 1 q11EdgeS000G029082P07LogP1 q11EdgeS000G029082P07LogP2 q11EdgeS000G029082P07LogP1_exact hBridge19
theorem q11EdgeS000G029082P07LogP3_exact : (q11EdgeS000G029082P07LogY ^ 2) ^ (3 : Nat) = q11EdgeS000G029082P07LogP3 := by
  have hBridge1 : q11EdgeS000G029082P07LogP3 = N3.frac (3504009078449942577772224437881263661982928638810098740811489) (3835746403170577570591028824815637077111906100608772552193124390625) := rfl
  have hBridge2 : q11EdgeS000G029082P07LogP2 = N3.frac (23069781530675166858608381202166411717441) (245037897619063658335879557118603751167650625) := rfl
  have hBridge3 : q11EdgeS000G029082P07LogY = N3.frac (-12324260527) (125114692945) := rfl
  have hInt4 : (125114692945 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (125114692945 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (15653686390721632773025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-12324260527 : Int) * (-12324260527 : Int) * (15653686390721632773025 : Int) = (151887397537370317729 : Int) * 125114692945 * 125114692945 := rfl
  have hBridge8 : (q11EdgeS000G029082P07LogY * q11EdgeS000G029082P07LogY) = N3.frac (151887397537370317729) (15653686390721632773025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G029082P07LogY ^ 2) = (q11EdgeS000G029082P07LogY * q11EdgeS000G029082P07LogY) := pow_two q11EdgeS000G029082P07LogY
  have hBridge10 : (q11EdgeS000G029082P07LogY ^ 2) = N3.frac (151887397537370317729) (15653686390721632773025) := hBridge9.trans hBridge8
  have hInt11 : (245037897619063658335879557118603751167650625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (15653686390721632773025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3835746403170577570591028824815637077111906100608772552193124390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (23069781530675166858608381202166411717441 : Int) * (151887397537370317729 : Int) * (3835746403170577570591028824815637077111906100608772552193124390625 : Int) = (3504009078449942577772224437881263661982928638810098740811489 : Int) * 245037897619063658335879557118603751167650625 * 15653686390721632773025 := rfl
  have hBridge15 : (q11EdgeS000G029082P07LogP2 * (q11EdgeS000G029082P07LogY ^ 2)) = N3.frac (3504009078449942577772224437881263661982928638810098740811489) (3835746403170577570591028824815637077111906100608772552193124390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3835746403170577570591028824815637077111906100608772552193124390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3835746403170577570591028824815637077111906100608772552193124390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3504009078449942577772224437881263661982928638810098740811489 : Int) * 3835746403170577570591028824815637077111906100608772552193124390625 = (3504009078449942577772224437881263661982928638810098740811489 : Int) * 3835746403170577570591028824815637077111906100608772552193124390625 := rfl
  have hBridge19 : (q11EdgeS000G029082P07LogP2 * (q11EdgeS000G029082P07LogY ^ 2)) = q11EdgeS000G029082P07LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G029082P07LogY ^ 2) 2 q11EdgeS000G029082P07LogP2 q11EdgeS000G029082P07LogP3 q11EdgeS000G029082P07LogP2_exact hBridge19
theorem q11EdgeS000G029082P07LogP4_exact : (q11EdgeS000G029082P07LogY ^ 2) ^ (4 : Nat) = q11EdgeS000G029082P07LogP4 := by
  have hBridge1 : q11EdgeS000G029082P07LogP4 = N3.frac (532214819873081044749239358608838871864627967001407495866150972747865663223588481) (60043571269570723278740705715470704192205440152395784172496799102584236993095482062890625) := rfl
  have hBridge2 : q11EdgeS000G029082P07LogP3 = N3.frac (3504009078449942577772224437881263661982928638810098740811489) (3835746403170577570591028824815637077111906100608772552193124390625) := rfl
  have hBridge3 : q11EdgeS000G029082P07LogY = N3.frac (-12324260527) (125114692945) := rfl
  have hInt4 : (125114692945 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (125114692945 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (15653686390721632773025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-12324260527 : Int) * (-12324260527 : Int) * (15653686390721632773025 : Int) = (151887397537370317729 : Int) * 125114692945 * 125114692945 := rfl
  have hBridge8 : (q11EdgeS000G029082P07LogY * q11EdgeS000G029082P07LogY) = N3.frac (151887397537370317729) (15653686390721632773025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G029082P07LogY ^ 2) = (q11EdgeS000G029082P07LogY * q11EdgeS000G029082P07LogY) := pow_two q11EdgeS000G029082P07LogY
  have hBridge10 : (q11EdgeS000G029082P07LogY ^ 2) = N3.frac (151887397537370317729) (15653686390721632773025) := hBridge9.trans hBridge8
  have hInt11 : (3835746403170577570591028824815637077111906100608772552193124390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (15653686390721632773025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (60043571269570723278740705715470704192205440152395784172496799102584236993095482062890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3504009078449942577772224437881263661982928638810098740811489 : Int) * (151887397537370317729 : Int) * (60043571269570723278740705715470704192205440152395784172496799102584236993095482062890625 : Int) = (532214819873081044749239358608838871864627967001407495866150972747865663223588481 : Int) * 3835746403170577570591028824815637077111906100608772552193124390625 * 15653686390721632773025 := rfl
  have hBridge15 : (q11EdgeS000G029082P07LogP3 * (q11EdgeS000G029082P07LogY ^ 2)) = N3.frac (532214819873081044749239358608838871864627967001407495866150972747865663223588481) (60043571269570723278740705715470704192205440152395784172496799102584236993095482062890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (60043571269570723278740705715470704192205440152395784172496799102584236993095482062890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (60043571269570723278740705715470704192205440152395784172496799102584236993095482062890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (532214819873081044749239358608838871864627967001407495866150972747865663223588481 : Int) * 60043571269570723278740705715470704192205440152395784172496799102584236993095482062890625 = (532214819873081044749239358608838871864627967001407495866150972747865663223588481 : Int) * 60043571269570723278740705715470704192205440152395784172496799102584236993095482062890625 := rfl
  have hBridge19 : (q11EdgeS000G029082P07LogP3 * (q11EdgeS000G029082P07LogY ^ 2)) = q11EdgeS000G029082P07LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G029082P07LogY ^ 2) 3 q11EdgeS000G029082P07LogP3 q11EdgeS000G029082P07LogP4 q11EdgeS000G029082P07LogP3_exact hBridge19
theorem q11EdgeS000G029082P07LogP5_exact : (q11EdgeS000G029082P07LogY ^ 2) ^ (5 : Nat) = q11EdgeS000G029082P07LogP5 := by
  have hBridge1 : q11EdgeS000G029082P07LogP5 = N3.frac (80836723921342597112282548380112098706638794282906729187323605103487055174512475031343009402514479649) (939903234432803660968464102238251550152642833506888116962054604760405354521687465923341381120736659166025390625) := rfl
  have hBridge2 : q11EdgeS000G029082P07LogP4 = N3.frac (532214819873081044749239358608838871864627967001407495866150972747865663223588481) (60043571269570723278740705715470704192205440152395784172496799102584236993095482062890625) := rfl
  have hBridge3 : q11EdgeS000G029082P07LogY = N3.frac (-12324260527) (125114692945) := rfl
  have hInt4 : (125114692945 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (125114692945 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (15653686390721632773025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-12324260527 : Int) * (-12324260527 : Int) * (15653686390721632773025 : Int) = (151887397537370317729 : Int) * 125114692945 * 125114692945 := rfl
  have hBridge8 : (q11EdgeS000G029082P07LogY * q11EdgeS000G029082P07LogY) = N3.frac (151887397537370317729) (15653686390721632773025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G029082P07LogY ^ 2) = (q11EdgeS000G029082P07LogY * q11EdgeS000G029082P07LogY) := pow_two q11EdgeS000G029082P07LogY
  have hBridge10 : (q11EdgeS000G029082P07LogY ^ 2) = N3.frac (151887397537370317729) (15653686390721632773025) := hBridge9.trans hBridge8
  have hInt11 : (60043571269570723278740705715470704192205440152395784172496799102584236993095482062890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (15653686390721632773025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (939903234432803660968464102238251550152642833506888116962054604760405354521687465923341381120736659166025390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (532214819873081044749239358608838871864627967001407495866150972747865663223588481 : Int) * (151887397537370317729 : Int) * (939903234432803660968464102238251550152642833506888116962054604760405354521687465923341381120736659166025390625 : Int) = (80836723921342597112282548380112098706638794282906729187323605103487055174512475031343009402514479649 : Int) * 60043571269570723278740705715470704192205440152395784172496799102584236993095482062890625 * 15653686390721632773025 := rfl
  have hBridge15 : (q11EdgeS000G029082P07LogP4 * (q11EdgeS000G029082P07LogY ^ 2)) = N3.frac (80836723921342597112282548380112098706638794282906729187323605103487055174512475031343009402514479649) (939903234432803660968464102238251550152642833506888116962054604760405354521687465923341381120736659166025390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (939903234432803660968464102238251550152642833506888116962054604760405354521687465923341381120736659166025390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (939903234432803660968464102238251550152642833506888116962054604760405354521687465923341381120736659166025390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (80836723921342597112282548380112098706638794282906729187323605103487055174512475031343009402514479649 : Int) * 939903234432803660968464102238251550152642833506888116962054604760405354521687465923341381120736659166025390625 = (80836723921342597112282548380112098706638794282906729187323605103487055174512475031343009402514479649 : Int) * 939903234432803660968464102238251550152642833506888116962054604760405354521687465923341381120736659166025390625 := rfl
  have hBridge19 : (q11EdgeS000G029082P07LogP4 * (q11EdgeS000G029082P07LogY ^ 2)) = q11EdgeS000G029082P07LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G029082P07LogY ^ 2) 4 q11EdgeS000G029082P07LogP4 q11EdgeS000G029082P07LogP5 q11EdgeS000G029082P07LogP4_exact hBridge19
theorem q11EdgeS000G029082P07LogP6_exact : (q11EdgeS000G029082P07LogY ^ 2) ^ (6 : Nat) = q11EdgeS000G029082P07LogP6 := by
  have hBridge1 : q11EdgeS000G029082P07LogP6 = N3.frac (12278079621859615838387639216471104152201085829472683535489565552888808067254645341504505362561421764908324033506234397121) (14712950469436023014683131505300531535194184120761966997717611370256534512093985726864341309510124421293170985305749280254277587890625) := rfl
  have hBridge2 : q11EdgeS000G029082P07LogP5 = N3.frac (80836723921342597112282548380112098706638794282906729187323605103487055174512475031343009402514479649) (939903234432803660968464102238251550152642833506888116962054604760405354521687465923341381120736659166025390625) := rfl
  have hBridge3 : q11EdgeS000G029082P07LogY = N3.frac (-12324260527) (125114692945) := rfl
  have hInt4 : (125114692945 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (125114692945 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (15653686390721632773025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-12324260527 : Int) * (-12324260527 : Int) * (15653686390721632773025 : Int) = (151887397537370317729 : Int) * 125114692945 * 125114692945 := rfl
  have hBridge8 : (q11EdgeS000G029082P07LogY * q11EdgeS000G029082P07LogY) = N3.frac (151887397537370317729) (15653686390721632773025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G029082P07LogY ^ 2) = (q11EdgeS000G029082P07LogY * q11EdgeS000G029082P07LogY) := pow_two q11EdgeS000G029082P07LogY
  have hBridge10 : (q11EdgeS000G029082P07LogY ^ 2) = N3.frac (151887397537370317729) (15653686390721632773025) := hBridge9.trans hBridge8
  have hInt11 : (939903234432803660968464102238251550152642833506888116962054604760405354521687465923341381120736659166025390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (15653686390721632773025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (14712950469436023014683131505300531535194184120761966997717611370256534512093985726864341309510124421293170985305749280254277587890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (80836723921342597112282548380112098706638794282906729187323605103487055174512475031343009402514479649 : Int) * (151887397537370317729 : Int) * (14712950469436023014683131505300531535194184120761966997717611370256534512093985726864341309510124421293170985305749280254277587890625 : Int) = (12278079621859615838387639216471104152201085829472683535489565552888808067254645341504505362561421764908324033506234397121 : Int) * 939903234432803660968464102238251550152642833506888116962054604760405354521687465923341381120736659166025390625 * 15653686390721632773025 := rfl
  have hBridge15 : (q11EdgeS000G029082P07LogP5 * (q11EdgeS000G029082P07LogY ^ 2)) = N3.frac (12278079621859615838387639216471104152201085829472683535489565552888808067254645341504505362561421764908324033506234397121) (14712950469436023014683131505300531535194184120761966997717611370256534512093985726864341309510124421293170985305749280254277587890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (14712950469436023014683131505300531535194184120761966997717611370256534512093985726864341309510124421293170985305749280254277587890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (14712950469436023014683131505300531535194184120761966997717611370256534512093985726864341309510124421293170985305749280254277587890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (12278079621859615838387639216471104152201085829472683535489565552888808067254645341504505362561421764908324033506234397121 : Int) * 14712950469436023014683131505300531535194184120761966997717611370256534512093985726864341309510124421293170985305749280254277587890625 = (12278079621859615838387639216471104152201085829472683535489565552888808067254645341504505362561421764908324033506234397121 : Int) * 14712950469436023014683131505300531535194184120761966997717611370256534512093985726864341309510124421293170985305749280254277587890625 := rfl
  have hBridge19 : (q11EdgeS000G029082P07LogP5 * (q11EdgeS000G029082P07LogY ^ 2)) = q11EdgeS000G029082P07LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G029082P07LogY ^ 2) 5 q11EdgeS000G029082P07LogP5 q11EdgeS000G029082P07LogP6 q11EdgeS000G029082P07LogP5_exact hBridge19
def q11EdgeS000G029082P07LogPositive : QI := ⟨((544806750715 : Rat) / 1099511627776), ((544806750717 : Rat) / 1099511627776)⟩
theorem q11EdgeS000G029082P07LogPositive_exact : logPos q11EdgeS000G029082P07LogArgument q11EdgeS000G029082P07LogK = q11EdgeS000G029082P07LogPositive := by
  refine q11LogPos082_exact q11EdgeS000G029082P07LogArgument q11EdgeS000G029082P07LogK q11EdgeS000G029082P07LogDown q11EdgeS000G029082P07LogUp q11EdgeS000G029082P07LogY q11EdgeS000G029082P07LogH0 q11EdgeS000G029082P07LogP6 q11EdgeS000G029082P07LogPositive
    q11EdgeS000G029082P07LogDown_exact q11EdgeS000G029082P07LogUp_exact q11EdgeS000G029082P07LogY_exact q11EdgeS000G029082P07LogH0_exact q11EdgeS000G029082P07LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G029082P07LogDown = N3.frac (56395216209) (68719476736) := rfl
  have hBridge5 : q11EdgeS000G029082P07LogUp = N3.frac (902323459345) (1099511627776) := rfl
  have hBridge6 : q11EdgeS000G029082P07LogY = N3.frac (-12324260527) (125114692945) := rfl
  have hBridge7 : q11EdgeS000G029082P07LogH0 = N3.frac (653471979873004234281315036169507174501220388141410027805371980628065531736115810956674024669202297565435089154812) (651352941461932937051145622851108324255781483620273465054703841098960910683529413884875577116670504802055595703125) := rfl
  have hBridge8 : q11EdgeS000G029082P07LogP6 = N3.frac (12278079621859615838387639216471104152201085829472683535489565552888808067254645341504505362561421764908324033506234397121) (14712950469436023014683131505300531535194184120761966997717611370256534512093985726864341309510124421293170985305749280254277587890625) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (68719476736 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 68719476735 rfl
  have hInt11 : (0 : Int) * 68719476736 < (56395216209 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 56395216208 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS000G029082P07LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (125114692945 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 125114692944 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-12324260527 : Int) * 1 < (0 : Int) * 125114692945 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12324260526 rfl
  have hBridge16 : q11EdgeS000G029082P07LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS000G029082P07LogY) = N3.frac (12324260527) (125114692945) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-12324260527) (125114692945))
  have hInt18 : (125114692945 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (651352941461932937051145622851108324255781483620273465054703841098960910683529413884875577116670504802055595703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (81493823269832298825336098363497193442195595964167061557250458707008565698727352687082027410481898649047333861215545751953125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-12324260527 : Int) * (653471979873004234281315036169507174501220388141410027805371980628065531736115810956674024669202297565435089154812 : Int) * (81493823269832298825336098363497193442195595964167061557250458707008565698727352687082027410481898649047333861215545751953125 : Int) = (-8053558927049404557457071113915434551748691342898798499803718339406276701144677869273931789436874108463399868851375323705924 : Int) * 125114692945 * 651352941461932937051145622851108324255781483620273465054703841098960910683529413884875577116670504802055595703125 := rfl
  have hBridge22 : (q11EdgeS000G029082P07LogY * q11EdgeS000G029082P07LogH0) = N3.frac (-8053558927049404557457071113915434551748691342898798499803718339406276701144677869273931789436874108463399868851375323705924) (81493823269832298825336098363497193442195595964167061557250458707008565698727352687082027410481898649047333861215545751953125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (81493823269832298825336098363497193442195595964167061557250458707008565698727352687082027410481898649047333861215545751953125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (81493823269832298825336098363497193442195595964167061557250458707008565698727352687082027410481898649047333861215545751953125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-8053558927049404557457071113915434551748691342898798499803718339406276701144677869273931789436874108463399868851375323705924 : Int) * (81493823269832298825336098363497193442195595964167061557250458707008565698727352687082027410481898649047333861215545751953125 : Int) = (-16107117854098809114914142227830869103497382685797596999607436678812553402289355738547863578873748216926799737702750647411848 : Int) * 1 * 81493823269832298825336098363497193442195595964167061557250458707008565698727352687082027410481898649047333861215545751953125 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS000G029082P07LogY * q11EdgeS000G029082P07LogH0)) = N3.frac (-16107117854098809114914142227830869103497382685797596999607436678812553402289355738547863578873748216926799737702750647411848) (81493823269832298825336098363497193442195595964167061557250458707008565698727352687082027410481898649047333861215545751953125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (125114692945 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (14712950469436023014683131505300531535194184120761966997717611370256534512093985726864341309510124421293170985305749280254277587890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1840806280298481626804033224756731642971109807218928300353662462408487021360434413197844700609038425338840907651911928142168691931730797119140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (12324260527 : Int) * (12278079621859615838387639216471104152201085829472683535489565552888808067254645341504505362561421764908324033506234397121 : Int) * (1840806280298481626804033224756731642971109807218928300353662462408487021360434413197844700609038425338840907651911928142168691931730797119140625 : Int) = (151318252031047549812424793320272037139077642254709246921196856363846468083345586839688410232475553870258331659866309988847982742767 : Int) * 125114692945 * 14712950469436023014683131505300531535194184120761966997717611370256534512093985726864341309510124421293170985305749280254277587890625 := rfl
  have hBridge32 : ((-q11EdgeS000G029082P07LogY) * q11EdgeS000G029082P07LogP6) = N3.frac (151318252031047549812424793320272037139077642254709246921196856363846468083345586839688410232475553870258331659866309988847982742767) (1840806280298481626804033224756731642971109807218928300353662462408487021360434413197844700609038425338840907651911928142168691931730797119140625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (125114692945 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (125114692945 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (15653686390721632773025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-12324260527 : Int) * (-12324260527 : Int) * (15653686390721632773025 : Int) = (151887397537370317729 : Int) * 125114692945 * 125114692945 := rfl
  have hBridge37 : (q11EdgeS000G029082P07LogY * q11EdgeS000G029082P07LogY) = N3.frac (151887397537370317729) (15653686390721632773025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS000G029082P07LogY ^ 2) = (q11EdgeS000G029082P07LogY * q11EdgeS000G029082P07LogY) := pow_two q11EdgeS000G029082P07LogY
  have hBridge39 : (q11EdgeS000G029082P07LogY ^ 2) = N3.frac (151887397537370317729) (15653686390721632773025) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (15653686390721632773025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (15653686390721632773025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 15653686390721632773025 - (151887397537370317729 : Int) * 1) * (15653686390721632773025 : Int) = (15501798993184262455296 : Int) * 1 * 15653686390721632773025 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS000G029082P07LogY ^ 2)) = N3.frac (15501798993184262455296) (15653686390721632773025) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (1840806280298481626804033224756731642971109807218928300353662462408487021360434413197844700609038425338840907651911928142168691931730797119140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (15653686390721632773025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (1822944974769152307614181545462525465219960827692963707494068663537030315415702275707236427776049886976823936436887786496627124784332800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (15501798993184262455296 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (151318252031047549812424793320272037139077642254709246921196856363846468083345586839688410232475553870258331659866309988847982742767 : Int) * 15653686390721632773025 * (1822944974769152307614181545462525465219960827692963707494068663537030315415702275707236427776049886976823936436887786496627124784332800000000000 : Int) = (151318252031047549812424793320272037139077642254709246921196856363846468083345586839688410232475553870258331659866309988847982742767 : Int) * 1840806280298481626804033224756731642971109807218928300353662462408487021360434413197844700609038425338840907651911928142168691931730797119140625 * (15501798993184262455296 : Int) := rfl
  have hBridge50 : (((-q11EdgeS000G029082P07LogY) * q11EdgeS000G029082P07LogP6) / ((1 : Rat) - (q11EdgeS000G029082P07LogY ^ 2))) = N3.frac (151318252031047549812424793320272037139077642254709246921196856363846468083345586839688410232475553870258331659866309988847982742767) (1822944974769152307614181545462525465219960827692963707494068663537030315415702275707236427776049886976823936436887786496627124784332800000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (1822944974769152307614181545462525465219960827692963707494068663537030315415702275707236427776049886976823936436887786496627124784332800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (911472487384576153807090772731262732609980413846481853747034331768515157707851137853618213888024943488411968218443893248313562392166400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (151318252031047549812424793320272037139077642254709246921196856363846468083345586839688410232475553870258331659866309988847982742767 : Int) * (911472487384576153807090772731262732609980413846481853747034331768515157707851137853618213888024943488411968218443893248313562392166400000000000 : Int) = (151318252031047549812424793320272037139077642254709246921196856363846468083345586839688410232475553870258331659866309988847982742767 : Int) * 1 * 1822944974769152307614181545462525465219960827692963707494068663537030315415702275707236427776049886976823936436887786496627124784332800000000000 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS000G029082P07LogY) * q11EdgeS000G029082P07LogP6) / ((1 : Rat) - (q11EdgeS000G029082P07LogY ^ 2)))) = N3.frac (151318252031047549812424793320272037139077642254709246921196856363846468083345586839688410232475553870258331659866309988847982742767) (911472487384576153807090772731262732609980413846481853747034331768515157707851137853618213888024943488411968218443893248313562392166400000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge61 : (q11EdgeS000G029082P07LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS000G029082P07LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge62 : (q11EdgeS000G029082P07LogK : Rat) = N3.frac (1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS000G029082P07LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((902323459345 : Int) * 68719476736 - (56395216209 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 68719476736 := rfl
  have hBridge71 : (q11EdgeS000G029082P07LogUp - q11EdgeS000G029082P07LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (902323459344 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (56395216209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 68719476736 * (902323459344 : Int) = (1 : Int) * 1099511627776 * (56395216209 : Int) := rfl
  have hBridge77 : ((q11EdgeS000G029082P07LogUp - q11EdgeS000G029082P07LogDown) / q11EdgeS000G029082P07LogDown) = N3.frac (1) (902323459344) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (81493823269832298825336098363497193442195595964167061557250458707008565698727352687082027410481898649047333861215545751953125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (911472487384576153807090772731262732609980413846481853747034331768515157707851137853618213888024943488411968218443893248313562392166400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (42110028917167418305887593700184338246581095119707461643112986127705400286102722568837161481626752389164632931692107868072086582518087680000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-16107117854098809114914142227830869103497382685797596999607436678812553402289355738547863578873748216926799737702750647411848 : Int) * 911472487384576153807090772731262732609980413846481853747034331768515157707851137853618213888024943488411968218443893248313562392166400000000000 - (151318252031047549812424793320272037139077642254709246921196856363846468083345586839688410232475553870258331659866309988847982742767 : Int) * 81493823269832298825336098363497193442195595964167061557250458707008565698727352687082027410481898649047333861215545751953125) * (42110028917167418305887593700184338246581095119707461643112986127705400286102722568837161481626752389164632931692107868072086582518087680000000000 : Int) = (-8322976777799296808030952947926368948852876936851320008563139815013495754695566623961883833615902369884405048238225877141081856840618933476074069 : Int) * 81493823269832298825336098363497193442195595964167061557250458707008565698727352687082027410481898649047333861215545751953125 * 911472487384576153807090772731262732609980413846481853747034331768515157707851137853618213888024943488411968218443893248313562392166400000000000 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS000G029082P07LogY * q11EdgeS000G029082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS000G029082P07LogY) * q11EdgeS000G029082P07LogP6) / ((1 : Rat) - (q11EdgeS000G029082P07LogY ^ 2))))) = N3.frac (-8322976777799296808030952947926368948852876936851320008563139815013495754695566623961883833615902369884405048238225877141081856840618933476074069) (42110028917167418305887593700184338246581095119707461643112986127705400286102722568837161481626752389164632931692107868072086582518087680000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS000G029082P07LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (42110028917167418305887593700184338246581095119707461643112986127705400286102722568837161481626752389164632931692107868072086582518087680000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (2056153755721065346967167661141813390946342535141965900542626275766865248344859500431502025470056269002179342367778704495707352662016000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-8322976777799296808030952947926368948852876936851320008563139815013495754695566623961883833615902369884405048238225877141081856840618933476074069 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 42110028917167418305887593700184338246581095119707461643112986127705400286102722568837161481626752389164632931692107868072086582518087680000000000) * (2056153755721065346967167661141813390946342535141965900542626275766865248344859500431502025470056269002179342367778704495707352662016000000000000000000000 : Int) = (1018821828097317673347536012149583456748156884575434961108696103762753055115066296600272453146090641061562932185299106687424910161728299688358058592614047 : Int) * 42110028917167418305887593700184338246581095119707461643112986127705400286102722568837161481626752389164632931692107868072086582518087680000000000 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS000G029082P07LogY * q11EdgeS000G029082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS000G029082P07LogY) * q11EdgeS000G029082P07LogP6) / ((1 : Rat) - (q11EdgeS000G029082P07LogY ^ 2))))) + ((q11EdgeS000G029082P07LogK : Rat) * L2.lo)) = N3.frac (1018821828097317673347536012149583456748156884575434961108696103762753055115066296600272453146090641061562932185299106687424910161728299688358058592614047) (2056153755721065346967167661141813390946342535141965900542626275766865248344859500431502025470056269002179342367778704495707352662016000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (81493823269832298825336098363497193442195595964167061557250458707008565698727352687082027410481898649047333861215545751953125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (911472487384576153807090772731262732609980413846481853747034331768515157707851137853618213888024943488411968218443893248313562392166400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (210550144585837091529437968500921691232905475598537308215564930638527001430513612844185807408133761945823164658460539340360432912590438400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-16107117854098809114914142227830869103497382685797596999607436678812553402289355738547863578873748216926799737702750647411848 : Int) * 911472487384576153807090772731262732609980413846481853747034331768515157707851137853618213888024943488411968218443893248313562392166400000000000 + (151318252031047549812424793320272037139077642254709246921196856363846468083345586839688410232475553870258331659866309988847982742767 : Int) * 81493823269832298825336098363497193442195595964167061557250458707008565698727352687082027410481898649047333861215545751953125) * (210550144585837091529437968500921691232905475598537308215564930638527001430513612844185807408133761945823164658460539340360432912590438400000000000 : Int) = (-41614883888926575007716420771618504489750419003098346172094023402989885825837736051554913506959575803894621535303070036478551048988246899353211991 : Int) * 81493823269832298825336098363497193442195595964167061557250458707008565698727352687082027410481898649047333861215545751953125 * 911472487384576153807090772731262732609980413846481853747034331768515157707851137853618213888024943488411968218443893248313562392166400000000000 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS000G029082P07LogY * q11EdgeS000G029082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS000G029082P07LogY) * q11EdgeS000G029082P07LogP6) / ((1 : Rat) - (q11EdgeS000G029082P07LogY ^ 2))))) = N3.frac (-41614883888926575007716420771618504489750419003098346172094023402989885825837736051554913506959575803894621535303070036478551048988246899353211991) (210550144585837091529437968500921691232905475598537308215564930638527001430513612844185807408133761945823164658460539340360432912590438400000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (210550144585837091529437968500921691232905475598537308215564930638527001430513612844185807408133761945823164658460539340360432912590438400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (902323459344 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (210550144585837091529437968500921691232905475598537308215564930638527001430513612844185807408133761945823164658460539340360432912590438400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-41614883888926575007716420771618504489750419003098346172094023402989885825837736051554913506959575803894621535303070036478551048988246899353211991 : Int) * 902323459344 + (1 : Int) * 210550144585837091529437968500921691232905475598537308215564930638527001430513612844185807408133761945823164658460539340360432912590438400000000000) * (210550144585837091529437968500921691232905475598537308215564930638527001430513612844185807408133761945823164658460539340360432912590438400000000000 : Int) = (-41614883888693232803869798433712292650630779292417002338026471991477346124619335894442979261218459117629691320437973449485274934447293299353211991 : Int) * 210550144585837091529437968500921691232905475598537308215564930638527001430513612844185807408133761945823164658460539340360432912590438400000000000 * 902323459344 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS000G029082P07LogY * q11EdgeS000G029082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS000G029082P07LogY) * q11EdgeS000G029082P07LogP6) / ((1 : Rat) - (q11EdgeS000G029082P07LogY ^ 2))))) + ((q11EdgeS000G029082P07LogUp - q11EdgeS000G029082P07LogDown) / q11EdgeS000G029082P07LogDown)) = N3.frac (-41614883888693232803869798433712292650630779292417002338026471991477346124619335894442979261218459117629691320437973449485274934447293299353211991) (210550144585837091529437968500921691232905475598537308215564930638527001430513612844185807408133761945823164658460539340360432912590438400000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS000G029082P07LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (210550144585837091529437968500921691232905475598537308215564930638527001430513612844185807408133761945823164658460539340360432912590438400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (2056153755721065346967167661141813390946342535141965900542626275766865248344859500431502025470056269002179342367778704495707352662016000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-41614883888693232803869798433712292650630779292417002338026471991477346124619335894442979261218459117629691320437973449485274934447293299353211991 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 210550144585837091529437968500921691232905475598537308215564930638527001430513612844185807408133761945823164658460539340360432912590438400000000000) * (2056153755721065346967167661141813390946342535141965900542626275766865248344859500431502025470056269002179342367778704495707352662016000000000000000000000 : Int) = (1018821828100279111203937539986550148009514729891260345835474742036079910164617684842508458109875468645903945155624201396076839013430076127493984246057313 : Int) * 210550144585837091529437968500921691232905475598537308215564930638527001430513612844185807408133761945823164658460539340360432912590438400000000000 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS000G029082P07LogY * q11EdgeS000G029082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS000G029082P07LogY) * q11EdgeS000G029082P07LogP6) / ((1 : Rat) - (q11EdgeS000G029082P07LogY ^ 2))))) + ((q11EdgeS000G029082P07LogUp - q11EdgeS000G029082P07LogDown) / q11EdgeS000G029082P07LogDown)) + ((q11EdgeS000G029082P07LogK : Rat) * L2.hi)) = N3.frac (1018821828100279111203937539986550148009514729891260345835474742036079910164617684842508458109875468645903945155624201396076839013430076127493984246057313) (2056153755721065346967167661141813390946342535141965900542626275766865248344859500431502025470056269002179342367778704495707352662016000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (2056153755721065346967167661141813390946342535141965900542626275766865248344859500431502025470056269002179342367778704495707352662016000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (544806750715 : Int) * 2056153755721065346967167661141813390946342535141965900542626275766865248344859500431502025470056269002179342367778704495707352662016000000000000000000000 ≤ (1018821828097317673347536012149583456748156884575434961108696103762753055115066296600272453146090641061562932185299106687424910161728299688358058592614047 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 164354402355678424070698985173992363267297239884630063966209336669150553836820840468286641145101424636671142850764732364903646449882519892254467892969472 rfl
  have hInt115 : (1018821828097317673347536012149583456748156884575434961108696103762753055115066296600272453146090641061562932185299106687424910161728299688358058592614047 : Int) * 1099511627776 < ((544806750715 : Int)+1) * 2056153755721065346967167661141813390946342535141965900542626275766865248344859500431502025470056269002179342367778704495707352662016000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1891799353365386922896468675967821027679045295257335836576416939097714694508038659963215384324954844365508199517013972130803706212133480107745532107030527 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS000G029082P07LogY * q11EdgeS000G029082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS000G029082P07LogY) * q11EdgeS000G029082P07LogP6) / ((1 : Rat) - (q11EdgeS000G029082P07LogY ^ 2))))) + ((q11EdgeS000G029082P07LogK : Rat) * L2.lo))) = N3.frac (544806750715) 1099511627776 := root129_rdn_cert (544806750715 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (2056153755721065346967167661141813390946342535141965900542626275766865248344859500431502025470056269002179342367778704495707352662016000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((544806750717 : Int)-1) * 2056153755721065346967167661141813390946342535141965900542626275766865248344859500431502025470056269002179342367778704495707352662016000000000000000000000 < (1018821828100279111203937539986550148009514729891260345835474742036079910164617684842508458109875468645903945155624201396076839013430076127493984246057313 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1364336004684125090980154379100578123552140278664493748153887459329337330273418551723056322745338254913365467494232790205955014093053126030176326818725887 rfl
  have hInt119 : (1018821828100279111203937539986550148009514729891260345835474742036079910164617684842508458109875468645903945155624201396076839013430076127493984246057313 : Int) * 1099511627776 ≤ (544806750717 : Int) * 2056153755721065346967167661141813390946342535141965900542626275766865248344859500431502025470056269002179342367778704495707352662016000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 691817751036940255987013282041235267394202256477472152388738816437527918071440948708445702724718014088813874873545914289752338568962873969823673181274112 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS000G029082P07LogY * q11EdgeS000G029082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS000G029082P07LogY) * q11EdgeS000G029082P07LogP6) / ((1 : Rat) - (q11EdgeS000G029082P07LogY ^ 2))))) + ((q11EdgeS000G029082P07LogUp - q11EdgeS000G029082P07LogDown) / q11EdgeS000G029082P07LogDown)) + ((q11EdgeS000G029082P07LogK : Rat) * L2.hi))) = N3.frac (544806750717) 1099511627776 := root129_rup_cert (544806750717 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS000G029082P07LogPositive.lo = N3.frac (544806750715) (1099511627776) := rfl
  have hBridge122 : q11EdgeS000G029082P07LogPositive.hi = N3.frac (544806750717) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (544806750715 : Int) * 1099511627776 = (544806750715 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS000G029082P07LogY * q11EdgeS000G029082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS000G029082P07LogY) * q11EdgeS000G029082P07LogP6) / ((1 : Rat) - (q11EdgeS000G029082P07LogY ^ 2))))) + ((q11EdgeS000G029082P07LogK : Rat) * L2.lo))) = q11EdgeS000G029082P07LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (544806750717 : Int) * 1099511627776 = (544806750717 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS000G029082P07LogY * q11EdgeS000G029082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS000G029082P07LogY) * q11EdgeS000G029082P07LogP6) / ((1 : Rat) - (q11EdgeS000G029082P07LogY ^ 2))))) + ((q11EdgeS000G029082P07LogUp - q11EdgeS000G029082P07LogDown) / q11EdgeS000G029082P07LogDown)) + ((q11EdgeS000G029082P07LogK : Rat) * L2.hi))) = q11EdgeS000G029082P07LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS000G029082P07LogValue : QI := ⟨((544806750715 : Rat) / 1099511627776), ((544806750717 : Rat) / 1099511627776)⟩
theorem q11EdgeS000G029082P07LogValue_exact : logI q11EdgeS000G029082P07LogArgument = q11EdgeS000G029082P07LogValue := by
  refine q11LogI082_exact q11EdgeS000G029082P07LogArgument q11EdgeS000G029082P07LogK q11EdgeS000G029082P07LogPositive q11EdgeS000G029082P07LogValue q11EdgeS000G029082P07LogK_exact q11EdgeS000G029082P07LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G029082P07LogArgument = N3.frac (641796228700484112963243342702132910521929) (391025196569716388948447682550480500390625) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (391025196569716388948447682550480500390625 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 391025196569716388948447682550480500390624 rfl
  have hInt7 : (0 : Int) * 391025196569716388948447682550480500390625 < (641796228700484112963243342702132910521929 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 641796228700484112963243342702132910521928 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS000G029082P07LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G029082P07LogPositive.lo = N3.frac (544806750715) (1099511627776) := rfl
  have hBridge10 : q11EdgeS000G029082P07LogPositive.hi = N3.frac (544806750717) (1099511627776) := rfl
  have hBridge11 : q11EdgeS000G029082P07LogValue.lo = N3.frac (544806750715) (1099511627776) := rfl
  have hBridge12 : q11EdgeS000G029082P07LogValue.hi = N3.frac (544806750717) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (544806750715 : Int) * 1099511627776 = (544806750715 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS000G029082P07LogPositive.lo = q11EdgeS000G029082P07LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (544806750717 : Int) * 1099511627776 = (544806750717 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS000G029082P07LogPositive.hi = q11EdgeS000G029082P07LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS000G029082P07AtanMagnitude : Rat := ((800466839980989645923 : Rat) / 32389300568750000000)
def q11EdgeS000G029082P07AtanReduced : Rat := ((32389300568750000000 : Rat) / 800466839980989645923)
def q11EdgeS000G029082P07AtanRatio : Rat := ((32389300568750000000 : Rat) / 800466839980989645923)
def q11EdgeS000G029082P07AtanDown : Rat := ((11122388465 : Rat) / 274877906944)
def q11EdgeS000G029082P07AtanUp : Rat := ((44489553861 : Rat) / 1099511627776)
def q11EdgeS000G029082P07AtanIndex : Nat := 0
theorem q11EdgeS000G029082P07AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS000G029082P07AtanArgument = q11EdgeS000G029082P07AtanMagnitude := by
  have hBridge1 : q11EdgeS000G029082P07AtanArgument = N3.frac (800466839980989645923) (32389300568750000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (32389300568750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 32389300568749999999 rfl
  have hInt5 : (0 : Int) * 32389300568750000000 ≤ (800466839980989645923 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 800466839980989645923 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS000G029082P07AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS000G029082P07AtanMagnitude = N3.frac (800466839980989645923) (32389300568750000000) := rfl
  have hInt8 : (32389300568750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (32389300568750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (800466839980989645923 : Int) * 32389300568750000000 = (800466839980989645923 : Int) * 32389300568750000000 := rfl
  have hBridge11 : q11EdgeS000G029082P07AtanArgument = q11EdgeS000G029082P07AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS000G029082P07AtanReduced_exact : q11AtanPArg082 q11EdgeS000G029082P07AtanMagnitude = q11EdgeS000G029082P07AtanReduced := by
  have hBridge1 : q11EdgeS000G029082P07AtanMagnitude = N3.frac (800466839980989645923) (32389300568750000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (32389300568750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 32389300568749999999 rfl
  have hInt5 : (1 : Int) * 32389300568750000000 < (800466839980989645923 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 768077539412239645922 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS000G029082P07AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (32389300568750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (800466839980989645923 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (800466839980989645923 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 32389300568750000000 * (800466839980989645923 : Int) = (32389300568750000000 : Int) * 1 * (800466839980989645923 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS000G029082P07AtanMagnitude) = N3.frac (32389300568750000000) (800466839980989645923) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS000G029082P07AtanReduced = N3.frac (32389300568750000000) (800466839980989645923) := rfl
  have hInt14 : (800466839980989645923 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (800466839980989645923 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (32389300568750000000 : Int) * 800466839980989645923 = (32389300568750000000 : Int) * 800466839980989645923 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS000G029082P07AtanMagnitude) = q11EdgeS000G029082P07AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS000G029082P07AtanIndex_exact : atIdx q11EdgeS000G029082P07AtanReduced = q11EdgeS000G029082P07AtanIndex := by
  have hBridge1 : q11EdgeS000G029082P07AtanReduced = N3.frac (32389300568750000000) (800466839980989645923) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (800466839980989645923 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 800466839980989645922 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (32389300568750000000 : Int) * 8 < (1 : Int) * 800466839980989645923 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 541352435430989645922 rfl
  have hBridge13 : q11EdgeS000G029082P07AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS000G029082P07AtanIndex]
theorem q11EdgeS000G029082P07AtanRatio_exact : (q11EdgeS000G029082P07AtanReduced - (q11EdgeS000G029082P07AtanIndex : Rat) / 4) / (1 + q11EdgeS000G029082P07AtanReduced * ((q11EdgeS000G029082P07AtanIndex : Rat) / 4)) = q11EdgeS000G029082P07AtanRatio := by
  have hBridge1 : q11EdgeS000G029082P07AtanReduced = N3.frac (32389300568750000000) (800466839980989645923) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS000G029082P07AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS000G029082P07AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS000G029082P07AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS000G029082P07AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (800466839980989645923 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (800466839980989645923 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((32389300568750000000 : Int) * 1 - (0 : Int) * 800466839980989645923) * (800466839980989645923 : Int) = (32389300568750000000 : Int) * 800466839980989645923 * 1 := rfl
  have hBridge16 : (q11EdgeS000G029082P07AtanReduced - ((q11EdgeS000G029082P07AtanIndex : Rat) / (4 : Rat))) = N3.frac (32389300568750000000) (800466839980989645923) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (800466839980989645923 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (32389300568750000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 800466839980989645923 * 1 := rfl
  have hBridge22 : (q11EdgeS000G029082P07AtanReduced * ((q11EdgeS000G029082P07AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS000G029082P07AtanReduced * ((q11EdgeS000G029082P07AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (800466839980989645923 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (800466839980989645923 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (32389300568750000000 : Int) * 1 * (800466839980989645923 : Int) = (32389300568750000000 : Int) * 800466839980989645923 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS000G029082P07AtanReduced - ((q11EdgeS000G029082P07AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G029082P07AtanReduced * ((q11EdgeS000G029082P07AtanIndex : Rat) / (4 : Rat))))) = N3.frac (32389300568750000000) (800466839980989645923) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS000G029082P07AtanRatio = N3.frac (32389300568750000000) (800466839980989645923) := rfl
  have hInt35 : (800466839980989645923 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (800466839980989645923 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (32389300568750000000 : Int) * 800466839980989645923 = (32389300568750000000 : Int) * 800466839980989645923 := rfl
  have hBridge38 : ((q11EdgeS000G029082P07AtanReduced - ((q11EdgeS000G029082P07AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G029082P07AtanReduced * ((q11EdgeS000G029082P07AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS000G029082P07AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS000G029082P07AtanDown_exact : rdn q11EdgeS000G029082P07AtanRatio = q11EdgeS000G029082P07AtanDown := by
  have hBridge1 : q11EdgeS000G029082P07AtanRatio = N3.frac (32389300568750000000) (800466839980989645923) := rfl
  have hInt2 : 0 < (800466839980989645923 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (44489553860 : Int) * 800466839980989645923 ≤ (32389300568750000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 394194869206362087220 rfl
  have hInt4 : (32389300568750000000 : Int) * 1099511627776 < ((44489553860 : Int)+1) * 800466839980989645923 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 406271970774627558702 rfl
  have hBridge5 : (rdn q11EdgeS000G029082P07AtanRatio) = N3.frac (44489553860) 1099511627776 := root129_rdn_cert (44489553860 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G029082P07AtanDown = N3.frac (11122388465) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (44489553860 : Int) * 274877906944 = (11122388465 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS000G029082P07AtanRatio) = q11EdgeS000G029082P07AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS000G029082P07AtanUp_exact : rup q11EdgeS000G029082P07AtanRatio = q11EdgeS000G029082P07AtanUp := by
  have hBridge1 : q11EdgeS000G029082P07AtanRatio = N3.frac (32389300568750000000) (800466839980989645923) := rfl
  have hInt2 : 0 < (800466839980989645923 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((44489553861 : Int)-1) * 800466839980989645923 < (32389300568750000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 394194869206362087219 rfl
  have hInt4 : (32389300568750000000 : Int) * 1099511627776 ≤ (44489553861 : Int) * 800466839980989645923 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 406271970774627558703 rfl
  have hBridge5 : (rup q11EdgeS000G029082P07AtanRatio) = N3.frac (44489553861) 1099511627776 := root129_rup_cert (44489553861 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G029082P07AtanUp = N3.frac (44489553861) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (44489553861 : Int) * 1099511627776 = (44489553861 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS000G029082P07AtanRatio) = q11EdgeS000G029082P07AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS000G029082P07AtanH0 : Rat := ((1705668927529906906217126556372659302117877942894259332461317545643364283065005256935983981920277940465520642220072993 : Rat) / (693 * 2 ^ 380))
def q11EdgeS000G029082P07AtanH1 : Rat := ((7521497582120896013105294482638223998006377025268682260642914471088339956176472345924084946111 : Rat) / (693 * 2 ^ 304))
def q11EdgeS000G029082P07AtanH2 : Rat := ((298582741891805482906226008350994492189381934327267154435011863094748133 : Rat) / (3465 * 2 ^ 228))
def q11EdgeS000G029082P07AtanH3 : Rat := ((564471325558036373248175372030171667688645489279 : Rat) / (693 * 2 ^ 152))
def q11EdgeS000G029082P07AtanH4 : Rat := ((830023133258560272104471 : Rat) / (99 * 2 ^ 76))
def q11EdgeS000G029082P07AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G029082P07AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G029082P07AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G029082P07AtanP1 : Rat := ((123707525166365056225 : Rat) / (1 * 2 ^ 76))
def q11EdgeS000G029082P07AtanP2 : Rat := ((15303551782786843731838518182747411250625 : Rat) / (1 * 2 ^ 152))
def q11EdgeS000G029082P07AtanP3 : Rat := ((1893164517303874293413039028692783846065431350808425691390625 : Rat) / (1 * 2 ^ 228))
def q11EdgeS000G029082P07AtanP4 : Rat := ((234198697168438383113684893201980660113329873268364323134469466305060826562890625 : Rat) / (1 * 2 ^ 304))
def q11EdgeS000G029082P07AtanP5 : Rat := ((28972141223894499912244751670062630384966890931709750451529014996720050825936643477633397326650390625 : Rat) / (1 * 2 ^ 380))
def q11EdgeS000G029082P07AtanP6 : Rat := ((3584071889578411348928364214711920277465183437373167451343622180181464322699027417667227821065796040687910052246337890625 : Rat) / (1 * 2 ^ 456))
theorem q11EdgeS000G029082P07AtanH6_exact : hsum (-q11EdgeS000G029082P07AtanDown ^ 2) 6 0 = q11EdgeS000G029082P07AtanH6 := by
  have hBridge1 : q11EdgeS000G029082P07AtanDown = N3.frac (11122388465) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (11122388465 : Int) * (11122388465 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (123707525166365056225 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS000G029082P07AtanDown * q11EdgeS000G029082P07AtanDown) = N3.frac (123707525166365056225) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G029082P07AtanDown ^ 2) = (q11EdgeS000G029082P07AtanDown * q11EdgeS000G029082P07AtanDown) := pow_two q11EdgeS000G029082P07AtanDown
  have hBridge8 : (q11EdgeS000G029082P07AtanDown ^ 2) = N3.frac (123707525166365056225) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G029082P07AtanDown ^ 2)) = N3.frac (-123707525166365056225) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (123707525166365056225) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G029082P07AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS000G029082P07AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS000G029082P07AtanH5_exact : hsum (-q11EdgeS000G029082P07AtanDown ^ 2) 5 1 = q11EdgeS000G029082P07AtanH5 := by
  have hBridge1 : q11EdgeS000G029082P07AtanDown = N3.frac (11122388465) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (11122388465 : Int) * (11122388465 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (123707525166365056225 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS000G029082P07AtanDown * q11EdgeS000G029082P07AtanDown) = N3.frac (123707525166365056225) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G029082P07AtanDown ^ 2) = (q11EdgeS000G029082P07AtanDown * q11EdgeS000G029082P07AtanDown) := pow_two q11EdgeS000G029082P07AtanDown
  have hBridge8 : (q11EdgeS000G029082P07AtanDown ^ 2) = N3.frac (123707525166365056225) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G029082P07AtanDown ^ 2)) = N3.frac (-123707525166365056225) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (123707525166365056225) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G029082P07AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G029082P07AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-123707525166365056225 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS000G029082P07AtanDown ^ 2)) * q11EdgeS000G029082P07AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G029082P07AtanDown ^ 2)) * q11EdgeS000G029082P07AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G029082P07AtanDown ^ 2)) * q11EdgeS000G029082P07AtanH6)) = q11EdgeS000G029082P07AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G029082P07AtanDown ^ 2) 5 0 q11EdgeS000G029082P07AtanH6 q11EdgeS000G029082P07AtanH5 q11EdgeS000G029082P07AtanH6_exact hBridge33
private theorem root158SharedFracBridge_70227b87be8168fe : q11EdgeS000G029082P07AtanH4 = N3.frac (830023133258560272104471) (((99 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS000G029082P07AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G029082P07AtanH4_exact : hsum (-q11EdgeS000G029082P07AtanDown ^ 2) 4 2 = q11EdgeS000G029082P07AtanH4 := by
  have hBridge1 : q11EdgeS000G029082P07AtanDown = N3.frac (11122388465) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (11122388465 : Int) * (11122388465 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (123707525166365056225 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS000G029082P07AtanDown * q11EdgeS000G029082P07AtanDown) = N3.frac (123707525166365056225) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G029082P07AtanDown ^ 2) = (q11EdgeS000G029082P07AtanDown * q11EdgeS000G029082P07AtanDown) := pow_two q11EdgeS000G029082P07AtanDown
  have hBridge8 : (q11EdgeS000G029082P07AtanDown ^ 2) = N3.frac (123707525166365056225) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G029082P07AtanDown ^ 2)) = N3.frac (-123707525166365056225) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (123707525166365056225) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G029082P07AtanH4 = N3.frac (830023133258560272104471) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_70227b87be8168fe
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G029082P07AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-123707525166365056225 : Int) * (1 : Int) * (((11 * 2 ^ 76 : Nat) : Int) : Int) = (-123707525166365056225 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS000G029082P07AtanDown ^ 2)) * q11EdgeS000G029082P07AtanH5) = N3.frac (-123707525166365056225) (((11 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 76 : Nat) : Int) + (-123707525166365056225 : Int) * 9) * (((99 * 2 ^ 76 : Nat) : Int) : Int) = (830023133258560272104471 : Int) * 9 * ((11 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G029082P07AtanDown ^ 2)) * q11EdgeS000G029082P07AtanH5)) = N3.frac (830023133258560272104471) (((99 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (830023133258560272104471 : Int) * ((99 * 2 ^ 76 : Nat) : Int) = (830023133258560272104471 : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G029082P07AtanDown ^ 2)) * q11EdgeS000G029082P07AtanH5)) = q11EdgeS000G029082P07AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G029082P07AtanDown ^ 2) 4 1 q11EdgeS000G029082P07AtanH5 q11EdgeS000G029082P07AtanH4 q11EdgeS000G029082P07AtanH5_exact hBridge33
private theorem root158SharedFracBridge_0df240800bfc299e : q11EdgeS000G029082P07AtanH3 = N3.frac (564471325558036373248175372030171667688645489279) (((693 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS000G029082P07AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G029082P07AtanH3_exact : hsum (-q11EdgeS000G029082P07AtanDown ^ 2) 3 3 = q11EdgeS000G029082P07AtanH3 := by
  have hBridge1 : q11EdgeS000G029082P07AtanDown = N3.frac (11122388465) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (11122388465 : Int) * (11122388465 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (123707525166365056225 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS000G029082P07AtanDown * q11EdgeS000G029082P07AtanDown) = N3.frac (123707525166365056225) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G029082P07AtanDown ^ 2) = (q11EdgeS000G029082P07AtanDown * q11EdgeS000G029082P07AtanDown) := pow_two q11EdgeS000G029082P07AtanDown
  have hBridge8 : (q11EdgeS000G029082P07AtanDown ^ 2) = N3.frac (123707525166365056225) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G029082P07AtanDown ^ 2)) = N3.frac (-123707525166365056225) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (123707525166365056225) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G029082P07AtanH3 = N3.frac (564471325558036373248175372030171667688645489279) (((693 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_0df240800bfc299e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G029082P07AtanH4 = N3.frac (830023133258560272104471) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_70227b87be8168fe
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-123707525166365056225 : Int) * (830023133258560272104471 : Int) * (((99 * 2 ^ 152 : Nat) : Int) : Int) = (-102680107646248521557981695975486616988881975 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G029082P07AtanDown ^ 2)) * q11EdgeS000G029082P07AtanH4) = N3.frac (-102680107646248521557981695975486616988881975) (((99 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 152 : Nat) : Int) + (-102680107646248521557981695975486616988881975 : Int) * 7) * (((693 * 2 ^ 152 : Nat) : Int) : Int) = (564471325558036373248175372030171667688645489279 : Int) * 7 * ((99 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G029082P07AtanDown ^ 2)) * q11EdgeS000G029082P07AtanH4)) = N3.frac (564471325558036373248175372030171667688645489279) (((693 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (564471325558036373248175372030171667688645489279 : Int) * ((693 * 2 ^ 152 : Nat) : Int) = (564471325558036373248175372030171667688645489279 : Int) * ((693 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G029082P07AtanDown ^ 2)) * q11EdgeS000G029082P07AtanH4)) = q11EdgeS000G029082P07AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G029082P07AtanDown ^ 2) 3 2 q11EdgeS000G029082P07AtanH4 q11EdgeS000G029082P07AtanH3 q11EdgeS000G029082P07AtanH4_exact hBridge33
private theorem root158SharedFracBridge_f95334b495033e94 : q11EdgeS000G029082P07AtanH2 = N3.frac (298582741891805482906226008350994492189381934327267154435011863094748133) (((3465 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS000G029082P07AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G029082P07AtanH2_exact : hsum (-q11EdgeS000G029082P07AtanDown ^ 2) 2 4 = q11EdgeS000G029082P07AtanH2 := by
  have hBridge1 : q11EdgeS000G029082P07AtanDown = N3.frac (11122388465) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (11122388465 : Int) * (11122388465 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (123707525166365056225 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS000G029082P07AtanDown * q11EdgeS000G029082P07AtanDown) = N3.frac (123707525166365056225) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G029082P07AtanDown ^ 2) = (q11EdgeS000G029082P07AtanDown * q11EdgeS000G029082P07AtanDown) := pow_two q11EdgeS000G029082P07AtanDown
  have hBridge8 : (q11EdgeS000G029082P07AtanDown ^ 2) = N3.frac (123707525166365056225) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G029082P07AtanDown ^ 2)) = N3.frac (-123707525166365056225) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (123707525166365056225) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G029082P07AtanH2 = N3.frac (298582741891805482906226008350994492189381934327267154435011863094748133) (((3465 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_f95334b495033e94
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G029082P07AtanH3 = N3.frac (564471325558036373248175372030171667688645489279) (((693 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_0df240800bfc299e
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-123707525166365056225 : Int) * (564471325558036373248175372030171667688645489279 : Int) * (((693 * 2 ^ 228 : Nat) : Int) : Int) = (-69829350712162227408370986775834543981344605972542647092993469711775 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((693 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G029082P07AtanDown ^ 2)) * q11EdgeS000G029082P07AtanH3) = N3.frac (-69829350712162227408370986775834543981344605972542647092993469711775) (((693 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 228 : Nat) : Int) + (-69829350712162227408370986775834543981344605972542647092993469711775 : Int) * 5) * (((3465 * 2 ^ 228 : Nat) : Int) : Int) = (298582741891805482906226008350994492189381934327267154435011863094748133 : Int) * 5 * ((693 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G029082P07AtanDown ^ 2)) * q11EdgeS000G029082P07AtanH3)) = N3.frac (298582741891805482906226008350994492189381934327267154435011863094748133) (((3465 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (298582741891805482906226008350994492189381934327267154435011863094748133 : Int) * ((3465 * 2 ^ 228 : Nat) : Int) = (298582741891805482906226008350994492189381934327267154435011863094748133 : Int) * ((3465 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G029082P07AtanDown ^ 2)) * q11EdgeS000G029082P07AtanH3)) = q11EdgeS000G029082P07AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G029082P07AtanDown ^ 2) 2 3 q11EdgeS000G029082P07AtanH3 q11EdgeS000G029082P07AtanH2 q11EdgeS000G029082P07AtanH3_exact hBridge33
private theorem root158SharedFracBridge_59409196c978a75b : q11EdgeS000G029082P07AtanH1 = N3.frac (7521497582120896013105294482638223998006377025268682260642914471088339956176472345924084946111) (((693 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS000G029082P07AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G029082P07AtanH1_exact : hsum (-q11EdgeS000G029082P07AtanDown ^ 2) 1 5 = q11EdgeS000G029082P07AtanH1 := by
  have hBridge1 : q11EdgeS000G029082P07AtanDown = N3.frac (11122388465) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (11122388465 : Int) * (11122388465 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (123707525166365056225 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS000G029082P07AtanDown * q11EdgeS000G029082P07AtanDown) = N3.frac (123707525166365056225) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G029082P07AtanDown ^ 2) = (q11EdgeS000G029082P07AtanDown * q11EdgeS000G029082P07AtanDown) := pow_two q11EdgeS000G029082P07AtanDown
  have hBridge8 : (q11EdgeS000G029082P07AtanDown ^ 2) = N3.frac (123707525166365056225) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G029082P07AtanDown ^ 2)) = N3.frac (-123707525166365056225) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (123707525166365056225) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G029082P07AtanH1 = N3.frac (7521497582120896013105294482638223998006377025268682260642914471088339956176472345924084946111) (((693 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_59409196c978a75b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G029082P07AtanH2 = N3.frac (298582741891805482906226008350994492189381934327267154435011863094748133) (((3465 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_f95334b495033e94
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((693 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-123707525166365056225 : Int) * (298582741891805482906226008350994492189381934327267154435011863094748133 : Int) * (((693 * 2 ^ 304 : Nat) : Int) : Int) = (-7387386411364561742880781722837685239850157720618121708260629725453327748820120129751755585 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((3465 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G029082P07AtanDown ^ 2)) * q11EdgeS000G029082P07AtanH2) = N3.frac (-7387386411364561742880781722837685239850157720618121708260629725453327748820120129751755585) (((693 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 304 : Nat) : Int) + (-7387386411364561742880781722837685239850157720618121708260629725453327748820120129751755585 : Int) * 3) * (((693 * 2 ^ 304 : Nat) : Int) : Int) = (7521497582120896013105294482638223998006377025268682260642914471088339956176472345924084946111 : Int) * 3 * ((693 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G029082P07AtanDown ^ 2)) * q11EdgeS000G029082P07AtanH2)) = N3.frac (7521497582120896013105294482638223998006377025268682260642914471088339956176472345924084946111) (((693 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (7521497582120896013105294482638223998006377025268682260642914471088339956176472345924084946111 : Int) * ((693 * 2 ^ 304 : Nat) : Int) = (7521497582120896013105294482638223998006377025268682260642914471088339956176472345924084946111 : Int) * ((693 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G029082P07AtanDown ^ 2)) * q11EdgeS000G029082P07AtanH2)) = q11EdgeS000G029082P07AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G029082P07AtanDown ^ 2) 1 4 q11EdgeS000G029082P07AtanH2 q11EdgeS000G029082P07AtanH1 q11EdgeS000G029082P07AtanH2_exact hBridge33
private theorem root158SharedFracBridge_f265559c05a2e170 : q11EdgeS000G029082P07AtanH0 = N3.frac (1705668927529906906217126556372659302117877942894259332461317545643364283065005256935983981920277940465520642220072993) (((693 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS000G029082P07AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G029082P07AtanH0_exact : hsum (-q11EdgeS000G029082P07AtanDown ^ 2) 0 6 = q11EdgeS000G029082P07AtanH0 := by
  have hBridge1 : q11EdgeS000G029082P07AtanDown = N3.frac (11122388465) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (11122388465 : Int) * (11122388465 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (123707525166365056225 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS000G029082P07AtanDown * q11EdgeS000G029082P07AtanDown) = N3.frac (123707525166365056225) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G029082P07AtanDown ^ 2) = (q11EdgeS000G029082P07AtanDown * q11EdgeS000G029082P07AtanDown) := pow_two q11EdgeS000G029082P07AtanDown
  have hBridge8 : (q11EdgeS000G029082P07AtanDown ^ 2) = N3.frac (123707525166365056225) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G029082P07AtanDown ^ 2)) = N3.frac (-123707525166365056225) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (123707525166365056225) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G029082P07AtanH0 = N3.frac (1705668927529906906217126556372659302117877942894259332461317545643364283065005256935983981920277940465520642220072993) (((693 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_f265559c05a2e170
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G029082P07AtanH1 = N3.frac (7521497582120896013105294482638223998006377025268682260642914471088339956176472345924084946111) (((693 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_59409196c978a75b
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-123707525166365056225 : Int) * (7521497582120896013105294482638223998006377025268682260642914471088339956176472345924084946111 : Int) * (((693 * 2 ^ 380 : Nat) : Int) : Int) = (-930465851428974664709367964810970814638264257775326344192912428028541162967677670896425244424968226916432610090975 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((693 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G029082P07AtanDown ^ 2)) * q11EdgeS000G029082P07AtanH1) = N3.frac (-930465851428974664709367964810970814638264257775326344192912428028541162967677670896425244424968226916432610090975) (((693 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 380 : Nat) : Int) + (-930465851428974664709367964810970814638264257775326344192912428028541162967677670896425244424968226916432610090975 : Int) * 1) * (((693 * 2 ^ 380 : Nat) : Int) : Int) = (1705668927529906906217126556372659302117877942894259332461317545643364283065005256935983981920277940465520642220072993 : Int) * 1 * ((693 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G029082P07AtanDown ^ 2)) * q11EdgeS000G029082P07AtanH1)) = N3.frac (1705668927529906906217126556372659302117877942894259332461317545643364283065005256935983981920277940465520642220072993) (((693 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (1705668927529906906217126556372659302117877942894259332461317545643364283065005256935983981920277940465520642220072993 : Int) * ((693 * 2 ^ 380 : Nat) : Int) = (1705668927529906906217126556372659302117877942894259332461317545643364283065005256935983981920277940465520642220072993 : Int) * ((693 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G029082P07AtanDown ^ 2)) * q11EdgeS000G029082P07AtanH1)) = q11EdgeS000G029082P07AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G029082P07AtanDown ^ 2) 0 5 q11EdgeS000G029082P07AtanH1 q11EdgeS000G029082P07AtanH0 q11EdgeS000G029082P07AtanH1_exact hBridge33
theorem q11EdgeS000G029082P07AtanP0_exact : (q11EdgeS000G029082P07AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS000G029082P07AtanP0 := by
  have hBridge1 : q11EdgeS000G029082P07AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G029082P07AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_9c23b275e5747858 : q11EdgeS000G029082P07AtanP1 = N3.frac (123707525166365056225) (((1 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS000G029082P07AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G029082P07AtanP1_exact : (q11EdgeS000G029082P07AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS000G029082P07AtanP1 := by
  have hBridge1 : q11EdgeS000G029082P07AtanP1 = N3.frac (123707525166365056225) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_9c23b275e5747858
  have hBridge2 : q11EdgeS000G029082P07AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G029082P07AtanDown = N3.frac (11122388465) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (11122388465 : Int) * (11122388465 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (123707525166365056225 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS000G029082P07AtanDown * q11EdgeS000G029082P07AtanDown) = N3.frac (123707525166365056225) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G029082P07AtanDown ^ 2) = (q11EdgeS000G029082P07AtanDown * q11EdgeS000G029082P07AtanDown) := pow_two q11EdgeS000G029082P07AtanDown
  have hBridge10 : (q11EdgeS000G029082P07AtanDown ^ 2) = N3.frac (123707525166365056225) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (123707525166365056225 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (123707525166365056225 : Int) * 1 * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G029082P07AtanP0 * (q11EdgeS000G029082P07AtanDown ^ 2)) = N3.frac (123707525166365056225) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (123707525166365056225 : Int) * ((1 * 2 ^ 76 : Nat) : Int) = (123707525166365056225 : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G029082P07AtanP0 * (q11EdgeS000G029082P07AtanDown ^ 2)) = q11EdgeS000G029082P07AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G029082P07AtanDown ^ 2) 0 q11EdgeS000G029082P07AtanP0 q11EdgeS000G029082P07AtanP1 q11EdgeS000G029082P07AtanP0_exact hBridge19
private theorem root158SharedFracBridge_ab1d7c0a88f944cd : q11EdgeS000G029082P07AtanP2 = N3.frac (15303551782786843731838518182747411250625) (((1 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS000G029082P07AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G029082P07AtanP2_exact : (q11EdgeS000G029082P07AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS000G029082P07AtanP2 := by
  have hBridge1 : q11EdgeS000G029082P07AtanP2 = N3.frac (15303551782786843731838518182747411250625) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_ab1d7c0a88f944cd
  have hBridge2 : q11EdgeS000G029082P07AtanP1 = N3.frac (123707525166365056225) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_9c23b275e5747858
  have hBridge3 : q11EdgeS000G029082P07AtanDown = N3.frac (11122388465) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (11122388465 : Int) * (11122388465 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (123707525166365056225 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS000G029082P07AtanDown * q11EdgeS000G029082P07AtanDown) = N3.frac (123707525166365056225) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G029082P07AtanDown ^ 2) = (q11EdgeS000G029082P07AtanDown * q11EdgeS000G029082P07AtanDown) := pow_two q11EdgeS000G029082P07AtanDown
  have hBridge10 : (q11EdgeS000G029082P07AtanDown ^ 2) = N3.frac (123707525166365056225) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (123707525166365056225 : Int) * (123707525166365056225 : Int) * (((1 * 2 ^ 152 : Nat) : Int) : Int) = (15303551782786843731838518182747411250625 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G029082P07AtanP1 * (q11EdgeS000G029082P07AtanDown ^ 2)) = N3.frac (15303551782786843731838518182747411250625) (((1 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (15303551782786843731838518182747411250625 : Int) * ((1 * 2 ^ 152 : Nat) : Int) = (15303551782786843731838518182747411250625 : Int) * ((1 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G029082P07AtanP1 * (q11EdgeS000G029082P07AtanDown ^ 2)) = q11EdgeS000G029082P07AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G029082P07AtanDown ^ 2) 1 q11EdgeS000G029082P07AtanP1 q11EdgeS000G029082P07AtanP2 q11EdgeS000G029082P07AtanP1_exact hBridge19
private theorem root158SharedFracBridge_fdebb34c2e68a766 : q11EdgeS000G029082P07AtanP3 = N3.frac (1893164517303874293413039028692783846065431350808425691390625) (((1 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS000G029082P07AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G029082P07AtanP3_exact : (q11EdgeS000G029082P07AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS000G029082P07AtanP3 := by
  have hBridge1 : q11EdgeS000G029082P07AtanP3 = N3.frac (1893164517303874293413039028692783846065431350808425691390625) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_fdebb34c2e68a766
  have hBridge2 : q11EdgeS000G029082P07AtanP2 = N3.frac (15303551782786843731838518182747411250625) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_ab1d7c0a88f944cd
  have hBridge3 : q11EdgeS000G029082P07AtanDown = N3.frac (11122388465) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (11122388465 : Int) * (11122388465 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (123707525166365056225 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS000G029082P07AtanDown * q11EdgeS000G029082P07AtanDown) = N3.frac (123707525166365056225) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G029082P07AtanDown ^ 2) = (q11EdgeS000G029082P07AtanDown * q11EdgeS000G029082P07AtanDown) := pow_two q11EdgeS000G029082P07AtanDown
  have hBridge10 : (q11EdgeS000G029082P07AtanDown ^ 2) = N3.frac (123707525166365056225) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (15303551782786843731838518182747411250625 : Int) * (123707525166365056225 : Int) * (((1 * 2 ^ 228 : Nat) : Int) : Int) = (1893164517303874293413039028692783846065431350808425691390625 : Int) * ((1 * 2 ^ 152 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G029082P07AtanP2 * (q11EdgeS000G029082P07AtanDown ^ 2)) = N3.frac (1893164517303874293413039028692783846065431350808425691390625) (((1 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1893164517303874293413039028692783846065431350808425691390625 : Int) * ((1 * 2 ^ 228 : Nat) : Int) = (1893164517303874293413039028692783846065431350808425691390625 : Int) * ((1 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G029082P07AtanP2 * (q11EdgeS000G029082P07AtanDown ^ 2)) = q11EdgeS000G029082P07AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G029082P07AtanDown ^ 2) 2 q11EdgeS000G029082P07AtanP2 q11EdgeS000G029082P07AtanP3 q11EdgeS000G029082P07AtanP2_exact hBridge19
private theorem root158SharedFracBridge_6abb72c75b677b9d : q11EdgeS000G029082P07AtanP4 = N3.frac (234198697168438383113684893201980660113329873268364323134469466305060826562890625) (((1 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS000G029082P07AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G029082P07AtanP4_exact : (q11EdgeS000G029082P07AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS000G029082P07AtanP4 := by
  have hBridge1 : q11EdgeS000G029082P07AtanP4 = N3.frac (234198697168438383113684893201980660113329873268364323134469466305060826562890625) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_6abb72c75b677b9d
  have hBridge2 : q11EdgeS000G029082P07AtanP3 = N3.frac (1893164517303874293413039028692783846065431350808425691390625) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_fdebb34c2e68a766
  have hBridge3 : q11EdgeS000G029082P07AtanDown = N3.frac (11122388465) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (11122388465 : Int) * (11122388465 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (123707525166365056225 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS000G029082P07AtanDown * q11EdgeS000G029082P07AtanDown) = N3.frac (123707525166365056225) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G029082P07AtanDown ^ 2) = (q11EdgeS000G029082P07AtanDown * q11EdgeS000G029082P07AtanDown) := pow_two q11EdgeS000G029082P07AtanDown
  have hBridge10 : (q11EdgeS000G029082P07AtanDown ^ 2) = N3.frac (123707525166365056225) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1893164517303874293413039028692783846065431350808425691390625 : Int) * (123707525166365056225 : Int) * (((1 * 2 ^ 304 : Nat) : Int) : Int) = (234198697168438383113684893201980660113329873268364323134469466305060826562890625 : Int) * ((1 * 2 ^ 228 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G029082P07AtanP3 * (q11EdgeS000G029082P07AtanDown ^ 2)) = N3.frac (234198697168438383113684893201980660113329873268364323134469466305060826562890625) (((1 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (234198697168438383113684893201980660113329873268364323134469466305060826562890625 : Int) * ((1 * 2 ^ 304 : Nat) : Int) = (234198697168438383113684893201980660113329873268364323134469466305060826562890625 : Int) * ((1 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G029082P07AtanP3 * (q11EdgeS000G029082P07AtanDown ^ 2)) = q11EdgeS000G029082P07AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G029082P07AtanDown ^ 2) 3 q11EdgeS000G029082P07AtanP3 q11EdgeS000G029082P07AtanP4 q11EdgeS000G029082P07AtanP3_exact hBridge19
private theorem root158SharedFracBridge_42a1199921132fec : q11EdgeS000G029082P07AtanP5 = N3.frac (28972141223894499912244751670062630384966890931709750451529014996720050825936643477633397326650390625) (((1 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS000G029082P07AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G029082P07AtanP5_exact : (q11EdgeS000G029082P07AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS000G029082P07AtanP5 := by
  have hBridge1 : q11EdgeS000G029082P07AtanP5 = N3.frac (28972141223894499912244751670062630384966890931709750451529014996720050825936643477633397326650390625) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_42a1199921132fec
  have hBridge2 : q11EdgeS000G029082P07AtanP4 = N3.frac (234198697168438383113684893201980660113329873268364323134469466305060826562890625) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_6abb72c75b677b9d
  have hBridge3 : q11EdgeS000G029082P07AtanDown = N3.frac (11122388465) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (11122388465 : Int) * (11122388465 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (123707525166365056225 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS000G029082P07AtanDown * q11EdgeS000G029082P07AtanDown) = N3.frac (123707525166365056225) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G029082P07AtanDown ^ 2) = (q11EdgeS000G029082P07AtanDown * q11EdgeS000G029082P07AtanDown) := pow_two q11EdgeS000G029082P07AtanDown
  have hBridge10 : (q11EdgeS000G029082P07AtanDown ^ 2) = N3.frac (123707525166365056225) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (234198697168438383113684893201980660113329873268364323134469466305060826562890625 : Int) * (123707525166365056225 : Int) * (((1 * 2 ^ 380 : Nat) : Int) : Int) = (28972141223894499912244751670062630384966890931709750451529014996720050825936643477633397326650390625 : Int) * ((1 * 2 ^ 304 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G029082P07AtanP4 * (q11EdgeS000G029082P07AtanDown ^ 2)) = N3.frac (28972141223894499912244751670062630384966890931709750451529014996720050825936643477633397326650390625) (((1 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (28972141223894499912244751670062630384966890931709750451529014996720050825936643477633397326650390625 : Int) * ((1 * 2 ^ 380 : Nat) : Int) = (28972141223894499912244751670062630384966890931709750451529014996720050825936643477633397326650390625 : Int) * ((1 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G029082P07AtanP4 * (q11EdgeS000G029082P07AtanDown ^ 2)) = q11EdgeS000G029082P07AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G029082P07AtanDown ^ 2) 4 q11EdgeS000G029082P07AtanP4 q11EdgeS000G029082P07AtanP5 q11EdgeS000G029082P07AtanP4_exact hBridge19
private theorem root158SharedFracBridge_f373ce974e28888a : q11EdgeS000G029082P07AtanP6 = N3.frac (3584071889578411348928364214711920277465183437373167451343622180181464322699027417667227821065796040687910052246337890625) (((1 * 2 ^ 456 : Nat) : Int)) := by simp only [q11EdgeS000G029082P07AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G029082P07AtanP6_exact : (q11EdgeS000G029082P07AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS000G029082P07AtanP6 := by
  have hBridge1 : q11EdgeS000G029082P07AtanP6 = N3.frac (3584071889578411348928364214711920277465183437373167451343622180181464322699027417667227821065796040687910052246337890625) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_f373ce974e28888a
  have hBridge2 : q11EdgeS000G029082P07AtanP5 = N3.frac (28972141223894499912244751670062630384966890931709750451529014996720050825936643477633397326650390625) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_42a1199921132fec
  have hBridge3 : q11EdgeS000G029082P07AtanDown = N3.frac (11122388465) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (11122388465 : Int) * (11122388465 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (123707525166365056225 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS000G029082P07AtanDown * q11EdgeS000G029082P07AtanDown) = N3.frac (123707525166365056225) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G029082P07AtanDown ^ 2) = (q11EdgeS000G029082P07AtanDown * q11EdgeS000G029082P07AtanDown) := pow_two q11EdgeS000G029082P07AtanDown
  have hBridge10 : (q11EdgeS000G029082P07AtanDown ^ 2) = N3.frac (123707525166365056225) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (28972141223894499912244751670062630384966890931709750451529014996720050825936643477633397326650390625 : Int) * (123707525166365056225 : Int) * (((1 * 2 ^ 456 : Nat) : Int) : Int) = (3584071889578411348928364214711920277465183437373167451343622180181464322699027417667227821065796040687910052246337890625 : Int) * ((1 * 2 ^ 380 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G029082P07AtanP5 * (q11EdgeS000G029082P07AtanDown ^ 2)) = N3.frac (3584071889578411348928364214711920277465183437373167451343622180181464322699027417667227821065796040687910052246337890625) (((1 * 2 ^ 456 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3584071889578411348928364214711920277465183437373167451343622180181464322699027417667227821065796040687910052246337890625 : Int) * ((1 * 2 ^ 456 : Nat) : Int) = (3584071889578411348928364214711920277465183437373167451343622180181464322699027417667227821065796040687910052246337890625 : Int) * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G029082P07AtanP5 * (q11EdgeS000G029082P07AtanDown ^ 2)) = q11EdgeS000G029082P07AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G029082P07AtanDown ^ 2) 5 q11EdgeS000G029082P07AtanP5 q11EdgeS000G029082P07AtanP6 q11EdgeS000G029082P07AtanP5_exact hBridge19
def q11EdgeS000G029082P07AtanSeries : QI := ⟨((18634417435411363234658997417464740385394283402305716690972691124711742056976885708117623779799613662399115541844004527306084877500955592229257828179035 : Rat) / (9009 * 2 ^ 494)), ((18634417435830441054209188877525566384330574063405676325572943226923039990073786380502394260820362094390721212232088069103715067375392466645263205983141 : Rat) / (9009 * 2 ^ 494))⟩
def q11EdgeS000G029082P07AtanShifted : QI := ⟨((18634417435411363234658997417464740385394283402305716690972691124711742056976885708117623779799613662399115541844004527306084877500955592229257828179035 : Rat) / (9009 * 2 ^ 494)), ((18634417435830441054209188877525566384330574063405676325572943226923039990073786380502394260820362094390721212232088069103715067375392466645263205983141 : Rat) / (9009 * 2 ^ 494))⟩
def q11EdgeS000G029082P07AtanPositive : QI := ⟨((67249153913599022675270660471274198092910213601299956189004922340545296294994176889754919205169784320790093383808214295503229896139262725336716620287759399841680883563 : Rat) / (859165191650390625 * 2 ^ 494)), ((67249153913638989050798432977416716873241030603661964016206429991614360615857180177530012012052011480785201726297304409491614534625305200085260323099614762987281416341 : Rat) / (859165191650390625 * 2 ^ 494))⟩
def q11EdgeS000G029082P07AtanValue : QI := ⟨((420660882187 : Rat) / 274877906944), ((841321764375 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_757c1a749b959dcd : q11EdgeS000G029082P07AtanSeries.lo = N3.frac (18634417435411363234658997417464740385394283402305716690972691124711742056976885708117623779799613662399115541844004527306084877500955592229257828179035) (((9009 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS000G029082P07AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_690b60129e964dfe : q11EdgeS000G029082P07AtanSeries.hi = N3.frac (18634417435830441054209188877525566384330574063405676325572943226923039990073786380502394260820362094390721212232088069103715067375392466645263205983141) (((9009 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS000G029082P07AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G029082P07AtanSeries_exact : atser q11EdgeS000G029082P07AtanRatio = q11EdgeS000G029082P07AtanSeries := by
  refine q11Atser082_exact q11EdgeS000G029082P07AtanRatio q11EdgeS000G029082P07AtanDown q11EdgeS000G029082P07AtanUp q11EdgeS000G029082P07AtanH0 q11EdgeS000G029082P07AtanP6 q11EdgeS000G029082P07AtanSeries
    q11EdgeS000G029082P07AtanDown_exact q11EdgeS000G029082P07AtanUp_exact q11EdgeS000G029082P07AtanH0_exact q11EdgeS000G029082P07AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G029082P07AtanDown = N3.frac (11122388465) (274877906944) := rfl
  have hBridge5 : q11EdgeS000G029082P07AtanUp = N3.frac (44489553861) (1099511627776) := rfl
  have hBridge6 : q11EdgeS000G029082P07AtanH0 = N3.frac (1705668927529906906217126556372659302117877942894259332461317545643364283065005256935983981920277940465520642220072993) (((693 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_f265559c05a2e170
  have hBridge7 : q11EdgeS000G029082P07AtanP6 = N3.frac (3584071889578411348928364214711920277465183437373167451343622180181464322699027417667227821065796040687910052246337890625) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_f373ce974e28888a
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt10 : (0 : Int) * 274877906944 ≤ (11122388465 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 11122388465 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS000G029082P07AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((693 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt14 : (((693 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt15 : (11122388465 : Int) * (1705668927529906906217126556372659302117877942894259332461317545643364283065005256935983981920277940465520642220072993 : Int) * (((693 * 2 ^ 418 : Nat) : Int) : Int) = (18971112404667557516233205196044438063250835702325038714086358328365865905755209314909149483934867914627663521247931848801225745 : Int) * 274877906944 * ((693 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS000G029082P07AtanDown * q11EdgeS000G029082P07AtanH0) = N3.frac (18971112404667557516233205196044438063250835702325038714086358328365865905755209314909149483934867914627663521247931848801225745) (((693 * 2 ^ 418 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (11122388465 : Int) * (3584071889578411348928364214711920277465183437373167451343622180181464322699027417667227821065796040687910052246337890625 : Int) * (((1 * 2 ^ 494 : Nat) : Int) : Int) = (39863439842377676100345928253030645392078355702948367561337752088168470389596700216980711925549293888989881430062215893179931640625 : Int) * 274877906944 * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS000G029082P07AtanDown * q11EdgeS000G029082P07AtanP6) = N3.frac (39863439842377676100345928253030645392078355702948367561337752088168470389596700216980711925549293888989881430062215893179931640625) (((1 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (39863439842377676100345928253030645392078355702948367561337752088168470389596700216980711925549293888989881430062215893179931640625 : Int) * 1 * (((13 * 2 ^ 494 : Nat) : Int) : Int) = (39863439842377676100345928253030645392078355702948367561337752088168470389596700216980711925549293888989881430062215893179931640625 : Int) * ((1 * 2 ^ 494 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS000G029082P07AtanDown * q11EdgeS000G029082P07AtanP6) / (13 : Rat)) = N3.frac (39863439842377676100345928253030645392078355702948367561337752088168470389596700216980711925549293888989881430062215893179931640625) (((13 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((693 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt30 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((9009 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt32 : ((18971112404667557516233205196044438063250835702325038714086358328365865905755209314909149483934867914627663521247931848801225745 : Int) * ((13 * 2 ^ 494 : Nat) : Int) - (39863439842377676100345928253030645392078355702948367561337752088168470389596700216980711925549293888989881430062215893179931640625 : Int) * ((693 * 2 ^ 418 : Nat) : Int)) * (((9009 * 2 ^ 494 : Nat) : Int) : Int) = (18634417435411363234658997417464740385394283402305716690972691124711742056976885708117623779799613662399115541844004527306084877500955592229257828179035 : Int) * ((693 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS000G029082P07AtanDown * q11EdgeS000G029082P07AtanH0) - ((q11EdgeS000G029082P07AtanDown * q11EdgeS000G029082P07AtanP6) / (13 : Rat))) = N3.frac (18634417435411363234658997417464740385394283402305716690972691124711742056976885708117623779799613662399115541844004527306084877500955592229257828179035) (((9009 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((693 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt35 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((9009 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt37 : ((18971112404667557516233205196044438063250835702325038714086358328365865905755209314909149483934867914627663521247931848801225745 : Int) * ((13 * 2 ^ 494 : Nat) : Int) + (39863439842377676100345928253030645392078355702948367561337752088168470389596700216980711925549293888989881430062215893179931640625 : Int) * ((693 * 2 ^ 418 : Nat) : Int)) * (((9009 * 2 ^ 494 : Nat) : Int) : Int) = (18634417435411363289909725039000199460473739961006191204393292128998179496991010102319123739780640163134382270655325857446060539567186820176643082085285 : Int) * ((693 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS000G029082P07AtanDown * q11EdgeS000G029082P07AtanH0) + ((q11EdgeS000G029082P07AtanDown * q11EdgeS000G029082P07AtanP6) / (13 : Rat))) = N3.frac (18634417435411363289909725039000199460473739961006191204393292128998179496991010102319123739780640163134382270655325857446060539567186820176643082085285) (((9009 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((44489553861 : Int) * 274877906944 - (11122388465 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge43 : (q11EdgeS000G029082P07AtanUp - q11EdgeS000G029082P07AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((9009 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((9009 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt47 : ((18634417435411363289909725039000199460473739961006191204393292128998179496991010102319123739780640163134382270655325857446060539567186820176643082085285 : Int) * 1099511627776 + (1 : Int) * ((9009 * 2 ^ 494 : Nat) : Int)) * (((9009 * 2 ^ 494 : Nat) : Int) : Int) = (18634417435830441054209188877525566384330574063405676325572943226923039990073786380502394260820362094390721212232088069103715067375392466645263205983141 : Int) * ((9009 * 2 ^ 494 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS000G029082P07AtanDown * q11EdgeS000G029082P07AtanH0) + ((q11EdgeS000G029082P07AtanDown * q11EdgeS000G029082P07AtanP6) / (13 : Rat))) + (q11EdgeS000G029082P07AtanUp - q11EdgeS000G029082P07AtanDown)) = N3.frac (18634417435830441054209188877525566384330574063405676325572943226923039990073786380502394260820362094390721212232088069103715067375392466645263205983141) (((9009 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS000G029082P07AtanSeries.lo = N3.frac (18634417435411363234658997417464740385394283402305716690972691124711742056976885708117623779799613662399115541844004527306084877500955592229257828179035) (((9009 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_757c1a749b959dcd
  have hBridge52 : q11EdgeS000G029082P07AtanSeries.hi = N3.frac (18634417435830441054209188877525566384330574063405676325572943226923039990073786380502394260820362094390721212232088069103715067375392466645263205983141) (((9009 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_690b60129e964dfe
  have hInt53 : (((9009 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt54 : (((9009 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt55 : (18634417435411363234658997417464740385394283402305716690972691124711742056976885708117623779799613662399115541844004527306084877500955592229257828179035 : Int) * ((9009 * 2 ^ 494 : Nat) : Int) = (18634417435411363234658997417464740385394283402305716690972691124711742056976885708117623779799613662399115541844004527306084877500955592229257828179035 : Int) * ((9009 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS000G029082P07AtanDown * q11EdgeS000G029082P07AtanH0) - ((q11EdgeS000G029082P07AtanDown * q11EdgeS000G029082P07AtanP6) / (13 : Rat))) = q11EdgeS000G029082P07AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((9009 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt58 : (((9009 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt59 : (18634417435830441054209188877525566384330574063405676325572943226923039990073786380502394260820362094390721212232088069103715067375392466645263205983141 : Int) * ((9009 * 2 ^ 494 : Nat) : Int) = (18634417435830441054209188877525566384330574063405676325572943226923039990073786380502394260820362094390721212232088069103715067375392466645263205983141 : Int) * ((9009 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS000G029082P07AtanDown * q11EdgeS000G029082P07AtanH0) + ((q11EdgeS000G029082P07AtanDown * q11EdgeS000G029082P07AtanP6) / (13 : Rat))) + (q11EdgeS000G029082P07AtanUp - q11EdgeS000G029082P07AtanDown)) = q11EdgeS000G029082P07AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_2cee49d72e99d847 : q11EdgeS000G029082P07AtanShifted.lo = N3.frac (18634417435411363234658997417464740385394283402305716690972691124711742056976885708117623779799613662399115541844004527306084877500955592229257828179035) (((9009 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS000G029082P07AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_ae9568f1dac4c0a1 : q11EdgeS000G029082P07AtanShifted.hi = N3.frac (18634417435830441054209188877525566384330574063405676325572943226923039990073786380502394260820362094390721212232088069103715067375392466645263205983141) (((9009 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS000G029082P07AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G029082P07AtanShifted_exact : atanS q11EdgeS000G029082P07AtanReduced = q11EdgeS000G029082P07AtanShifted := by
  refine q11AtanS082_exact q11EdgeS000G029082P07AtanReduced q11EdgeS000G029082P07AtanRatio q11EdgeS000G029082P07AtanIndex q11EdgeS000G029082P07AtanSeries q11EdgeS000G029082P07AtanShifted
    q11EdgeS000G029082P07AtanIndex_exact q11EdgeS000G029082P07AtanRatio_exact q11EdgeS000G029082P07AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G029082P07AtanSeries.lo = N3.frac (18634417435411363234658997417464740385394283402305716690972691124711742056976885708117623779799613662399115541844004527306084877500955592229257828179035) (((9009 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_757c1a749b959dcd
  have hBridge5 : q11EdgeS000G029082P07AtanSeries.hi = N3.frac (18634417435830441054209188877525566384330574063405676325572943226923039990073786380502394260820362094390721212232088069103715067375392466645263205983141) (((9009 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_690b60129e964dfe
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((9009 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt8 : (((9009 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt9 : ((0 : Int) * ((9009 * 2 ^ 494 : Nat) : Int) + (18634417435411363234658997417464740385394283402305716690972691124711742056976885708117623779799613662399115541844004527306084877500955592229257828179035 : Int) * 1) * (((9009 * 2 ^ 494 : Nat) : Int) : Int) = (18634417435411363234658997417464740385394283402305716690972691124711742056976885708117623779799613662399115541844004527306084877500955592229257828179035 : Int) * 1 * ((9009 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS000G029082P07AtanSeries.lo) = N3.frac (18634417435411363234658997417464740385394283402305716690972691124711742056976885708117623779799613662399115541844004527306084877500955592229257828179035) (((9009 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((9009 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt13 : (((9009 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt14 : ((0 : Int) * ((9009 * 2 ^ 494 : Nat) : Int) + (18634417435830441054209188877525566384330574063405676325572943226923039990073786380502394260820362094390721212232088069103715067375392466645263205983141 : Int) * 1) * (((9009 * 2 ^ 494 : Nat) : Int) : Int) = (18634417435830441054209188877525566384330574063405676325572943226923039990073786380502394260820362094390721212232088069103715067375392466645263205983141 : Int) * 1 * ((9009 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS000G029082P07AtanSeries.hi) = N3.frac (18634417435830441054209188877525566384330574063405676325572943226923039990073786380502394260820362094390721212232088069103715067375392466645263205983141) (((9009 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS000G029082P07AtanShifted.lo = N3.frac (18634417435411363234658997417464740385394283402305716690972691124711742056976885708117623779799613662399115541844004527306084877500955592229257828179035) (((9009 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_2cee49d72e99d847
  have hBridge17 : q11EdgeS000G029082P07AtanShifted.hi = N3.frac (18634417435830441054209188877525566384330574063405676325572943226923039990073786380502394260820362094390721212232088069103715067375392466645263205983141) (((9009 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_ae9568f1dac4c0a1
  have hInt18 : (((9009 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt19 : (((9009 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt20 : (18634417435411363234658997417464740385394283402305716690972691124711742056976885708117623779799613662399115541844004527306084877500955592229257828179035 : Int) * ((9009 * 2 ^ 494 : Nat) : Int) = (18634417435411363234658997417464740385394283402305716690972691124711742056976885708117623779799613662399115541844004527306084877500955592229257828179035 : Int) * ((9009 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS000G029082P07AtanSeries.lo) = q11EdgeS000G029082P07AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((9009 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt23 : (((9009 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt24 : (18634417435830441054209188877525566384330574063405676325572943226923039990073786380502394260820362094390721212232088069103715067375392466645263205983141 : Int) * ((9009 * 2 ^ 494 : Nat) : Int) = (18634417435830441054209188877525566384330574063405676325572943226923039990073786380502394260820362094390721212232088069103715067375392466645263205983141 : Int) * ((9009 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS000G029082P07AtanSeries.hi) = q11EdgeS000G029082P07AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS000G029082P07AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_268b2d119ae6611a : q11EdgeS000G029082P07AtanPositive.lo = N3.frac (67249153913599022675270660471274198092910213601299956189004922340545296294994176889754919205169784320790093383808214295503229896139262725336716620287759399841680883563) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS000G029082P07AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_2d720bf35f7f2a8f : q11EdgeS000G029082P07AtanPositive.hi = N3.frac (67249153913638989050798432977416716873241030603661964016206429991614360615857180177530012012052011480785201726297304409491614534625305200085260323099614762987281416341) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS000G029082P07AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G029082P07AtanPositive_exact : atanP q11EdgeS000G029082P07AtanMagnitude = q11EdgeS000G029082P07AtanPositive := by
  refine q11AtanP082_exact q11EdgeS000G029082P07AtanMagnitude q11EdgeS000G029082P07AtanReduced q11EdgeS000G029082P07AtanShifted q11EdgeS000G029082P07AtanPositive
    q11EdgeS000G029082P07AtanReduced_exact q11EdgeS000G029082P07AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G029082P07AtanMagnitude = N3.frac (800466839980989645923) (32389300568750000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (32389300568750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 32389300568749999999 rfl
  have hInt7 : (1 : Int) * 32389300568750000000 < (800466839980989645923 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 768077539412239645922 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS000G029082P07AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS000G029082P07AtanShifted.lo = N3.frac (18634417435411363234658997417464740385394283402305716690972691124711742056976885708117623779799613662399115541844004527306084877500955592229257828179035) (((9009 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_2cee49d72e99d847
  have hBridge24 : q11EdgeS000G029082P07AtanShifted.hi = N3.frac (18634417435830441054209188877525566384330574063405676325572943226923039990073786380502394260820362094390721212232088069103715067375392466645263205983141) (((9009 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_ae9568f1dac4c0a1
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((9009 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt32 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((9009 * 2 ^ 494 : Nat) : Int) - (18634417435830441054209188877525566384330574063405676325572943226923039990073786380502394260820362094390721212232088069103715067375392466645263205983141 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) = (67249153913599022675270660471274198092910213601299956189004922340545296294994176889754919205169784320790093383808214295503229896139262725336716620287759399841680883563 : Int) * 100000000000000000000 * ((9009 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G029082P07AtanShifted.hi) = N3.frac (67249153913599022675270660471274198092910213601299956189004922340545296294994176889754919205169784320790093383808214295503229896139262725336716620287759399841680883563) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((9009 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt42 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((9009 * 2 ^ 494 : Nat) : Int) - (18634417435411363234658997417464740385394283402305716690972691124711742056976885708117623779799613662399115541844004527306084877500955592229257828179035 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) = (67249153913638989050798432977416716873241030603661964016206429991614360615857180177530012012052011480785201726297304409491614534625305200085260323099614762987281416341 : Int) * 200000000000000000000 * ((9009 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G029082P07AtanShifted.lo) = N3.frac (67249153913638989050798432977416716873241030603661964016206429991614360615857180177530012012052011480785201726297304409491614534625305200085260323099614762987281416341) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS000G029082P07AtanPositive.lo = N3.frac (67249153913599022675270660471274198092910213601299956189004922340545296294994176889754919205169784320790093383808214295503229896139262725336716620287759399841680883563) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_268b2d119ae6611a
  have hBridge46 : q11EdgeS000G029082P07AtanPositive.hi = N3.frac (67249153913638989050798432977416716873241030603661964016206429991614360615857180177530012012052011480785201726297304409491614534625305200085260323099614762987281416341) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_2d720bf35f7f2a8f
  have hInt47 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (67249153913599022675270660471274198092910213601299956189004922340545296294994176889754919205169784320790093383808214295503229896139262725336716620287759399841680883563 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) = (67249153913599022675270660471274198092910213601299956189004922340545296294994176889754919205169784320790093383808214295503229896139262725336716620287759399841680883563 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G029082P07AtanShifted.hi) = q11EdgeS000G029082P07AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (67249153913638989050798432977416716873241030603661964016206429991614360615857180177530012012052011480785201726297304409491614534625305200085260323099614762987281416341 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) = (67249153913638989050798432977416716873241030603661964016206429991614360615857180177530012012052011480785201726297304409491614534625305200085260323099614762987281416341 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G029082P07AtanShifted.lo) = q11EdgeS000G029082P07AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS000G029082P07AtanValue_exact : atanI q11EdgeS000G029082P07AtanArgument = q11EdgeS000G029082P07AtanValue := by
  refine q11AtanI082_exact q11EdgeS000G029082P07AtanArgument q11EdgeS000G029082P07AtanMagnitude q11EdgeS000G029082P07AtanPositive q11EdgeS000G029082P07AtanValue
    q11EdgeS000G029082P07AtanMagnitude_exact q11EdgeS000G029082P07AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G029082P07AtanArgument = N3.frac (800466839980989645923) (32389300568750000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (32389300568750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 32389300568749999999 rfl
  have hInt7 : (0 : Int) * 32389300568750000000 ≤ (800466839980989645923 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 800466839980989645923 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS000G029082P07AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G029082P07AtanPositive.lo = N3.frac (67249153913599022675270660471274198092910213601299956189004922340545296294994176889754919205169784320790093383808214295503229896139262725336716620287759399841680883563) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_268b2d119ae6611a
  have hBridge10 : q11EdgeS000G029082P07AtanPositive.hi = N3.frac (67249153913638989050798432977416716873241030603661964016206429991614360615857180177530012012052011480785201726297304409491614534625305200085260323099614762987281416341) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_2d720bf35f7f2a8f
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1682643528748 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) ≤ (67249153913599022675270660471274198092910213601299956189004922340545296294994176889754919205169784320790093383808214295503229896139262725336716620287759399841680883563 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 40646847674597902733591222956262224498944926776609393363210678595616147426954792817077417810838228572741979069963807408647610199005778860760157858971384978296052645888 rfl
  have hInt13 : (67249153913599022675270660471274198092910213601299956189004922340545296294994176889754919205169784320790093383808214295503229896139262725336716620287759399841680883563 : Int) * 1099511627776 < ((1682643528748 : Int)+1) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 3296640903209556660966291798748143076819324265997989602555173043860374440275314169897328568066457627537522215149868006454094196142202642871667446628615021703947354111 rfl
  have hBridge14 : (rdn q11EdgeS000G029082P07AtanPositive.lo) = N3.frac (1682643528748) 1099511627776 := root129_rdn_cert (1682643528748 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1682643528750 : Int)-1) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) < (67249153913638989050798432977416716873241030603661964016206429991614360615857180177530012012052011480785201726297304409491614534625305200085260323099614762987281416341 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 40646853709638482663213491007438630966208738639984618585709964985464327597356739314649071642352704220119252537368313412127763470904460321265811156266226466087675887615 rfl
  have hInt17 : (67249153913638989050798432977416716873241030603661964016206429991614360615857180177530012012052011480785201726297304409491614534625305200085260323099614762987281416341 : Int) * 1099511627776 ≤ (1682643528750 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 3296634868168976731344023747571736609555512402622764380055886654012194269873367672325674736551981980160248747745362002973940924243521182366014149333773533912324112384 rfl
  have hBridge18 : (rup q11EdgeS000G029082P07AtanPositive.hi) = N3.frac (1682643528750) 1099511627776 := root129_rup_cert (1682643528750 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS000G029082P07AtanValue.lo = N3.frac (420660882187) (274877906944) := rfl
  have hBridge20 : q11EdgeS000G029082P07AtanValue.hi = N3.frac (841321764375) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1682643528748 : Int) * 274877906944 = (420660882187 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS000G029082P07AtanPositive.lo) = q11EdgeS000G029082P07AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1682643528750 : Int) * 549755813888 = (841321764375 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS000G029082P07AtanPositive.hi) = q11EdgeS000G029082P07AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS000G029082P07 : EV := ⟨⟨((-242904836313 : Rat) / 274877906944), ((-485809672625 : Rat) / 549755813888)⟩, ⟨((544806750715 : Rat) / 2199023255552), ((544806750717 : Rat) / 2199023255552)⟩, ⟨((420660882187 : Rat) / 274877906944), ((841321764375 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS000G029082P07AtU_exact : edge q11EdgeS000G029082P07U q11EdgeS000G029082Y = q11EdgeS000G029082P07 := by
  refine q11Edge082_exact q11EdgeS000G029082P07U q11EdgeS000G029082Y q11EdgeS000G029082P07LogArgument q11EdgeS000G029082P07AtanArgument q11EdgeS000G029082P07LogValue q11EdgeS000G029082P07AtanValue q11EdgeS000G029082P07
    q11EdgeS000G029082P07LogArgument_exact q11EdgeS000G029082P07AtanArgument_exact q11EdgeS000G029082P07LogValue_exact q11EdgeS000G029082P07AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G029082P07U = N3.frac (800466839980989645923) (625320075297216400625) := rfl
  have hBridge5 : q11EdgeS000G029082Y = N3.frac (51822880910000000) (1000512120475546241) := rfl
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
  have hInt17 : 0 < (625320075297216400625 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 625320075297216400624 rfl
  have hInt18 : (0 : Int) * 625320075297216400625 ≤ (800466839980989645923 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 800466839980989645923 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS000G029082P07U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1000512120475546241 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1000512120475546240 rfl
  have hInt22 : (0 : Int) * 1000512120475546241 ≤ (51822880910000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 51822880910000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS000G029082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS000G029082P07LogValue.lo = N3.frac (544806750715) (1099511627776) := rfl
  have hBridge25 : q11EdgeS000G029082P07LogValue.hi = N3.frac (544806750717) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (544806750715 : Int) * (2199023255552 : Int) = (544806750715 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G029082P07LogValue.lo) = N3.frac (544806750715) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (544806750717 : Int) * (2199023255552 : Int) = (544806750717 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G029082P07LogValue.hi) = N3.frac (544806750717) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS000G029082P07AtanValue.lo = N3.frac (420660882187) (274877906944) := rfl
  have hBridge37 : q11EdgeS000G029082P07AtanValue.hi = N3.frac (841321764375) (549755813888) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((544806750715 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1654216504837 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G029082P07LogValue.lo) - (1 : Rat)) = N3.frac (-1654216504837) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (625320075297216400625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (1375093387742106583305834987520000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (800466839980989645923 : Int) * (-1654216504837 : Int) * (1375093387742106583305834987520000 : Int) = (-1324145458271270863603031246829551 : Int) * 625320075297216400625 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS000G029082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G029082P07LogValue.lo) - (1 : Rat))) = N3.frac (-1324145458271270863603031246829551) (1375093387742106583305834987520000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1000512120475546241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (2148583418347041536415367168 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (51822880910000000 : Int) * (420660882187 : Int) * (2148583418347041536415367168 : Int) = (170311396883378448048203125 : Int) * 1000512120475546241 * 274877906944 := rfl
  have hBridge52 : (q11EdgeS000G029082Y * q11EdgeS000G029082P07AtanValue.lo) = N3.frac (170311396883378448048203125) (2148583418347041536415367168) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (1375093387742106583305834987520000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2148583418347041536415367168 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (1375093387742106583305834987520000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-1324145458271270863603031246829551 : Int) * 2148583418347041536415367168 + (170311396883378448048203125 : Int) * 1375093387742106583305834987520000) * (1375093387742106583305834987520000 : Int) = (-1215146164265908656852181246829551 : Int) * 1375093387742106583305834987520000 * 2148583418347041536415367168 := rfl
  have hBridge57 : ((q11EdgeS000G029082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G029082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS000G029082Y * q11EdgeS000G029082P07AtanValue.lo)) = N3.frac (-1215146164265908656852181246829551) (1375093387742106583305834987520000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((544806750717 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1654216504835 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G029082P07LogValue.hi) - (1 : Rat)) = N3.frac (-1654216504835) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (625320075297216400625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (275018677548421316661166997504000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (800466839980989645923 : Int) * (-1654216504835 : Int) * (275018677548421316661166997504000 : Int) = (-264829091653933985984613853507541 : Int) * 625320075297216400625 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS000G029082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G029082P07LogValue.hi) - (1 : Rat))) = N3.frac (-264829091653933985984613853507541) (275018677548421316661166997504000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1000512120475546241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (4297166836694083072830734336 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (51822880910000000 : Int) * (841321764375 : Int) * (4297166836694083072830734336 : Int) = (340622793767161762353515625 : Int) * 1000512120475546241 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS000G029082Y * q11EdgeS000G029082P07AtanValue.hi) = N3.frac (340622793767161762353515625) (4297166836694083072830734336) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (275018677548421316661166997504000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (4297166836694083072830734336 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (275018677548421316661166997504000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-264829091653933985984613853507541 : Int) * 4297166836694083072830734336 + (340622793767161762353515625 : Int) * 275018677548421316661166997504000) * (275018677548421316661166997504000 : Int) = (-243029232852835633193988853507541 : Int) * 275018677548421316661166997504000 * 4297166836694083072830734336 := rfl
  have hBridge77 : ((q11EdgeS000G029082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G029082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS000G029082Y * q11EdgeS000G029082P07AtanValue.hi)) = N3.frac (-243029232852835633193988853507541) (275018677548421316661166997504000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (1375093387742106583305834987520000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-971619345252 : Int) * 1375093387742106583305834987520000 ≤ (-1215146164265908656852181246829551 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 568249703542565327595132025831424 rfl
  have hInt80 : (-1215146164265908656852181246829551 : Int) * 1099511627776 < ((-971619345252 : Int)+1) * 1375093387742106583305834987520000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 806843684199541255710702961688575 rfl
  have hBridge81 : (rdn ((q11EdgeS000G029082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G029082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS000G029082Y * q11EdgeS000G029082P07AtanValue.lo))) = N3.frac (-971619345252) 1099511627776 := root129_rdn_cert (-971619345252 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (275018677548421316661166997504000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-971619345250 : Int)-1) * 275018677548421316661166997504000 < (-243029232852835633193988853507541 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 219170232516073233929619252445183 rfl
  have hInt84 : (-243029232852835633193988853507541 : Int) * 1099511627776 ≤ (-971619345250 : Int) * 275018677548421316661166997504000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 55848445032348082731547745058816 rfl
  have hBridge85 : (rup ((q11EdgeS000G029082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G029082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS000G029082Y * q11EdgeS000G029082P07AtanValue.hi))) = N3.frac (-971619345250) 1099511627776 := root129_rup_cert (-971619345250 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS000G029082P07.g.lo = N3.frac (-242904836313) (274877906944) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-971619345252 : Int) * 274877906944 = (-242904836313 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS000G029082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G029082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS000G029082Y * q11EdgeS000G029082P07AtanValue.lo))) = q11EdgeS000G029082P07.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS000G029082P07.g.hi = N3.frac (-485809672625) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-971619345250 : Int) * 549755813888 = (-485809672625 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS000G029082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G029082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS000G029082Y * q11EdgeS000G029082P07AtanValue.hi))) = q11EdgeS000G029082P07.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS000G029082P07.l.lo = N3.frac (544806750715) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (544806750715 : Int) * 2199023255552 = (544806750715 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G029082P07LogValue.lo) = q11EdgeS000G029082P07.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS000G029082P07.l.hi = N3.frac (544806750717) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (544806750717 : Int) * 2199023255552 = (544806750717 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G029082P07LogValue.hi) = q11EdgeS000G029082P07.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS000G029082P07.a.lo = N3.frac (420660882187) (274877906944) := rfl
  have hInt107 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (420660882187 : Int) * 274877906944 = (420660882187 : Int) * 274877906944 := rfl
  have hBridge110 : q11EdgeS000G029082P07AtanValue.lo = q11EdgeS000G029082P07.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS000G029082P07.a.hi = N3.frac (841321764375) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (841321764375 : Int) * 549755813888 = (841321764375 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS000G029082P07AtanValue.hi = q11EdgeS000G029082P07.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS000G029082P07_exact : edge (q11EdgeS000G029082X - pinnedEdge 7) q11EdgeS000G029082Y = q11EdgeS000G029082P07 := by
  rw [q11EdgeS000G029082P07U_exact]
  exact q11EdgeS000G029082P07AtU_exact

end Li2Lean.P0.Q11Data
end
