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
def q11EdgeS000G029082P02U : Rat := ((9530335096333999170509 : Rat) / 5002560602377731205000)
def q11EdgeS000G029082P02LogArgument : Rat := ((90894427323060878310287677213628700055319081 : Rat) / 25025612580461848892700651683230752025000000)
def q11EdgeS000G029082P02AtanArgument : Rat := ((9530335096333999170509 : Rat) / 259114404550000000000)
theorem q11EdgeS000G029082P02U_exact : q11EdgeS000G029082X - pinnedEdge 2 = q11EdgeS000G029082P02U := by
  have hBridge1 : q11EdgeS000G029082X = N3.frac (12031615397522864773009) (5002560602377731205000) := rfl
  have hBridge2 : pinnedEdge 2 = N3.frac (16) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5002560602377731205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5002560602377731205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12031615397522864773009 : Int) * 32 - (16 : Int) * 5002560602377731205000) * (5002560602377731205000 : Int) = (9530335096333999170509 : Int) * 5002560602377731205000 * 32 := rfl
  have hBridge7 : (q11EdgeS000G029082X - pinnedEdge 2) = N3.frac (9530335096333999170509) (5002560602377731205000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS000G029082P02U = N3.frac (9530335096333999170509) (5002560602377731205000) := rfl
  have hInt9 : (5002560602377731205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5002560602377731205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (9530335096333999170509 : Int) * 5002560602377731205000 = (9530335096333999170509 : Int) * 5002560602377731205000 := rfl
  have hBridge12 : (q11EdgeS000G029082X - pinnedEdge 2) = q11EdgeS000G029082P02U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS000G029082P02LogArgument_exact : q11EdgeS000G029082P02U ^ 2 + q11EdgeS000G029082Y ^ 2 = q11EdgeS000G029082P02LogArgument := by
  have hBridge1 : q11EdgeS000G029082P02U = N3.frac (9530335096333999170509) (5002560602377731205000) := rfl
  have hInt2 : (5002560602377731205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5002560602377731205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (25025612580461848892700651683230752025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (9530335096333999170509 : Int) * (9530335096333999170509 : Int) * (25025612580461848892700651683230752025000000 : Int) = (90827287048415577249585177213628700055319081 : Int) * 5002560602377731205000 * 5002560602377731205000 := rfl
  have hBridge6 : (q11EdgeS000G029082P02U * q11EdgeS000G029082P02U) = N3.frac (90827287048415577249585177213628700055319081) (25025612580461848892700651683230752025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G029082P02U ^ 2) = (q11EdgeS000G029082P02U * q11EdgeS000G029082P02U) := pow_two q11EdgeS000G029082P02U
  have hBridge8 : (q11EdgeS000G029082P02U ^ 2) = N3.frac (90827287048415577249585177213628700055319081) (25025612580461848892700651683230752025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G029082Y = N3.frac (51822880910000000) (1000512120475546241) := rfl
  have hInt10 : (1000512120475546241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1000512120475546241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1001024503218473955708026067329230081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (51822880910000000 : Int) * (51822880910000000 : Int) * (1001024503218473955708026067329230081 : Int) = (2685610985812042428100000000000000 : Int) * 1000512120475546241 * 1000512120475546241 := rfl
  have hBridge14 : (q11EdgeS000G029082Y * q11EdgeS000G029082Y) = N3.frac (2685610985812042428100000000000000) (1001024503218473955708026067329230081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS000G029082Y ^ 2) = (q11EdgeS000G029082Y * q11EdgeS000G029082Y) := pow_two q11EdgeS000G029082Y
  have hBridge16 : (q11EdgeS000G029082Y ^ 2) = N3.frac (2685610985812042428100000000000000) (1001024503218473955708026067329230081) := hBridge15.trans hBridge14
  have hInt17 : (25025612580461848892700651683230752025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1001024503218473955708026067329230081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (25025612580461848892700651683230752025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((90827287048415577249585177213628700055319081 : Int) * 1001024503218473955708026067329230081 + (2685610985812042428100000000000000 : Int) * 25025612580461848892700651683230752025000000) * (25025612580461848892700651683230752025000000 : Int) = (90894427323060878310287677213628700055319081 : Int) * 25025612580461848892700651683230752025000000 * 1001024503218473955708026067329230081 := rfl
  have hBridge21 : ((q11EdgeS000G029082P02U ^ 2) + (q11EdgeS000G029082Y ^ 2)) = N3.frac (90894427323060878310287677213628700055319081) (25025612580461848892700651683230752025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS000G029082P02LogArgument = N3.frac (90894427323060878310287677213628700055319081) (25025612580461848892700651683230752025000000) := rfl
  have hInt23 : (25025612580461848892700651683230752025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (25025612580461848892700651683230752025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (90894427323060878310287677213628700055319081 : Int) * 25025612580461848892700651683230752025000000 = (90894427323060878310287677213628700055319081 : Int) * 25025612580461848892700651683230752025000000 := rfl
  have hBridge26 : ((q11EdgeS000G029082P02U ^ 2) + (q11EdgeS000G029082Y ^ 2)) = q11EdgeS000G029082P02LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS000G029082P02AtanArgument_exact : q11EdgeS000G029082P02U / q11EdgeS000G029082Y = q11EdgeS000G029082P02AtanArgument := by
  have hBridge1 : q11EdgeS000G029082P02U = N3.frac (9530335096333999170509) (5002560602377731205000) := rfl
  have hBridge2 : q11EdgeS000G029082Y = N3.frac (51822880910000000) (1000512120475546241) := rfl
  have hInt3 : (5002560602377731205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1000512120475546241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (259114404550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (51822880910000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (9530335096333999170509 : Int) * 1000512120475546241 * (259114404550000000000 : Int) = (9530335096333999170509 : Int) * 5002560602377731205000 * (51822880910000000 : Int) := rfl
  have hBridge8 : (q11EdgeS000G029082P02U / q11EdgeS000G029082Y) = N3.frac (9530335096333999170509) (259114404550000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS000G029082P02AtanArgument = N3.frac (9530335096333999170509) (259114404550000000000) := rfl
  have hInt10 : (259114404550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (259114404550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (9530335096333999170509 : Int) * 259114404550000000000 = (9530335096333999170509 : Int) * 259114404550000000000 := rfl
  have hBridge13 : (q11EdgeS000G029082P02U / q11EdgeS000G029082Y) = q11EdgeS000G029082P02AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS000G029082P02LogK : Int := 2
def q11EdgeS000G029082P02LogDown : Rat := ((998371962129 : Rat) / 1099511627776)
def q11EdgeS000G029082P02LogUp : Rat := ((499185981065 : Rat) / 549755813888)
def q11EdgeS000G029082P02LogY : Rat := ((-101139665647 : Rat) / 2097883589905)
theorem q11EdgeS000G029082P02LogK_exact : logRed q11EdgeS000G029082P02LogArgument = q11EdgeS000G029082P02LogK := by
  have hBridge1 : q11EdgeS000G029082P02LogArgument = N3.frac (90894427323060878310287677213628700055319081) (25025612580461848892700651683230752025000000) := rfl
  have hInt2 : (25025612580461848892700651683230752025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-4121817907219215132472078396218784083424679 : Int) * 90894427323060878310287677213628700055319081 + (14970673624953625297448061898745343648934583 : Int) * 25025612580461848892700651683230752025000000 = 1 := rfl
  have hBridge4 : q11EdgeS000G029082P02LogArgument.num = (90894427323060878310287677213628700055319081 : Int) ∧ q11EdgeS000G029082P02LogArgument.den = (25025612580461848892700651683230752025000000 : Nat) := N3.canonical hInt2 (-4121817907219215132472078396218784083424679) (14970673624953625297448061898745343648934583) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 146 ≤ 90894427323060878310287677213628700055319081 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (90894427323060878310287677213628700055319081 : Nat) < 2 ^ (146 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 90894427323060878310287677213628700055319081 = 146 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 25025612580461848892700651683230752025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (25025612580461848892700651683230752025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 25025612580461848892700651683230752025000000 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt12 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt13 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge14 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := hBridge14
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge11
  have hInt17 : (25025612580461848892700651683230752025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (100102450321847395570802606732923008100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (90894427323060878310287677213628700055319081 : Int) * 1 * (100102450321847395570802606732923008100000000 : Int) = (90894427323060878310287677213628700055319081 : Int) * 25025612580461848892700651683230752025000000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS000G029082P02LogArgument / pow2z (2 : Int)) = N3.frac (90894427323060878310287677213628700055319081) (100102450321847395570802606732923008100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (100102450321847395570802606732923008100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 100102450321847395570802606732923008099999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (90894427323060878310287677213628700055319081 : Int) * 3 ≤ (4 : Int) * 100102450321847395570802606732923008100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 127726519318206947352347395290805932234042757 rfl
  have hBridge42 : (q11EdgeS000G029082P02LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (100102450321847395570802606732923008100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 100102450321847395570802606732923008099999999 rfl
  have hInt45 : (2 : Int) * 100102450321847395570802606732923008100000000 ≤ (90894427323060878310287677213628700055319081 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 72478381325487843789257818175040083965957243 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS000G029082P02LogArgument / pow2z (2 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (146 : Int) - 144 = 2 := rfl
  have he : (Nat.log2 q11EdgeS000G029082P02LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS000G029082P02LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 90894427323060878310287677213628700055319081 : Int) - (Nat.log2 25025612580461848892700651683230752025000000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS000G029082P02LogArgument (2) he hBridge42 hBridge46
theorem q11EdgeS000G029082P02LogDown_exact : rdn (q11EdgeS000G029082P02LogArgument / pow2z q11EdgeS000G029082P02LogK) = q11EdgeS000G029082P02LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G029082P02LogK = pow2z (2 : Int) := by simp only [q11EdgeS000G029082P02LogK]
  have hBridge8 : pow2z q11EdgeS000G029082P02LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G029082P02LogArgument = N3.frac (90894427323060878310287677213628700055319081) (25025612580461848892700651683230752025000000) := rfl
  have hInt10 : (25025612580461848892700651683230752025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (100102450321847395570802606732923008100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (90894427323060878310287677213628700055319081 : Int) * 1 * (100102450321847395570802606732923008100000000 : Int) = (90894427323060878310287677213628700055319081 : Int) * 25025612580461848892700651683230752025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS000G029082P02LogArgument / pow2z q11EdgeS000G029082P02LogK) = N3.frac (90894427323060878310287677213628700055319081) (100102450321847395570802606732923008100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (100102450321847395570802606732923008100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (998371962129 : Int) * 100102450321847395570802606732923008100000000 ≤ (90894427323060878310287677213628700055319081 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2464661558033952694666229208783752482393856 rfl
  have hInt18 : (90894427323060878310287677213628700055319081 : Int) * 1099511627776 < ((998371962129 : Int)+1) * 100102450321847395570802606732923008100000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 97637788763813442876136377524139255617606143 rfl
  have hBridge19 : (rdn (q11EdgeS000G029082P02LogArgument / pow2z q11EdgeS000G029082P02LogK)) = N3.frac (998371962129) 1099511627776 := root129_rdn_cert (998371962129 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G029082P02LogDown = N3.frac (998371962129) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (998371962129 : Int) * 1099511627776 = (998371962129 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS000G029082P02LogArgument / pow2z q11EdgeS000G029082P02LogK)) = q11EdgeS000G029082P02LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G029082P02LogUp_exact : rup (q11EdgeS000G029082P02LogArgument / pow2z q11EdgeS000G029082P02LogK) = q11EdgeS000G029082P02LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G029082P02LogK = pow2z (2 : Int) := by simp only [q11EdgeS000G029082P02LogK]
  have hBridge8 : pow2z q11EdgeS000G029082P02LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G029082P02LogArgument = N3.frac (90894427323060878310287677213628700055319081) (25025612580461848892700651683230752025000000) := rfl
  have hInt10 : (25025612580461848892700651683230752025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (100102450321847395570802606732923008100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (90894427323060878310287677213628700055319081 : Int) * 1 * (100102450321847395570802606732923008100000000 : Int) = (90894427323060878310287677213628700055319081 : Int) * 25025612580461848892700651683230752025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS000G029082P02LogArgument / pow2z q11EdgeS000G029082P02LogK) = N3.frac (90894427323060878310287677213628700055319081) (100102450321847395570802606732923008100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (100102450321847395570802606732923008100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((998371962130 : Int)-1) * 100102450321847395570802606732923008100000000 < (90894427323060878310287677213628700055319081 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2464661558033952694666229208783752482393855 rfl
  have hInt18 : (90894427323060878310287677213628700055319081 : Int) * 1099511627776 ≤ (998371962130 : Int) * 100102450321847395570802606732923008100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 97637788763813442876136377524139255617606144 rfl
  have hBridge19 : (rup (q11EdgeS000G029082P02LogArgument / pow2z q11EdgeS000G029082P02LogK)) = N3.frac (998371962130) 1099511627776 := root129_rup_cert (998371962130 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G029082P02LogUp = N3.frac (499185981065) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (998371962130 : Int) * 549755813888 = (499185981065 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS000G029082P02LogArgument / pow2z q11EdgeS000G029082P02LogK)) = q11EdgeS000G029082P02LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G029082P02LogY_exact : logCoordinate q11EdgeS000G029082P02LogDown = q11EdgeS000G029082P02LogY := by
  have hBridge1 : q11EdgeS000G029082P02LogDown = N3.frac (998371962129) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((998371962129 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-101139665647 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS000G029082P02LogDown - (1 : Rat)) = N3.frac (-101139665647) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((998371962129 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2097883589905 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS000G029082P02LogDown + (1 : Rat)) = N3.frac (2097883589905) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2097883589905 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2097883589905 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-101139665647 : Int) * 1099511627776 * (2097883589905 : Int) = (-101139665647 : Int) * 1099511627776 * (2097883589905 : Int) := rfl
  have hBridge19 : ((q11EdgeS000G029082P02LogDown - (1 : Rat)) / (q11EdgeS000G029082P02LogDown + (1 : Rat))) = N3.frac (-101139665647) (2097883589905) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS000G029082P02LogDown = ((q11EdgeS000G029082P02LogDown - (1 : Rat)) / (q11EdgeS000G029082P02LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS000G029082P02LogDown = N3.frac (-101139665647) (2097883589905) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS000G029082P02LogY = N3.frac (-101139665647) (2097883589905) := rfl
  have hInt23 : (2097883589905 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2097883589905 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-101139665647 : Int) * 2097883589905 = (-101139665647 : Int) * 2097883589905 := rfl
  have hBridge26 : logCoordinate q11EdgeS000G029082P02LogDown = q11EdgeS000G029082P02LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS000G029082P02LogH0 : Rat := ((1145206752013629555419707820376896513592834296424447229571624623204971951974033340285385162700646948928276976199564961606262012 : Rat) / 1144318957780912878351371070456254320011966697615405338124298264337894635950932917378323968967682541940915687762257774345703125)
def q11EdgeS000G029082P02LogH1 : Rat := ((86789920842984000467464578974707194678664100253231374566239273584150359319318270136928144792282294343 : Rat) / 260006569474134528754268710492957385146681891952547702051179718186869839410849264804026281132583203125)
def q11EdgeS000G029082P02LogH2 : Rat := ((11835136009640909782618412348036947783989037664838593239090244702402735094752 : Rat) / 59077423921041993361556282352075460528038274753517222110858962679497492703125)
def q11EdgeS000G029082P02LogH3 : Rat := ((1921085130882530482839652213926822314781345700438703 : Rat) / 13423283973960143722975469394953039074418321280283125)
def q11EdgeS000G029082P02LogH4 : Rat := ((48504334212424274964356756 : Rat) / 435710440122476331572993475)
def q11EdgeS000G029082P02LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G029082P02LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G029082P02LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G029082P02LogP1 : Rat := ((10229231967186951928609 : Rat) / 4401115556792690217909025)
def q11EdgeS000G029082P02LogP2 : Rat := ((104637186638519438377873920311416624632674881 : Rat) / 19369818144242631634885237222154457538843176450625)
def q11EdgeS000G029082P02LogP3 : Rat := ((1070358054519250436452125625878232591663060441299104512201419570529 : Rat) / 85248807966871563292289007723052612594571825041150392656362139508654390625)
def q11EdgeS000G029082P02LogP4 : Rat := ((10948940827624350884029336554745289157356522341593616408888904835615367461520993048364161 : Rat) / 375189854941031066023475772717110223876885846973373307433159766503419681689537178649388573062890625)
def q11EdgeS000G029082P02LogP5 : Rat := ((111999255520773372334487792273143175956934206871304293024908251582262326443682343590161027005267248911506182049 : Rat) / 1651253907331764615225643680312055295832563777222807125720488115927697887375083574860496347716713624734366071807009775390625)
def q11EdgeS000G029082P02LogP6 : Rat := ((1145666364874234689668716713912837108476207889103273218296240731767663983946086971989962278477771613019227835319222097088086805339841 : Rat) / 7267359259772544520625880318482871819087610897962595160523370880349004796813531032353593137237651356252396756629170563858038943462382852090087890625)
theorem q11EdgeS000G029082P02LogH6_exact : hsum (q11EdgeS000G029082P02LogY ^ 2) 6 0 = q11EdgeS000G029082P02LogH6 := by
  have hBridge1 : q11EdgeS000G029082P02LogY = N3.frac (-101139665647) (2097883589905) := rfl
  have hInt2 : (2097883589905 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2097883589905 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4401115556792690217909025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-101139665647 : Int) * (-101139665647 : Int) * (4401115556792690217909025 : Int) = (10229231967186951928609 : Int) * 2097883589905 * 2097883589905 := rfl
  have hBridge6 : (q11EdgeS000G029082P02LogY * q11EdgeS000G029082P02LogY) = N3.frac (10229231967186951928609) (4401115556792690217909025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G029082P02LogY ^ 2) = (q11EdgeS000G029082P02LogY * q11EdgeS000G029082P02LogY) := pow_two q11EdgeS000G029082P02LogY
  have hBridge8 : (q11EdgeS000G029082P02LogY ^ 2) = N3.frac (10229231967186951928609) (4401115556792690217909025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G029082P02LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS000G029082P02LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS000G029082P02LogH5_exact : hsum (q11EdgeS000G029082P02LogY ^ 2) 5 1 = q11EdgeS000G029082P02LogH5 := by
  have hBridge1 : q11EdgeS000G029082P02LogY = N3.frac (-101139665647) (2097883589905) := rfl
  have hInt2 : (2097883589905 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2097883589905 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4401115556792690217909025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-101139665647 : Int) * (-101139665647 : Int) * (4401115556792690217909025 : Int) = (10229231967186951928609 : Int) * 2097883589905 * 2097883589905 := rfl
  have hBridge6 : (q11EdgeS000G029082P02LogY * q11EdgeS000G029082P02LogY) = N3.frac (10229231967186951928609) (4401115556792690217909025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G029082P02LogY ^ 2) = (q11EdgeS000G029082P02LogY * q11EdgeS000G029082P02LogY) := pow_two q11EdgeS000G029082P02LogY
  have hBridge8 : (q11EdgeS000G029082P02LogY ^ 2) = N3.frac (10229231967186951928609) (4401115556792690217909025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G029082P02LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G029082P02LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (4401115556792690217909025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (10229231967186951928609 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 4401115556792690217909025 * 1 := rfl
  have hBridge23 : ((q11EdgeS000G029082P02LogY ^ 2) * q11EdgeS000G029082P02LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G029082P02LogY ^ 2) * q11EdgeS000G029082P02LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G029082P02LogY ^ 2) * q11EdgeS000G029082P02LogH6)) = q11EdgeS000G029082P02LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G029082P02LogY ^ 2) 5 0 q11EdgeS000G029082P02LogH6 q11EdgeS000G029082P02LogH5 q11EdgeS000G029082P02LogH6_exact hBridge32
theorem q11EdgeS000G029082P02LogH4_exact : hsum (q11EdgeS000G029082P02LogY ^ 2) 4 2 = q11EdgeS000G029082P02LogH4 := by
  have hBridge1 : q11EdgeS000G029082P02LogY = N3.frac (-101139665647) (2097883589905) := rfl
  have hInt2 : (2097883589905 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2097883589905 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4401115556792690217909025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-101139665647 : Int) * (-101139665647 : Int) * (4401115556792690217909025 : Int) = (10229231967186951928609 : Int) * 2097883589905 * 2097883589905 := rfl
  have hBridge6 : (q11EdgeS000G029082P02LogY * q11EdgeS000G029082P02LogY) = N3.frac (10229231967186951928609) (4401115556792690217909025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G029082P02LogY ^ 2) = (q11EdgeS000G029082P02LogY * q11EdgeS000G029082P02LogY) := pow_two q11EdgeS000G029082P02LogY
  have hBridge8 : (q11EdgeS000G029082P02LogY ^ 2) = N3.frac (10229231967186951928609) (4401115556792690217909025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G029082P02LogH4 = N3.frac (48504334212424274964356756) (435710440122476331572993475) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G029082P02LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (4401115556792690217909025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (48412271124719592396999275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (10229231967186951928609 : Int) * (1 : Int) * (48412271124719592396999275 : Int) = (10229231967186951928609 : Int) * 4401115556792690217909025 * 11 := rfl
  have hBridge23 : ((q11EdgeS000G029082P02LogY ^ 2) * q11EdgeS000G029082P02LogH5) = N3.frac (10229231967186951928609) (48412271124719592396999275) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (48412271124719592396999275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (435710440122476331572993475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 48412271124719592396999275 + (10229231967186951928609 : Int) * 9) * (435710440122476331572993475 : Int) = (48504334212424274964356756 : Int) * 9 * 48412271124719592396999275 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G029082P02LogY ^ 2) * q11EdgeS000G029082P02LogH5)) = N3.frac (48504334212424274964356756) (435710440122476331572993475) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (435710440122476331572993475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (435710440122476331572993475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (48504334212424274964356756 : Int) * 435710440122476331572993475 = (48504334212424274964356756 : Int) * 435710440122476331572993475 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G029082P02LogY ^ 2) * q11EdgeS000G029082P02LogH5)) = q11EdgeS000G029082P02LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G029082P02LogY ^ 2) 4 1 q11EdgeS000G029082P02LogH5 q11EdgeS000G029082P02LogH4 q11EdgeS000G029082P02LogH5_exact hBridge32
theorem q11EdgeS000G029082P02LogH3_exact : hsum (q11EdgeS000G029082P02LogY ^ 2) 3 3 = q11EdgeS000G029082P02LogH3 := by
  have hBridge1 : q11EdgeS000G029082P02LogY = N3.frac (-101139665647) (2097883589905) := rfl
  have hInt2 : (2097883589905 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2097883589905 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4401115556792690217909025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-101139665647 : Int) * (-101139665647 : Int) * (4401115556792690217909025 : Int) = (10229231967186951928609 : Int) * 2097883589905 * 2097883589905 := rfl
  have hBridge6 : (q11EdgeS000G029082P02LogY * q11EdgeS000G029082P02LogY) = N3.frac (10229231967186951928609) (4401115556792690217909025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G029082P02LogY ^ 2) = (q11EdgeS000G029082P02LogY * q11EdgeS000G029082P02LogY) := pow_two q11EdgeS000G029082P02LogY
  have hBridge8 : (q11EdgeS000G029082P02LogY ^ 2) = N3.frac (10229231967186951928609) (4401115556792690217909025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G029082P02LogH3 = N3.frac (1921085130882530482839652213926822314781345700438703) (13423283973960143722975469394953039074418321280283125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G029082P02LogH4 = N3.frac (48504334212424274964356756) (435710440122476331572993475) := rfl
  have hInt19 : (4401115556792690217909025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (435710440122476331572993475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1917611996280020531853638484993291296345474468611875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (10229231967186951928609 : Int) * (48504334212424274964356756 : Int) * (1917611996280020531853638484993291296345474468611875 : Int) = (496162086072850140859104133361574062267318832404 : Int) * 4401115556792690217909025 * 435710440122476331572993475 := rfl
  have hBridge23 : ((q11EdgeS000G029082P02LogY ^ 2) * q11EdgeS000G029082P02LogH4) = N3.frac (496162086072850140859104133361574062267318832404) (1917611996280020531853638484993291296345474468611875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1917611996280020531853638484993291296345474468611875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (13423283973960143722975469394953039074418321280283125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1917611996280020531853638484993291296345474468611875 + (496162086072850140859104133361574062267318832404 : Int) * 7) * (13423283973960143722975469394953039074418321280283125 : Int) = (1921085130882530482839652213926822314781345700438703 : Int) * 7 * 1917611996280020531853638484993291296345474468611875 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G029082P02LogY ^ 2) * q11EdgeS000G029082P02LogH4)) = N3.frac (1921085130882530482839652213926822314781345700438703) (13423283973960143722975469394953039074418321280283125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (13423283973960143722975469394953039074418321280283125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (13423283973960143722975469394953039074418321280283125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1921085130882530482839652213926822314781345700438703 : Int) * 13423283973960143722975469394953039074418321280283125 = (1921085130882530482839652213926822314781345700438703 : Int) * 13423283973960143722975469394953039074418321280283125 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G029082P02LogY ^ 2) * q11EdgeS000G029082P02LogH4)) = q11EdgeS000G029082P02LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G029082P02LogY ^ 2) 3 2 q11EdgeS000G029082P02LogH4 q11EdgeS000G029082P02LogH3 q11EdgeS000G029082P02LogH4_exact hBridge32
theorem q11EdgeS000G029082P02LogH2_exact : hsum (q11EdgeS000G029082P02LogY ^ 2) 2 4 = q11EdgeS000G029082P02LogH2 := by
  have hBridge1 : q11EdgeS000G029082P02LogY = N3.frac (-101139665647) (2097883589905) := rfl
  have hInt2 : (2097883589905 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2097883589905 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4401115556792690217909025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-101139665647 : Int) * (-101139665647 : Int) * (4401115556792690217909025 : Int) = (10229231967186951928609 : Int) * 2097883589905 * 2097883589905 := rfl
  have hBridge6 : (q11EdgeS000G029082P02LogY * q11EdgeS000G029082P02LogY) = N3.frac (10229231967186951928609) (4401115556792690217909025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G029082P02LogY ^ 2) = (q11EdgeS000G029082P02LogY * q11EdgeS000G029082P02LogY) := pow_two q11EdgeS000G029082P02LogY
  have hBridge8 : (q11EdgeS000G029082P02LogY ^ 2) = N3.frac (10229231967186951928609) (4401115556792690217909025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G029082P02LogH2 = N3.frac (11835136009640909782618412348036947783989037664838593239090244702402735094752) (59077423921041993361556282352075460528038274753517222110858962679497492703125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G029082P02LogH3 = N3.frac (1921085130882530482839652213926822314781345700438703) (13423283973960143722975469394953039074418321280283125) := rfl
  have hInt19 : (4401115556792690217909025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (13423283973960143722975469394953039074418321280283125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (59077423921041993361556282352075460528038274753517222110858962679497492703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (10229231967186951928609 : Int) * (1921085130882530482839652213926822314781345700438703 : Int) * (59077423921041993361556282352075460528038274753517222110858962679497492703125 : Int) = (19651225432511110307155877621855678381382714135148816918452166503236554127 : Int) * 4401115556792690217909025 * 13423283973960143722975469394953039074418321280283125 := rfl
  have hBridge23 : ((q11EdgeS000G029082P02LogY ^ 2) * q11EdgeS000G029082P02LogH3) = N3.frac (19651225432511110307155877621855678381382714135148816918452166503236554127) (59077423921041993361556282352075460528038274753517222110858962679497492703125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (59077423921041993361556282352075460528038274753517222110858962679497492703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (59077423921041993361556282352075460528038274753517222110858962679497492703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 59077423921041993361556282352075460528038274753517222110858962679497492703125 + (19651225432511110307155877621855678381382714135148816918452166503236554127 : Int) * 5) * (59077423921041993361556282352075460528038274753517222110858962679497492703125 : Int) = (11835136009640909782618412348036947783989037664838593239090244702402735094752 : Int) * 5 * 59077423921041993361556282352075460528038274753517222110858962679497492703125 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G029082P02LogY ^ 2) * q11EdgeS000G029082P02LogH3)) = N3.frac (11835136009640909782618412348036947783989037664838593239090244702402735094752) (59077423921041993361556282352075460528038274753517222110858962679497492703125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (59077423921041993361556282352075460528038274753517222110858962679497492703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (59077423921041993361556282352075460528038274753517222110858962679497492703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11835136009640909782618412348036947783989037664838593239090244702402735094752 : Int) * 59077423921041993361556282352075460528038274753517222110858962679497492703125 = (11835136009640909782618412348036947783989037664838593239090244702402735094752 : Int) * 59077423921041993361556282352075460528038274753517222110858962679497492703125 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G029082P02LogY ^ 2) * q11EdgeS000G029082P02LogH3)) = q11EdgeS000G029082P02LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G029082P02LogY ^ 2) 2 3 q11EdgeS000G029082P02LogH3 q11EdgeS000G029082P02LogH2 q11EdgeS000G029082P02LogH3_exact hBridge32
theorem q11EdgeS000G029082P02LogH1_exact : hsum (q11EdgeS000G029082P02LogY ^ 2) 1 5 = q11EdgeS000G029082P02LogH1 := by
  have hBridge1 : q11EdgeS000G029082P02LogY = N3.frac (-101139665647) (2097883589905) := rfl
  have hInt2 : (2097883589905 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2097883589905 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4401115556792690217909025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-101139665647 : Int) * (-101139665647 : Int) * (4401115556792690217909025 : Int) = (10229231967186951928609 : Int) * 2097883589905 * 2097883589905 := rfl
  have hBridge6 : (q11EdgeS000G029082P02LogY * q11EdgeS000G029082P02LogY) = N3.frac (10229231967186951928609) (4401115556792690217909025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G029082P02LogY ^ 2) = (q11EdgeS000G029082P02LogY * q11EdgeS000G029082P02LogY) := pow_two q11EdgeS000G029082P02LogY
  have hBridge8 : (q11EdgeS000G029082P02LogY ^ 2) = N3.frac (10229231967186951928609) (4401115556792690217909025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G029082P02LogH1 = N3.frac (86789920842984000467464578974707194678664100253231374566239273584150359319318270136928144792282294343) (260006569474134528754268710492957385146681891952547702051179718186869839410849264804026281132583203125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G029082P02LogH2 = N3.frac (11835136009640909782618412348036947783989037664838593239090244702402735094752) (59077423921041993361556282352075460528038274753517222110858962679497492703125) := rfl
  have hInt19 : (4401115556792690217909025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (59077423921041993361556282352075460528038274753517222110858962679497492703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (260006569474134528754268710492957385146681891952547702051179718186869839410849264804026281132583203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (10229231967186951928609 : Int) * (11835136009640909782618412348036947783989037664838593239090244702402735094752 : Int) * (260006569474134528754268710492957385146681891952547702051179718186869839410849264804026281132583203125 : Int) = (121064351605824216041675477054732963103469602382140549179367521860412849035181868919384414754559968 : Int) * 4401115556792690217909025 * 59077423921041993361556282352075460528038274753517222110858962679497492703125 := rfl
  have hBridge23 : ((q11EdgeS000G029082P02LogY ^ 2) * q11EdgeS000G029082P02LogH2) = N3.frac (121064351605824216041675477054732963103469602382140549179367521860412849035181868919384414754559968) (260006569474134528754268710492957385146681891952547702051179718186869839410849264804026281132583203125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (260006569474134528754268710492957385146681891952547702051179718186869839410849264804026281132583203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (260006569474134528754268710492957385146681891952547702051179718186869839410849264804026281132583203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 260006569474134528754268710492957385146681891952547702051179718186869839410849264804026281132583203125 + (121064351605824216041675477054732963103469602382140549179367521860412849035181868919384414754559968 : Int) * 3) * (260006569474134528754268710492957385146681891952547702051179718186869839410849264804026281132583203125 : Int) = (86789920842984000467464578974707194678664100253231374566239273584150359319318270136928144792282294343 : Int) * 3 * 260006569474134528754268710492957385146681891952547702051179718186869839410849264804026281132583203125 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G029082P02LogY ^ 2) * q11EdgeS000G029082P02LogH2)) = N3.frac (86789920842984000467464578974707194678664100253231374566239273584150359319318270136928144792282294343) (260006569474134528754268710492957385146681891952547702051179718186869839410849264804026281132583203125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (260006569474134528754268710492957385146681891952547702051179718186869839410849264804026281132583203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (260006569474134528754268710492957385146681891952547702051179718186869839410849264804026281132583203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (86789920842984000467464578974707194678664100253231374566239273584150359319318270136928144792282294343 : Int) * 260006569474134528754268710492957385146681891952547702051179718186869839410849264804026281132583203125 = (86789920842984000467464578974707194678664100253231374566239273584150359319318270136928144792282294343 : Int) * 260006569474134528754268710492957385146681891952547702051179718186869839410849264804026281132583203125 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G029082P02LogY ^ 2) * q11EdgeS000G029082P02LogH2)) = q11EdgeS000G029082P02LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G029082P02LogY ^ 2) 1 4 q11EdgeS000G029082P02LogH2 q11EdgeS000G029082P02LogH1 q11EdgeS000G029082P02LogH2_exact hBridge32
theorem q11EdgeS000G029082P02LogH0_exact : hsum (q11EdgeS000G029082P02LogY ^ 2) 0 6 = q11EdgeS000G029082P02LogH0 := by
  have hBridge1 : q11EdgeS000G029082P02LogY = N3.frac (-101139665647) (2097883589905) := rfl
  have hInt2 : (2097883589905 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2097883589905 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4401115556792690217909025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-101139665647 : Int) * (-101139665647 : Int) * (4401115556792690217909025 : Int) = (10229231967186951928609 : Int) * 2097883589905 * 2097883589905 := rfl
  have hBridge6 : (q11EdgeS000G029082P02LogY * q11EdgeS000G029082P02LogY) = N3.frac (10229231967186951928609) (4401115556792690217909025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G029082P02LogY ^ 2) = (q11EdgeS000G029082P02LogY * q11EdgeS000G029082P02LogY) := pow_two q11EdgeS000G029082P02LogY
  have hBridge8 : (q11EdgeS000G029082P02LogY ^ 2) = N3.frac (10229231967186951928609) (4401115556792690217909025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G029082P02LogH0 = N3.frac (1145206752013629555419707820376896513592834296424447229571624623204971951974033340285385162700646948928276976199564961606262012) (1144318957780912878351371070456254320011966697615405338124298264337894635950932917378323968967682541940915687762257774345703125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G029082P02LogH1 = N3.frac (86789920842984000467464578974707194678664100253231374566239273584150359319318270136928144792282294343) (260006569474134528754268710492957385146681891952547702051179718186869839410849264804026281132583203125) := rfl
  have hInt19 : (4401115556792690217909025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (260006569474134528754268710492957385146681891952547702051179718186869839410849264804026281132583203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1144318957780912878351371070456254320011966697615405338124298264337894635950932917378323968967682541940915687762257774345703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (10229231967186951928609 : Int) * (86789920842984000467464578974707194678664100253231374566239273584150359319318270136928144792282294343 : Int) * (1144318957780912878351371070456254320011966697615405338124298264337894635950932917378323968967682541940915687762257774345703125 : Int) = (887794232716677068336749920642193580867598809041891447326358867077316023100422907061193732964406987361288437307187260558887 : Int) * 4401115556792690217909025 * 260006569474134528754268710492957385146681891952547702051179718186869839410849264804026281132583203125 := rfl
  have hBridge23 : ((q11EdgeS000G029082P02LogY ^ 2) * q11EdgeS000G029082P02LogH1) = N3.frac (887794232716677068336749920642193580867598809041891447326358867077316023100422907061193732964406987361288437307187260558887) (1144318957780912878351371070456254320011966697615405338124298264337894635950932917378323968967682541940915687762257774345703125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1144318957780912878351371070456254320011966697615405338124298264337894635950932917378323968967682541940915687762257774345703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1144318957780912878351371070456254320011966697615405338124298264337894635950932917378323968967682541940915687762257774345703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1144318957780912878351371070456254320011966697615405338124298264337894635950932917378323968967682541940915687762257774345703125 + (887794232716677068336749920642193580867598809041891447326358867077316023100422907061193732964406987361288437307187260558887 : Int) * 1) * (1144318957780912878351371070456254320011966697615405338124298264337894635950932917378323968967682541940915687762257774345703125 : Int) = (1145206752013629555419707820376896513592834296424447229571624623204971951974033340285385162700646948928276976199564961606262012 : Int) * 1 * 1144318957780912878351371070456254320011966697615405338124298264337894635950932917378323968967682541940915687762257774345703125 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G029082P02LogY ^ 2) * q11EdgeS000G029082P02LogH1)) = N3.frac (1145206752013629555419707820376896513592834296424447229571624623204971951974033340285385162700646948928276976199564961606262012) (1144318957780912878351371070456254320011966697615405338124298264337894635950932917378323968967682541940915687762257774345703125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1144318957780912878351371070456254320011966697615405338124298264337894635950932917378323968967682541940915687762257774345703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1144318957780912878351371070456254320011966697615405338124298264337894635950932917378323968967682541940915687762257774345703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1145206752013629555419707820376896513592834296424447229571624623204971951974033340285385162700646948928276976199564961606262012 : Int) * 1144318957780912878351371070456254320011966697615405338124298264337894635950932917378323968967682541940915687762257774345703125 = (1145206752013629555419707820376896513592834296424447229571624623204971951974033340285385162700646948928276976199564961606262012 : Int) * 1144318957780912878351371070456254320011966697615405338124298264337894635950932917378323968967682541940915687762257774345703125 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G029082P02LogY ^ 2) * q11EdgeS000G029082P02LogH1)) = q11EdgeS000G029082P02LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G029082P02LogY ^ 2) 0 5 q11EdgeS000G029082P02LogH1 q11EdgeS000G029082P02LogH0 q11EdgeS000G029082P02LogH1_exact hBridge32
theorem q11EdgeS000G029082P02LogP0_exact : (q11EdgeS000G029082P02LogY ^ 2) ^ (0 : Nat) = q11EdgeS000G029082P02LogP0 := by
  have hBridge1 : q11EdgeS000G029082P02LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G029082P02LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS000G029082P02LogP1_exact : (q11EdgeS000G029082P02LogY ^ 2) ^ (1 : Nat) = q11EdgeS000G029082P02LogP1 := by
  have hBridge1 : q11EdgeS000G029082P02LogP1 = N3.frac (10229231967186951928609) (4401115556792690217909025) := rfl
  have hBridge2 : q11EdgeS000G029082P02LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G029082P02LogY = N3.frac (-101139665647) (2097883589905) := rfl
  have hInt4 : (2097883589905 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2097883589905 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4401115556792690217909025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-101139665647 : Int) * (-101139665647 : Int) * (4401115556792690217909025 : Int) = (10229231967186951928609 : Int) * 2097883589905 * 2097883589905 := rfl
  have hBridge8 : (q11EdgeS000G029082P02LogY * q11EdgeS000G029082P02LogY) = N3.frac (10229231967186951928609) (4401115556792690217909025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G029082P02LogY ^ 2) = (q11EdgeS000G029082P02LogY * q11EdgeS000G029082P02LogY) := pow_two q11EdgeS000G029082P02LogY
  have hBridge10 : (q11EdgeS000G029082P02LogY ^ 2) = N3.frac (10229231967186951928609) (4401115556792690217909025) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4401115556792690217909025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4401115556792690217909025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (10229231967186951928609 : Int) * (4401115556792690217909025 : Int) = (10229231967186951928609 : Int) * 1 * 4401115556792690217909025 := rfl
  have hBridge15 : (q11EdgeS000G029082P02LogP0 * (q11EdgeS000G029082P02LogY ^ 2)) = N3.frac (10229231967186951928609) (4401115556792690217909025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4401115556792690217909025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4401115556792690217909025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (10229231967186951928609 : Int) * 4401115556792690217909025 = (10229231967186951928609 : Int) * 4401115556792690217909025 := rfl
  have hBridge19 : (q11EdgeS000G029082P02LogP0 * (q11EdgeS000G029082P02LogY ^ 2)) = q11EdgeS000G029082P02LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G029082P02LogY ^ 2) 0 q11EdgeS000G029082P02LogP0 q11EdgeS000G029082P02LogP1 q11EdgeS000G029082P02LogP0_exact hBridge19
theorem q11EdgeS000G029082P02LogP2_exact : (q11EdgeS000G029082P02LogY ^ 2) ^ (2 : Nat) = q11EdgeS000G029082P02LogP2 := by
  have hBridge1 : q11EdgeS000G029082P02LogP2 = N3.frac (104637186638519438377873920311416624632674881) (19369818144242631634885237222154457538843176450625) := rfl
  have hBridge2 : q11EdgeS000G029082P02LogP1 = N3.frac (10229231967186951928609) (4401115556792690217909025) := rfl
  have hBridge3 : q11EdgeS000G029082P02LogY = N3.frac (-101139665647) (2097883589905) := rfl
  have hInt4 : (2097883589905 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2097883589905 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4401115556792690217909025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-101139665647 : Int) * (-101139665647 : Int) * (4401115556792690217909025 : Int) = (10229231967186951928609 : Int) * 2097883589905 * 2097883589905 := rfl
  have hBridge8 : (q11EdgeS000G029082P02LogY * q11EdgeS000G029082P02LogY) = N3.frac (10229231967186951928609) (4401115556792690217909025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G029082P02LogY ^ 2) = (q11EdgeS000G029082P02LogY * q11EdgeS000G029082P02LogY) := pow_two q11EdgeS000G029082P02LogY
  have hBridge10 : (q11EdgeS000G029082P02LogY ^ 2) = N3.frac (10229231967186951928609) (4401115556792690217909025) := hBridge9.trans hBridge8
  have hInt11 : (4401115556792690217909025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4401115556792690217909025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (19369818144242631634885237222154457538843176450625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (10229231967186951928609 : Int) * (10229231967186951928609 : Int) * (19369818144242631634885237222154457538843176450625 : Int) = (104637186638519438377873920311416624632674881 : Int) * 4401115556792690217909025 * 4401115556792690217909025 := rfl
  have hBridge15 : (q11EdgeS000G029082P02LogP1 * (q11EdgeS000G029082P02LogY ^ 2)) = N3.frac (104637186638519438377873920311416624632674881) (19369818144242631634885237222154457538843176450625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (19369818144242631634885237222154457538843176450625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (19369818144242631634885237222154457538843176450625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (104637186638519438377873920311416624632674881 : Int) * 19369818144242631634885237222154457538843176450625 = (104637186638519438377873920311416624632674881 : Int) * 19369818144242631634885237222154457538843176450625 := rfl
  have hBridge19 : (q11EdgeS000G029082P02LogP1 * (q11EdgeS000G029082P02LogY ^ 2)) = q11EdgeS000G029082P02LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G029082P02LogY ^ 2) 1 q11EdgeS000G029082P02LogP1 q11EdgeS000G029082P02LogP2 q11EdgeS000G029082P02LogP1_exact hBridge19
theorem q11EdgeS000G029082P02LogP3_exact : (q11EdgeS000G029082P02LogY ^ 2) ^ (3 : Nat) = q11EdgeS000G029082P02LogP3 := by
  have hBridge1 : q11EdgeS000G029082P02LogP3 = N3.frac (1070358054519250436452125625878232591663060441299104512201419570529) (85248807966871563292289007723052612594571825041150392656362139508654390625) := rfl
  have hBridge2 : q11EdgeS000G029082P02LogP2 = N3.frac (104637186638519438377873920311416624632674881) (19369818144242631634885237222154457538843176450625) := rfl
  have hBridge3 : q11EdgeS000G029082P02LogY = N3.frac (-101139665647) (2097883589905) := rfl
  have hInt4 : (2097883589905 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2097883589905 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4401115556792690217909025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-101139665647 : Int) * (-101139665647 : Int) * (4401115556792690217909025 : Int) = (10229231967186951928609 : Int) * 2097883589905 * 2097883589905 := rfl
  have hBridge8 : (q11EdgeS000G029082P02LogY * q11EdgeS000G029082P02LogY) = N3.frac (10229231967186951928609) (4401115556792690217909025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G029082P02LogY ^ 2) = (q11EdgeS000G029082P02LogY * q11EdgeS000G029082P02LogY) := pow_two q11EdgeS000G029082P02LogY
  have hBridge10 : (q11EdgeS000G029082P02LogY ^ 2) = N3.frac (10229231967186951928609) (4401115556792690217909025) := hBridge9.trans hBridge8
  have hInt11 : (19369818144242631634885237222154457538843176450625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4401115556792690217909025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (85248807966871563292289007723052612594571825041150392656362139508654390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (104637186638519438377873920311416624632674881 : Int) * (10229231967186951928609 : Int) * (85248807966871563292289007723052612594571825041150392656362139508654390625 : Int) = (1070358054519250436452125625878232591663060441299104512201419570529 : Int) * 19369818144242631634885237222154457538843176450625 * 4401115556792690217909025 := rfl
  have hBridge15 : (q11EdgeS000G029082P02LogP2 * (q11EdgeS000G029082P02LogY ^ 2)) = N3.frac (1070358054519250436452125625878232591663060441299104512201419570529) (85248807966871563292289007723052612594571825041150392656362139508654390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (85248807966871563292289007723052612594571825041150392656362139508654390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (85248807966871563292289007723052612594571825041150392656362139508654390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1070358054519250436452125625878232591663060441299104512201419570529 : Int) * 85248807966871563292289007723052612594571825041150392656362139508654390625 = (1070358054519250436452125625878232591663060441299104512201419570529 : Int) * 85248807966871563292289007723052612594571825041150392656362139508654390625 := rfl
  have hBridge19 : (q11EdgeS000G029082P02LogP2 * (q11EdgeS000G029082P02LogY ^ 2)) = q11EdgeS000G029082P02LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G029082P02LogY ^ 2) 2 q11EdgeS000G029082P02LogP2 q11EdgeS000G029082P02LogP3 q11EdgeS000G029082P02LogP2_exact hBridge19
theorem q11EdgeS000G029082P02LogP4_exact : (q11EdgeS000G029082P02LogY ^ 2) ^ (4 : Nat) = q11EdgeS000G029082P02LogP4 := by
  have hBridge1 : q11EdgeS000G029082P02LogP4 = N3.frac (10948940827624350884029336554745289157356522341593616408888904835615367461520993048364161) (375189854941031066023475772717110223876885846973373307433159766503419681689537178649388573062890625) := rfl
  have hBridge2 : q11EdgeS000G029082P02LogP3 = N3.frac (1070358054519250436452125625878232591663060441299104512201419570529) (85248807966871563292289007723052612594571825041150392656362139508654390625) := rfl
  have hBridge3 : q11EdgeS000G029082P02LogY = N3.frac (-101139665647) (2097883589905) := rfl
  have hInt4 : (2097883589905 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2097883589905 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4401115556792690217909025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-101139665647 : Int) * (-101139665647 : Int) * (4401115556792690217909025 : Int) = (10229231967186951928609 : Int) * 2097883589905 * 2097883589905 := rfl
  have hBridge8 : (q11EdgeS000G029082P02LogY * q11EdgeS000G029082P02LogY) = N3.frac (10229231967186951928609) (4401115556792690217909025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G029082P02LogY ^ 2) = (q11EdgeS000G029082P02LogY * q11EdgeS000G029082P02LogY) := pow_two q11EdgeS000G029082P02LogY
  have hBridge10 : (q11EdgeS000G029082P02LogY ^ 2) = N3.frac (10229231967186951928609) (4401115556792690217909025) := hBridge9.trans hBridge8
  have hInt11 : (85248807966871563292289007723052612594571825041150392656362139508654390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4401115556792690217909025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (375189854941031066023475772717110223876885846973373307433159766503419681689537178649388573062890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1070358054519250436452125625878232591663060441299104512201419570529 : Int) * (10229231967186951928609 : Int) * (375189854941031066023475772717110223876885846973373307433159766503419681689537178649388573062890625 : Int) = (10948940827624350884029336554745289157356522341593616408888904835615367461520993048364161 : Int) * 85248807966871563292289007723052612594571825041150392656362139508654390625 * 4401115556792690217909025 := rfl
  have hBridge15 : (q11EdgeS000G029082P02LogP3 * (q11EdgeS000G029082P02LogY ^ 2)) = N3.frac (10948940827624350884029336554745289157356522341593616408888904835615367461520993048364161) (375189854941031066023475772717110223876885846973373307433159766503419681689537178649388573062890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (375189854941031066023475772717110223876885846973373307433159766503419681689537178649388573062890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (375189854941031066023475772717110223876885846973373307433159766503419681689537178649388573062890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (10948940827624350884029336554745289157356522341593616408888904835615367461520993048364161 : Int) * 375189854941031066023475772717110223876885846973373307433159766503419681689537178649388573062890625 = (10948940827624350884029336554745289157356522341593616408888904835615367461520993048364161 : Int) * 375189854941031066023475772717110223876885846973373307433159766503419681689537178649388573062890625 := rfl
  have hBridge19 : (q11EdgeS000G029082P02LogP3 * (q11EdgeS000G029082P02LogY ^ 2)) = q11EdgeS000G029082P02LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G029082P02LogY ^ 2) 3 q11EdgeS000G029082P02LogP3 q11EdgeS000G029082P02LogP4 q11EdgeS000G029082P02LogP3_exact hBridge19
theorem q11EdgeS000G029082P02LogP5_exact : (q11EdgeS000G029082P02LogY ^ 2) ^ (5 : Nat) = q11EdgeS000G029082P02LogP5 := by
  have hBridge1 : q11EdgeS000G029082P02LogP5 = N3.frac (111999255520773372334487792273143175956934206871304293024908251582262326443682343590161027005267248911506182049) (1651253907331764615225643680312055295832563777222807125720488115927697887375083574860496347716713624734366071807009775390625) := rfl
  have hBridge2 : q11EdgeS000G029082P02LogP4 = N3.frac (10948940827624350884029336554745289157356522341593616408888904835615367461520993048364161) (375189854941031066023475772717110223876885846973373307433159766503419681689537178649388573062890625) := rfl
  have hBridge3 : q11EdgeS000G029082P02LogY = N3.frac (-101139665647) (2097883589905) := rfl
  have hInt4 : (2097883589905 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2097883589905 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4401115556792690217909025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-101139665647 : Int) * (-101139665647 : Int) * (4401115556792690217909025 : Int) = (10229231967186951928609 : Int) * 2097883589905 * 2097883589905 := rfl
  have hBridge8 : (q11EdgeS000G029082P02LogY * q11EdgeS000G029082P02LogY) = N3.frac (10229231967186951928609) (4401115556792690217909025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G029082P02LogY ^ 2) = (q11EdgeS000G029082P02LogY * q11EdgeS000G029082P02LogY) := pow_two q11EdgeS000G029082P02LogY
  have hBridge10 : (q11EdgeS000G029082P02LogY ^ 2) = N3.frac (10229231967186951928609) (4401115556792690217909025) := hBridge9.trans hBridge8
  have hInt11 : (375189854941031066023475772717110223876885846973373307433159766503419681689537178649388573062890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4401115556792690217909025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1651253907331764615225643680312055295832563777222807125720488115927697887375083574860496347716713624734366071807009775390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (10948940827624350884029336554745289157356522341593616408888904835615367461520993048364161 : Int) * (10229231967186951928609 : Int) * (1651253907331764615225643680312055295832563777222807125720488115927697887375083574860496347716713624734366071807009775390625 : Int) = (111999255520773372334487792273143175956934206871304293024908251582262326443682343590161027005267248911506182049 : Int) * 375189854941031066023475772717110223876885846973373307433159766503419681689537178649388573062890625 * 4401115556792690217909025 := rfl
  have hBridge15 : (q11EdgeS000G029082P02LogP4 * (q11EdgeS000G029082P02LogY ^ 2)) = N3.frac (111999255520773372334487792273143175956934206871304293024908251582262326443682343590161027005267248911506182049) (1651253907331764615225643680312055295832563777222807125720488115927697887375083574860496347716713624734366071807009775390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1651253907331764615225643680312055295832563777222807125720488115927697887375083574860496347716713624734366071807009775390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1651253907331764615225643680312055295832563777222807125720488115927697887375083574860496347716713624734366071807009775390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (111999255520773372334487792273143175956934206871304293024908251582262326443682343590161027005267248911506182049 : Int) * 1651253907331764615225643680312055295832563777222807125720488115927697887375083574860496347716713624734366071807009775390625 = (111999255520773372334487792273143175956934206871304293024908251582262326443682343590161027005267248911506182049 : Int) * 1651253907331764615225643680312055295832563777222807125720488115927697887375083574860496347716713624734366071807009775390625 := rfl
  have hBridge19 : (q11EdgeS000G029082P02LogP4 * (q11EdgeS000G029082P02LogY ^ 2)) = q11EdgeS000G029082P02LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G029082P02LogY ^ 2) 4 q11EdgeS000G029082P02LogP4 q11EdgeS000G029082P02LogP5 q11EdgeS000G029082P02LogP4_exact hBridge19
theorem q11EdgeS000G029082P02LogP6_exact : (q11EdgeS000G029082P02LogY ^ 2) ^ (6 : Nat) = q11EdgeS000G029082P02LogP6 := by
  have hBridge1 : q11EdgeS000G029082P02LogP6 = N3.frac (1145666364874234689668716713912837108476207889103273218296240731767663983946086971989962278477771613019227835319222097088086805339841) (7267359259772544520625880318482871819087610897962595160523370880349004796813531032353593137237651356252396756629170563858038943462382852090087890625) := rfl
  have hBridge2 : q11EdgeS000G029082P02LogP5 = N3.frac (111999255520773372334487792273143175956934206871304293024908251582262326443682343590161027005267248911506182049) (1651253907331764615225643680312055295832563777222807125720488115927697887375083574860496347716713624734366071807009775390625) := rfl
  have hBridge3 : q11EdgeS000G029082P02LogY = N3.frac (-101139665647) (2097883589905) := rfl
  have hInt4 : (2097883589905 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2097883589905 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4401115556792690217909025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-101139665647 : Int) * (-101139665647 : Int) * (4401115556792690217909025 : Int) = (10229231967186951928609 : Int) * 2097883589905 * 2097883589905 := rfl
  have hBridge8 : (q11EdgeS000G029082P02LogY * q11EdgeS000G029082P02LogY) = N3.frac (10229231967186951928609) (4401115556792690217909025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G029082P02LogY ^ 2) = (q11EdgeS000G029082P02LogY * q11EdgeS000G029082P02LogY) := pow_two q11EdgeS000G029082P02LogY
  have hBridge10 : (q11EdgeS000G029082P02LogY ^ 2) = N3.frac (10229231967186951928609) (4401115556792690217909025) := hBridge9.trans hBridge8
  have hInt11 : (1651253907331764615225643680312055295832563777222807125720488115927697887375083574860496347716713624734366071807009775390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4401115556792690217909025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (7267359259772544520625880318482871819087610897962595160523370880349004796813531032353593137237651356252396756629170563858038943462382852090087890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (111999255520773372334487792273143175956934206871304293024908251582262326443682343590161027005267248911506182049 : Int) * (10229231967186951928609 : Int) * (7267359259772544520625880318482871819087610897962595160523370880349004796813531032353593137237651356252396756629170563858038943462382852090087890625 : Int) = (1145666364874234689668716713912837108476207889103273218296240731767663983946086971989962278477771613019227835319222097088086805339841 : Int) * 1651253907331764615225643680312055295832563777222807125720488115927697887375083574860496347716713624734366071807009775390625 * 4401115556792690217909025 := rfl
  have hBridge15 : (q11EdgeS000G029082P02LogP5 * (q11EdgeS000G029082P02LogY ^ 2)) = N3.frac (1145666364874234689668716713912837108476207889103273218296240731767663983946086971989962278477771613019227835319222097088086805339841) (7267359259772544520625880318482871819087610897962595160523370880349004796813531032353593137237651356252396756629170563858038943462382852090087890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (7267359259772544520625880318482871819087610897962595160523370880349004796813531032353593137237651356252396756629170563858038943462382852090087890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (7267359259772544520625880318482871819087610897962595160523370880349004796813531032353593137237651356252396756629170563858038943462382852090087890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1145666364874234689668716713912837108476207889103273218296240731767663983946086971989962278477771613019227835319222097088086805339841 : Int) * 7267359259772544520625880318482871819087610897962595160523370880349004796813531032353593137237651356252396756629170563858038943462382852090087890625 = (1145666364874234689668716713912837108476207889103273218296240731767663983946086971989962278477771613019227835319222097088086805339841 : Int) * 7267359259772544520625880318482871819087610897962595160523370880349004796813531032353593137237651356252396756629170563858038943462382852090087890625 := rfl
  have hBridge19 : (q11EdgeS000G029082P02LogP5 * (q11EdgeS000G029082P02LogY ^ 2)) = q11EdgeS000G029082P02LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G029082P02LogY ^ 2) 5 q11EdgeS000G029082P02LogP5 q11EdgeS000G029082P02LogP6 q11EdgeS000G029082P02LogP5_exact hBridge19
def q11EdgeS000G029082P02LogPositive : QI := ⟨((1418148877141 : Rat) / 1099511627776), ((177268609643 : Rat) / 137438953472)⟩
theorem q11EdgeS000G029082P02LogPositive_exact : logPos q11EdgeS000G029082P02LogArgument q11EdgeS000G029082P02LogK = q11EdgeS000G029082P02LogPositive := by
  refine q11LogPos082_exact q11EdgeS000G029082P02LogArgument q11EdgeS000G029082P02LogK q11EdgeS000G029082P02LogDown q11EdgeS000G029082P02LogUp q11EdgeS000G029082P02LogY q11EdgeS000G029082P02LogH0 q11EdgeS000G029082P02LogP6 q11EdgeS000G029082P02LogPositive
    q11EdgeS000G029082P02LogDown_exact q11EdgeS000G029082P02LogUp_exact q11EdgeS000G029082P02LogY_exact q11EdgeS000G029082P02LogH0_exact q11EdgeS000G029082P02LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G029082P02LogDown = N3.frac (998371962129) (1099511627776) := rfl
  have hBridge5 : q11EdgeS000G029082P02LogUp = N3.frac (499185981065) (549755813888) := rfl
  have hBridge6 : q11EdgeS000G029082P02LogY = N3.frac (-101139665647) (2097883589905) := rfl
  have hBridge7 : q11EdgeS000G029082P02LogH0 = N3.frac (1145206752013629555419707820376896513592834296424447229571624623204971951974033340285385162700646948928276976199564961606262012) (1144318957780912878351371070456254320011966697615405338124298264337894635950932917378323968967682541940915687762257774345703125) := rfl
  have hBridge8 : q11EdgeS000G029082P02LogP6 = N3.frac (1145666364874234689668716713912837108476207889103273218296240731767663983946086971989962278477771613019227835319222097088086805339841) (7267359259772544520625880318482871819087610897962595160523370880349004796813531032353593137237651356252396756629170563858038943462382852090087890625) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (998371962129 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 998371962128 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS000G029082P02LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (2097883589905 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2097883589904 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-101139665647 : Int) * 1 < (0 : Int) * 2097883589905 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 101139665646 rfl
  have hBridge16 : q11EdgeS000G029082P02LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS000G029082P02LogY) = N3.frac (101139665647) (2097883589905) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-101139665647) (2097883589905))
  have hInt18 : (2097883589905 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1144318957780912878351371070456254320011966697615405338124298264337894635950932917378323968967682541940915687762257774345703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2400647963145769641723820899267529499126369378152714153775903201898143036798386222143473049050029668015403929445617415812359084386376953125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-101139665647 : Int) * (1145206752013629555419707820376896513592834296424447229571624623204971951974033340285385162700646948928276976199564961606262012 : Int) * (2400647963145769641723820899267529499126369378152714153775903201898143036798386222143473049050029668015403929445617415812359084386376953125 : Int) = (-115825827995345337222066505707350446908299251435443080395669565429543220770666673662494430916158127965196618356632176963713731955157501764 : Int) * 2097883589905 * 1144318957780912878351371070456254320011966697615405338124298264337894635950932917378323968967682541940915687762257774345703125 := rfl
  have hBridge22 : (q11EdgeS000G029082P02LogY * q11EdgeS000G029082P02LogH0) = N3.frac (-115825827995345337222066505707350446908299251435443080395669565429543220770666673662494430916158127965196618356632176963713731955157501764) (2400647963145769641723820899267529499126369378152714153775903201898143036798386222143473049050029668015403929445617415812359084386376953125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2400647963145769641723820899267529499126369378152714153775903201898143036798386222143473049050029668015403929445617415812359084386376953125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2400647963145769641723820899267529499126369378152714153775903201898143036798386222143473049050029668015403929445617415812359084386376953125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-115825827995345337222066505707350446908299251435443080395669565429543220770666673662494430916158127965196618356632176963713731955157501764 : Int) * (2400647963145769641723820899267529499126369378152714153775903201898143036798386222143473049050029668015403929445617415812359084386376953125 : Int) = (-231651655990690674444133011414700893816598502870886160791339130859086441541333347324988861832316255930393236713264353927427463910315003528 : Int) * 1 * 2400647963145769641723820899267529499126369378152714153775903201898143036798386222143473049050029668015403929445617415812359084386376953125 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS000G029082P02LogY * q11EdgeS000G029082P02LogH0)) = N3.frac (-231651655990690674444133011414700893816598502870886160791339130859086441541333347324988861832316255930393236713264353927427463910315003528) (2400647963145769641723820899267529499126369378152714153775903201898143036798386222143473049050029668015403929445617415812359084386376953125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2097883589905 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (7267359259772544520625880318482871819087610897962595160523370880349004796813531032353593137237651356252396756629170563858038943462382852090087890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (15246073733020969152687059119989731855081474852327569785768949041118310402433235587033076672073895362385570175057582949349055785504157068068266216451343994140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (101139665647 : Int) * (1145666364874234689668716713912837108476207889103273218296240731767663983946086971989962278477771613019227835319222097088086805339841 : Int) * (15246073733020969152687059119989731855081474852327569785768949041118310402433235587033076672073895362385570175057582949349055785504157068068266216451343994140625 : Int) = (115872313086394001718102813640704898252457935558368707951771430608004146622551212021047439085384125062392575446301700411623271798983892948142127 : Int) * 2097883589905 * 7267359259772544520625880318482871819087610897962595160523370880349004796813531032353593137237651356252396756629170563858038943462382852090087890625 := rfl
  have hBridge32 : ((-q11EdgeS000G029082P02LogY) * q11EdgeS000G029082P02LogP6) = N3.frac (115872313086394001718102813640704898252457935558368707951771430608004146622551212021047439085384125062392575446301700411623271798983892948142127) (15246073733020969152687059119989731855081474852327569785768949041118310402433235587033076672073895362385570175057582949349055785504157068068266216451343994140625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (2097883589905 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (2097883589905 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (4401115556792690217909025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-101139665647 : Int) * (-101139665647 : Int) * (4401115556792690217909025 : Int) = (10229231967186951928609 : Int) * 2097883589905 * 2097883589905 := rfl
  have hBridge37 : (q11EdgeS000G029082P02LogY * q11EdgeS000G029082P02LogY) = N3.frac (10229231967186951928609) (4401115556792690217909025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS000G029082P02LogY ^ 2) = (q11EdgeS000G029082P02LogY * q11EdgeS000G029082P02LogY) := pow_two q11EdgeS000G029082P02LogY
  have hBridge39 : (q11EdgeS000G029082P02LogY ^ 2) = N3.frac (10229231967186951928609) (4401115556792690217909025) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (4401115556792690217909025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (4401115556792690217909025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 4401115556792690217909025 - (10229231967186951928609 : Int) * 1) * (4401115556792690217909025 : Int) = (4390886324825503265980416 : Int) * 1 * 4401115556792690217909025 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS000G029082P02LogY ^ 2)) = N3.frac (4390886324825503265980416) (4401115556792690217909025) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (15246073733020969152687059119989731855081474852327569785768949041118310402433235587033076672073895362385570175057582949349055785504157068068266216451343994140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (4401115556792690217909025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (15210638256994168358363017540022502402108843508069327174563362327225192889686998551206427927290815855530183618022566109487569883686326105685145891635200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (4390886324825503265980416 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (115872313086394001718102813640704898252457935558368707951771430608004146622551212021047439085384125062392575446301700411623271798983892948142127 : Int) * 4401115556792690217909025 * (15210638256994168358363017540022502402108843508069327174563362327225192889686998551206427927290815855530183618022566109487569883686326105685145891635200000000000 : Int) = (115872313086394001718102813640704898252457935558368707951771430608004146622551212021047439085384125062392575446301700411623271798983892948142127 : Int) * 15246073733020969152687059119989731855081474852327569785768949041118310402433235587033076672073895362385570175057582949349055785504157068068266216451343994140625 * (4390886324825503265980416 : Int) := rfl
  have hBridge50 : (((-q11EdgeS000G029082P02LogY) * q11EdgeS000G029082P02LogP6) / ((1 : Rat) - (q11EdgeS000G029082P02LogY ^ 2))) = N3.frac (115872313086394001718102813640704898252457935558368707951771430608004146622551212021047439085384125062392575446301700411623271798983892948142127) (15210638256994168358363017540022502402108843508069327174563362327225192889686998551206427927290815855530183618022566109487569883686326105685145891635200000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (15210638256994168358363017540022502402108843508069327174563362327225192889686998551206427927290815855530183618022566109487569883686326105685145891635200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (7605319128497084179181508770011251201054421754034663587281681163612596444843499275603213963645407927765091809011283054743784941843163052842572945817600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (115872313086394001718102813640704898252457935558368707951771430608004146622551212021047439085384125062392575446301700411623271798983892948142127 : Int) * (7605319128497084179181508770011251201054421754034663587281681163612596444843499275603213963645407927765091809011283054743784941843163052842572945817600000000000 : Int) = (115872313086394001718102813640704898252457935558368707951771430608004146622551212021047439085384125062392575446301700411623271798983892948142127 : Int) * 1 * 15210638256994168358363017540022502402108843508069327174563362327225192889686998551206427927290815855530183618022566109487569883686326105685145891635200000000000 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS000G029082P02LogY) * q11EdgeS000G029082P02LogP6) / ((1 : Rat) - (q11EdgeS000G029082P02LogY ^ 2)))) = N3.frac (115872313086394001718102813640704898252457935558368707951771430608004146622551212021047439085384125062392575446301700411623271798983892948142127) (7605319128497084179181508770011251201054421754034663587281681163612596444843499275603213963645407927765091809011283054743784941843163052842572945817600000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge61 : (q11EdgeS000G029082P02LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS000G029082P02LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS000G029082P02LogK : Rat) = N3.frac (2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS000G029082P02LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((499185981065 : Int) * 1099511627776 - (998371962129 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS000G029082P02LogUp - q11EdgeS000G029082P02LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (998371962129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (998371962129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (998371962129 : Int) = (1 : Int) * 1099511627776 * (998371962129 : Int) := rfl
  have hBridge77 : ((q11EdgeS000G029082P02LogUp - q11EdgeS000G029082P02LogDown) / q11EdgeS000G029082P02LogDown) = N3.frac (1) (998371962129) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (2400647963145769641723820899267529499126369378152714153775903201898143036798386222143473049050029668015403929445617415812359084386376953125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (7605319128497084179181508770011251201054421754034663587281681163612596444843499275603213963645407927765091809011283054743784941843163052842572945817600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (351365743736565289078185705174519805488714285036401457732413669758901955751769666532868485120417846262747241576321277129162864313154133041326870096773120000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-231651655990690674444133011414700893816598502870886160791339130859086441541333347324988861832316255930393236713264353927427463910315003528 : Int) * 7605319128497084179181508770011251201054421754034663587281681163612596444843499275603213963645407927765091809011283054743784941843163052842572945817600000000000 - (115872313086394001718102813640704898252457935558368707951771430608004146622551212021047439085384125062392575446301700411623271798983892948142127 : Int) * 2400647963145769641723820899267529499126369378152714153775903201898143036798386222143473049050029668015403929445617415812359084386376953125) * (351365743736565289078185705174519805488714285036401457732413669758901955751769666532868485120417846262747241576321277129162864313154133041326870096773120000000000 : Int) = (-33905202947090190430673094363942842593110506794493784197079244273382213697256951863937573302272269572052845437135730051590550563354707045390303050387384651463189 : Int) * 2400647963145769641723820899267529499126369378152714153775903201898143036798386222143473049050029668015403929445617415812359084386376953125 * 7605319128497084179181508770011251201054421754034663587281681163612596444843499275603213963645407927765091809011283054743784941843163052842572945817600000000000 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS000G029082P02LogY * q11EdgeS000G029082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS000G029082P02LogY) * q11EdgeS000G029082P02LogP6) / ((1 : Rat) - (q11EdgeS000G029082P02LogY ^ 2))))) = N3.frac (-33905202947090190430673094363942842593110506794493784197079244273382213697256951863937573302272269572052845437135730051590550563354707045390303050387384651463189) (351365743736565289078185705174519805488714285036401457732413669758901955751769666532868485120417846262747241576321277129162864313154133041326870096773120000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS000G029082P02LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (351365743736565289078185705174519805488714285036401457732413669758901955751769666532868485120417846262747241576321277129162864313154133041326870096773120000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (17156530455886977005770786385474599877378627199043039928340511218696384558191878248675219000020402649548205155093812359822405484040729152408538578944000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-33905202947090190430673094363942842593110506794493784197079244273382213697256951863937573302272269572052845437135730051590550563354707045390303050387384651463189 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 351365743736565289078185705174519805488714285036401457732413669758901955751769666532868485120417846262747241576321277129162864313154133041326870096773120000000000) * (17156530455886977005770786385474599877378627199043039928340511218696384558191878248675219000020402649548205155093812359822405484040729152408538578944000000000000000000000 : Int) = (22128473939726894325214653750563001476662930231467163175076938965659109685603931624845750966114786061913163892847726978046769943398220335181686538051668010414433096840671 : Int) * 351365743736565289078185705174519805488714285036401457732413669758901955751769666532868485120417846262747241576321277129162864313154133041326870096773120000000000 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS000G029082P02LogY * q11EdgeS000G029082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS000G029082P02LogY) * q11EdgeS000G029082P02LogP6) / ((1 : Rat) - (q11EdgeS000G029082P02LogY ^ 2))))) + ((q11EdgeS000G029082P02LogK : Rat) * L2.lo)) = N3.frac (22128473939726894325214653750563001476662930231467163175076938965659109685603931624845750966114786061913163892847726978046769943398220335181686538051668010414433096840671) (17156530455886977005770786385474599877378627199043039928340511218696384558191878248675219000020402649548205155093812359822405484040729152408538578944000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (2400647963145769641723820899267529499126369378152714153775903201898143036798386222143473049050029668015403929445617415812359084386376953125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (7605319128497084179181508770011251201054421754034663587281681163612596444843499275603213963645407927765091809011283054743784941843163052842572945817600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (1756828718682826445390928525872599027443571425182007288662068348794509778758848332664342425602089231313736207881606385645814321565770665206634350483865600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-231651655990690674444133011414700893816598502870886160791339130859086441541333347324988861832316255930393236713264353927427463910315003528 : Int) * 7605319128497084179181508770011251201054421754034663587281681163612596444843499275603213963645407927765091809011283054743784941843163052842572945817600000000000 + (115872313086394001718102813640704898252457935558368707951771430608004146622551212021047439085384125062392575446301700411623271798983892948142127 : Int) * 2400647963145769641723820899267529499126369378152714153775903201898143036798386222143473049050029668015403929445617415812359084386376953125) * (1756828718682826445390928525872599027443571425182007288662068348794509778758848332664342425602089231313736207881606385645814321565770665206634350483865600000000000 : Int) = (-169526014735450898620356825905685419202052631966805928349829993400567994767883818421772126892701394136347369738212871432582896625387945056999944121378381215653271 : Int) * 2400647963145769641723820899267529499126369378152714153775903201898143036798386222143473049050029668015403929445617415812359084386376953125 * 7605319128497084179181508770011251201054421754034663587281681163612596444843499275603213963645407927765091809011283054743784941843163052842572945817600000000000 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS000G029082P02LogY * q11EdgeS000G029082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS000G029082P02LogY) * q11EdgeS000G029082P02LogP6) / ((1 : Rat) - (q11EdgeS000G029082P02LogY ^ 2))))) = N3.frac (-169526014735450898620356825905685419202052631966805928349829993400567994767883818421772126892701394136347369738212871432582896625387945056999944121378381215653271) (1756828718682826445390928525872599027443571425182007288662068348794509778758848332664342425602089231313736207881606385645814321565770665206634350483865600000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (1756828718682826445390928525872599027443571425182007288662068348794509778758848332664342425602089231313736207881606385645814321565770665206634350483865600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (998371962129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (1756828718682826445390928525872599027443571425182007288662068348794509778758848332664342425602089231313736207881606385645814321565770665206634350483865600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-169526014735450898620356825905685419202052631966805928349829993400567994767883818421772126892701394136347369738212871432582896625387945056999944121378381215653271 : Int) * 998371962129 + (1 : Int) * 1756828718682826445390928525872599027443571425182007288662068348794509778758848332664342425602089231313736207881606385645814321565770665206634350483865600000000000) * (1756828718682826445390928525872599027443571425182007288662068348794509778758848332664342425602089231313736207881606385645814321565770665206634350483865600000000000 : Int) = (-169526014733691205053906463214792030772994012309681573439898172313147609630388060006210877890942126677697380397719064993978298317301824004831753274811981215653271 : Int) * 1756828718682826445390928525872599027443571425182007288662068348794509778758848332664342425602089231313736207881606385645814321565770665206634350483865600000000000 * 998371962129 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS000G029082P02LogY * q11EdgeS000G029082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS000G029082P02LogY) * q11EdgeS000G029082P02LogP6) / ((1 : Rat) - (q11EdgeS000G029082P02LogY ^ 2))))) + ((q11EdgeS000G029082P02LogUp - q11EdgeS000G029082P02LogDown) / q11EdgeS000G029082P02LogDown)) = N3.frac (-169526014733691205053906463214792030772994012309681573439898172313147609630388060006210877890942126677697380397719064993978298317301824004831753274811981215653271) (1756828718682826445390928525872599027443571425182007288662068348794509778758848332664342425602089231313736207881606385645814321565770665206634350483865600000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS000G029082P02LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (1756828718682826445390928525872599027443571425182007288662068348794509778758848332664342425602089231313736207881606385645814321565770665206634350483865600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (17156530455886977005770786385474599877378627199043039928340511218696384558191878248675219000020402649548205155093812359822405484040729152408538578944000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-169526014733691205053906463214792030772994012309681573439898172313147609630388060006210877890942126677697380397719064993978298317301824004831753274811981215653271 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 1756828718682826445390928525872599027443571425182007288662068348794509778758848332664342425602089231313736207881606385645814321565770665206634350483865600000000000) * (17156530455886977005770786385474599877378627199043039928340511218696384558191878248675219000020402649548205155093812359822405484040729152408538578944000000000000000000000 : Int) = (22128473939744079355517121192382218616148676117351270065705700605347854543350228851516317452227451275271518694011435608189366885929811389804844649577610230844862224779809 : Int) * 1756828718682826445390928525872599027443571425182007288662068348794509778758848332664342425602089231313736207881606385645814321565770665206634350483865600000000000 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS000G029082P02LogY * q11EdgeS000G029082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS000G029082P02LogY) * q11EdgeS000G029082P02LogP6) / ((1 : Rat) - (q11EdgeS000G029082P02LogY ^ 2))))) + ((q11EdgeS000G029082P02LogUp - q11EdgeS000G029082P02LogDown) / q11EdgeS000G029082P02LogDown)) + ((q11EdgeS000G029082P02LogK : Rat) * L2.hi)) = N3.frac (22128473939744079355517121192382218616148676117351270065705700605347854543350228851516317452227451275271518694011435608189366885929811389804844649577610230844862224779809) (17156530455886977005770786385474599877378627199043039928340511218696384558191878248675219000020402649548205155093812359822405484040729152408538578944000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (17156530455886977005770786385474599877378627199043039928340511218696384558191878248675219000020402649548205155093812359822405484040729152408538578944000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1418148877141 : Int) * 17156530455886977005770786385474599877378627199043039928340511218696384558191878248675219000020402649548205155093812359822405484040729152408538578944000000000000000000000 ≤ (22128473939726894325214653750563001476662930231467163175076938965659109685603931624845750966114786061913163892847726978046769943398220335181686538051668010414433096840671 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 16428018463174076108375421565193646443452055214524547875058208145162942875012813998790167848651076939075379134741638158807982718046844727962272203616654671534814130077696 rfl
  have hInt115 : (22128473939726894325214653750563001476662930231467163175076938965659109685603931624845750966114786061913163892847726978046769943398220335181686538051668010414433096840671 : Int) * 1099511627776 < ((1418148877141 : Int)+1) * 17156530455886977005770786385474599877378627199043039928340511218696384558191878248675219000020402649548205155093812359822405484040729152408538578944000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 728511992712900897395364820280953433926571984518492053282303073533441683179064249885051151369325710472826020352174201014422765993884424446266375327345328465185869922303 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS000G029082P02LogY * q11EdgeS000G029082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS000G029082P02LogY) * q11EdgeS000G029082P02LogP6) / ((1 : Rat) - (q11EdgeS000G029082P02LogY ^ 2))))) + ((q11EdgeS000G029082P02LogK : Rat) * L2.lo))) = N3.frac (1418148877141) 1099511627776 := root129_rdn_cert (1418148877141 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (17156530455886977005770786385474599877378627199043039928340511218696384558191878248675219000020402649548205155093812359822405484040729152408538578944000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1418148877144 : Int)-1) * 17156530455886977005770786385474599877378627199043039928340511218696384558191878248675219000020402649548205155093812359822405484040729152408538578944000000000000000000000 < (22128473939744079355517121192382218616148676117351270065705700605347854543350228851516317452227451275271518694011435608189366885929811389804844649577610230844862224779809 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1010098192645984680723860548215349226624309019646178595655850234751000291898055555208757117985298676833063809619916717953578521834491892852073083313588494100596768374783 rfl
  have hInt119 : (22128473939744079355517121192382218616148676117351270065705700605347854543350228851516317452227451275271518694011435608189366885929811389804844649577610230844862224779809 : Int) * 1099511627776 ≤ (1418148877144 : Int) * 17156530455886977005770786385474599877378627199043039928340511218696384558191878248675219000020402649548205155093812359822405484040729152408538578944000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 16146432263240992325046925837259250650754318179396861332684660983945384266293822693466461882035103972715141345473895641868826962206237259556465495630411505899403231625216 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS000G029082P02LogY * q11EdgeS000G029082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS000G029082P02LogY) * q11EdgeS000G029082P02LogP6) / ((1 : Rat) - (q11EdgeS000G029082P02LogY ^ 2))))) + ((q11EdgeS000G029082P02LogUp - q11EdgeS000G029082P02LogDown) / q11EdgeS000G029082P02LogDown)) + ((q11EdgeS000G029082P02LogK : Rat) * L2.hi))) = N3.frac (1418148877144) 1099511627776 := root129_rup_cert (1418148877144 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS000G029082P02LogPositive.lo = N3.frac (1418148877141) (1099511627776) := rfl
  have hBridge122 : q11EdgeS000G029082P02LogPositive.hi = N3.frac (177268609643) (137438953472) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1418148877141 : Int) * 1099511627776 = (1418148877141 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS000G029082P02LogY * q11EdgeS000G029082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS000G029082P02LogY) * q11EdgeS000G029082P02LogP6) / ((1 : Rat) - (q11EdgeS000G029082P02LogY ^ 2))))) + ((q11EdgeS000G029082P02LogK : Rat) * L2.lo))) = q11EdgeS000G029082P02LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1418148877144 : Int) * 137438953472 = (177268609643 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS000G029082P02LogY * q11EdgeS000G029082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS000G029082P02LogY) * q11EdgeS000G029082P02LogP6) / ((1 : Rat) - (q11EdgeS000G029082P02LogY ^ 2))))) + ((q11EdgeS000G029082P02LogUp - q11EdgeS000G029082P02LogDown) / q11EdgeS000G029082P02LogDown)) + ((q11EdgeS000G029082P02LogK : Rat) * L2.hi))) = q11EdgeS000G029082P02LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS000G029082P02LogValue : QI := ⟨((1418148877141 : Rat) / 1099511627776), ((177268609643 : Rat) / 137438953472)⟩
theorem q11EdgeS000G029082P02LogValue_exact : logI q11EdgeS000G029082P02LogArgument = q11EdgeS000G029082P02LogValue := by
  refine q11LogI082_exact q11EdgeS000G029082P02LogArgument q11EdgeS000G029082P02LogK q11EdgeS000G029082P02LogPositive q11EdgeS000G029082P02LogValue q11EdgeS000G029082P02LogK_exact q11EdgeS000G029082P02LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G029082P02LogArgument = N3.frac (90894427323060878310287677213628700055319081) (25025612580461848892700651683230752025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (25025612580461848892700651683230752025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25025612580461848892700651683230752024999999 rfl
  have hInt7 : (0 : Int) * 25025612580461848892700651683230752025000000 < (90894427323060878310287677213628700055319081 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 90894427323060878310287677213628700055319080 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS000G029082P02LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G029082P02LogPositive.lo = N3.frac (1418148877141) (1099511627776) := rfl
  have hBridge10 : q11EdgeS000G029082P02LogPositive.hi = N3.frac (177268609643) (137438953472) := rfl
  have hBridge11 : q11EdgeS000G029082P02LogValue.lo = N3.frac (1418148877141) (1099511627776) := rfl
  have hBridge12 : q11EdgeS000G029082P02LogValue.hi = N3.frac (177268609643) (137438953472) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1418148877141 : Int) * 1099511627776 = (1418148877141 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS000G029082P02LogPositive.lo = q11EdgeS000G029082P02LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (177268609643 : Int) * 137438953472 = (177268609643 : Int) * 137438953472 := rfl
  have hBridge20 : q11EdgeS000G029082P02LogPositive.hi = q11EdgeS000G029082P02LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS000G029082P02AtanMagnitude : Rat := ((9530335096333999170509 : Rat) / 259114404550000000000)
def q11EdgeS000G029082P02AtanReduced : Rat := ((259114404550000000000 : Rat) / 9530335096333999170509)
def q11EdgeS000G029082P02AtanRatio : Rat := ((259114404550000000000 : Rat) / 9530335096333999170509)
def q11EdgeS000G029082P02AtanDown : Rat := ((29893943691 : Rat) / 1099511627776)
def q11EdgeS000G029082P02AtanUp : Rat := ((7473485923 : Rat) / 274877906944)
def q11EdgeS000G029082P02AtanIndex : Nat := 0
theorem q11EdgeS000G029082P02AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS000G029082P02AtanArgument = q11EdgeS000G029082P02AtanMagnitude := by
  have hBridge1 : q11EdgeS000G029082P02AtanArgument = N3.frac (9530335096333999170509) (259114404550000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (259114404550000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 259114404549999999999 rfl
  have hInt5 : (0 : Int) * 259114404550000000000 ≤ (9530335096333999170509 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9530335096333999170509 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS000G029082P02AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS000G029082P02AtanMagnitude = N3.frac (9530335096333999170509) (259114404550000000000) := rfl
  have hInt8 : (259114404550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (259114404550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (9530335096333999170509 : Int) * 259114404550000000000 = (9530335096333999170509 : Int) * 259114404550000000000 := rfl
  have hBridge11 : q11EdgeS000G029082P02AtanArgument = q11EdgeS000G029082P02AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS000G029082P02AtanReduced_exact : q11AtanPArg082 q11EdgeS000G029082P02AtanMagnitude = q11EdgeS000G029082P02AtanReduced := by
  have hBridge1 : q11EdgeS000G029082P02AtanMagnitude = N3.frac (9530335096333999170509) (259114404550000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (259114404550000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 259114404549999999999 rfl
  have hInt5 : (1 : Int) * 259114404550000000000 < (9530335096333999170509 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9271220691783999170508 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS000G029082P02AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (259114404550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (9530335096333999170509 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (9530335096333999170509 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 259114404550000000000 * (9530335096333999170509 : Int) = (259114404550000000000 : Int) * 1 * (9530335096333999170509 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS000G029082P02AtanMagnitude) = N3.frac (259114404550000000000) (9530335096333999170509) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS000G029082P02AtanReduced = N3.frac (259114404550000000000) (9530335096333999170509) := rfl
  have hInt14 : (9530335096333999170509 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9530335096333999170509 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (259114404550000000000 : Int) * 9530335096333999170509 = (259114404550000000000 : Int) * 9530335096333999170509 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS000G029082P02AtanMagnitude) = q11EdgeS000G029082P02AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS000G029082P02AtanIndex_exact : atIdx q11EdgeS000G029082P02AtanReduced = q11EdgeS000G029082P02AtanIndex := by
  have hBridge1 : q11EdgeS000G029082P02AtanReduced = N3.frac (259114404550000000000) (9530335096333999170509) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (9530335096333999170509 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9530335096333999170508 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (259114404550000000000 : Int) * 8 < (1 : Int) * 9530335096333999170509 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7457419859933999170508 rfl
  have hBridge13 : q11EdgeS000G029082P02AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS000G029082P02AtanIndex]
theorem q11EdgeS000G029082P02AtanRatio_exact : (q11EdgeS000G029082P02AtanReduced - (q11EdgeS000G029082P02AtanIndex : Rat) / 4) / (1 + q11EdgeS000G029082P02AtanReduced * ((q11EdgeS000G029082P02AtanIndex : Rat) / 4)) = q11EdgeS000G029082P02AtanRatio := by
  have hBridge1 : q11EdgeS000G029082P02AtanReduced = N3.frac (259114404550000000000) (9530335096333999170509) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS000G029082P02AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS000G029082P02AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS000G029082P02AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS000G029082P02AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (9530335096333999170509 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9530335096333999170509 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((259114404550000000000 : Int) * 1 - (0 : Int) * 9530335096333999170509) * (9530335096333999170509 : Int) = (259114404550000000000 : Int) * 9530335096333999170509 * 1 := rfl
  have hBridge16 : (q11EdgeS000G029082P02AtanReduced - ((q11EdgeS000G029082P02AtanIndex : Rat) / (4 : Rat))) = N3.frac (259114404550000000000) (9530335096333999170509) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (9530335096333999170509 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (259114404550000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 9530335096333999170509 * 1 := rfl
  have hBridge22 : (q11EdgeS000G029082P02AtanReduced * ((q11EdgeS000G029082P02AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS000G029082P02AtanReduced * ((q11EdgeS000G029082P02AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (9530335096333999170509 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (9530335096333999170509 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (259114404550000000000 : Int) * 1 * (9530335096333999170509 : Int) = (259114404550000000000 : Int) * 9530335096333999170509 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS000G029082P02AtanReduced - ((q11EdgeS000G029082P02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G029082P02AtanReduced * ((q11EdgeS000G029082P02AtanIndex : Rat) / (4 : Rat))))) = N3.frac (259114404550000000000) (9530335096333999170509) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS000G029082P02AtanRatio = N3.frac (259114404550000000000) (9530335096333999170509) := rfl
  have hInt35 : (9530335096333999170509 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (9530335096333999170509 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (259114404550000000000 : Int) * 9530335096333999170509 = (259114404550000000000 : Int) * 9530335096333999170509 := rfl
  have hBridge38 : ((q11EdgeS000G029082P02AtanReduced - ((q11EdgeS000G029082P02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G029082P02AtanReduced * ((q11EdgeS000G029082P02AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS000G029082P02AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS000G029082P02AtanDown_exact : rdn q11EdgeS000G029082P02AtanRatio = q11EdgeS000G029082P02AtanDown := by
  have hBridge1 : q11EdgeS000G029082P02AtanRatio = N3.frac (259114404550000000000) (9530335096333999170509) := rfl
  have hInt2 : 0 < (9530335096333999170509 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (29893943691 : Int) * 9530335096333999170509 ≤ (259114404550000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 809849048763246191281 rfl
  have hInt4 : (259114404550000000000 : Int) * 1099511627776 < ((29893943691 : Int)+1) * 9530335096333999170509 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8720486047570752979227 rfl
  have hBridge5 : (rdn q11EdgeS000G029082P02AtanRatio) = N3.frac (29893943691) 1099511627776 := root129_rdn_cert (29893943691 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G029082P02AtanDown = N3.frac (29893943691) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (29893943691 : Int) * 1099511627776 = (29893943691 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS000G029082P02AtanRatio) = q11EdgeS000G029082P02AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS000G029082P02AtanUp_exact : rup q11EdgeS000G029082P02AtanRatio = q11EdgeS000G029082P02AtanUp := by
  have hBridge1 : q11EdgeS000G029082P02AtanRatio = N3.frac (259114404550000000000) (9530335096333999170509) := rfl
  have hInt2 : 0 < (9530335096333999170509 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((29893943692 : Int)-1) * 9530335096333999170509 < (259114404550000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 809849048763246191280 rfl
  have hInt4 : (259114404550000000000 : Int) * 1099511627776 ≤ (29893943692 : Int) * 9530335096333999170509 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8720486047570752979228 rfl
  have hBridge5 : (rup q11EdgeS000G029082P02AtanRatio) = N3.frac (29893943692) 1099511627776 := root129_rup_cert (29893943692 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G029082P02AtanUp = N3.frac (7473485923) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (29893943692 : Int) * 274877906944 = (7473485923 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS000G029082P02AtanRatio) = q11EdgeS000G029082P02AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS000G029082P02AtanH0 : Rat := ((993921346387148070834587316461986727474651295613026493822692084119174405829544704612731369022039181136714159392651013137237 : Rat) / (385 * 2 ^ 400))
def q11EdgeS000G029082P02AtanH1 : Rat := ((821990466365510322150859471678775321350006536421625030150452162800340358513978894668383290366607049 : Rat) / (1155 * 2 ^ 320))
def q11EdgeS000G029082P02AtanH2 : Rat := ((135975431532682810507371741567227986986353260959061114646883739955880274277 : Rat) / (385 * 2 ^ 240))
def q11EdgeS000G029082P02AtanH3 : Rat := ((16067280572364635673106132786484224747366901739095 : Rat) / (77 * 2 ^ 160))
def q11EdgeS000G029082P02AtanH4 : Rat := ((13290141184936314813436607 : Rat) / (99 * 2 ^ 80))
def q11EdgeS000G029082P02AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G029082P02AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G029082P02AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G029082P02AtanP1 : Rat := ((893647869400678703481 : Rat) / (1 * 2 ^ 80))
def q11EdgeS000G029082P02AtanP2 : Rat := ((798606514484372500199500487401215121517361 : Rat) / (1 * 2 ^ 160))
def q11EdgeS000G029082P02AtanP3 : Rat := ((713673010158461741420564506046343510490312154107257070912633641 : Rat) / (1 * 2 ^ 240))
def q11EdgeS000G029082P02AtanP4 : Rat := ((637772364976878263958191496519085754825422704746766275374928970643804753699024404321 : Rat) / (1 * 2 ^ 320))
def q11EdgeS000G029082P02AtanP5 : Rat := ((569943915124219299173604051303740162642781871936070475465587026286761633325228624877485679166916614141401 : Rat) / (1 * 2 ^ 400))
def q11EdgeS000G029082P02AtanP6 : Rat := ((509329165428639835964022017352552194089867044181318195624073526302606146057203861514411991489352191923903149467083902684916881 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS000G029082P02AtanH6_exact : hsum (-q11EdgeS000G029082P02AtanDown ^ 2) 6 0 = q11EdgeS000G029082P02AtanH6 := by
  have hBridge1 : q11EdgeS000G029082P02AtanDown = N3.frac (29893943691) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (29893943691 : Int) * (29893943691 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (893647869400678703481 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G029082P02AtanDown * q11EdgeS000G029082P02AtanDown) = N3.frac (893647869400678703481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G029082P02AtanDown ^ 2) = (q11EdgeS000G029082P02AtanDown * q11EdgeS000G029082P02AtanDown) := pow_two q11EdgeS000G029082P02AtanDown
  have hBridge8 : (q11EdgeS000G029082P02AtanDown ^ 2) = N3.frac (893647869400678703481) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G029082P02AtanDown ^ 2)) = N3.frac (-893647869400678703481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (893647869400678703481) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G029082P02AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS000G029082P02AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS000G029082P02AtanH5_exact : hsum (-q11EdgeS000G029082P02AtanDown ^ 2) 5 1 = q11EdgeS000G029082P02AtanH5 := by
  have hBridge1 : q11EdgeS000G029082P02AtanDown = N3.frac (29893943691) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (29893943691 : Int) * (29893943691 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (893647869400678703481 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G029082P02AtanDown * q11EdgeS000G029082P02AtanDown) = N3.frac (893647869400678703481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G029082P02AtanDown ^ 2) = (q11EdgeS000G029082P02AtanDown * q11EdgeS000G029082P02AtanDown) := pow_two q11EdgeS000G029082P02AtanDown
  have hBridge8 : (q11EdgeS000G029082P02AtanDown ^ 2) = N3.frac (893647869400678703481) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G029082P02AtanDown ^ 2)) = N3.frac (-893647869400678703481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (893647869400678703481) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G029082P02AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G029082P02AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-893647869400678703481 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS000G029082P02AtanDown ^ 2)) * q11EdgeS000G029082P02AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G029082P02AtanDown ^ 2)) * q11EdgeS000G029082P02AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G029082P02AtanDown ^ 2)) * q11EdgeS000G029082P02AtanH6)) = q11EdgeS000G029082P02AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G029082P02AtanDown ^ 2) 5 0 q11EdgeS000G029082P02AtanH6 q11EdgeS000G029082P02AtanH5 q11EdgeS000G029082P02AtanH6_exact hBridge33
private theorem root158SharedFracBridge_17bbf6663b7f8779 : q11EdgeS000G029082P02AtanH4 = N3.frac (13290141184936314813436607) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS000G029082P02AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G029082P02AtanH4_exact : hsum (-q11EdgeS000G029082P02AtanDown ^ 2) 4 2 = q11EdgeS000G029082P02AtanH4 := by
  have hBridge1 : q11EdgeS000G029082P02AtanDown = N3.frac (29893943691) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (29893943691 : Int) * (29893943691 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (893647869400678703481 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G029082P02AtanDown * q11EdgeS000G029082P02AtanDown) = N3.frac (893647869400678703481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G029082P02AtanDown ^ 2) = (q11EdgeS000G029082P02AtanDown * q11EdgeS000G029082P02AtanDown) := pow_two q11EdgeS000G029082P02AtanDown
  have hBridge8 : (q11EdgeS000G029082P02AtanDown ^ 2) = N3.frac (893647869400678703481) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G029082P02AtanDown ^ 2)) = N3.frac (-893647869400678703481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (893647869400678703481) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G029082P02AtanH4 = N3.frac (13290141184936314813436607) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_17bbf6663b7f8779
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G029082P02AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-893647869400678703481 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-893647869400678703481 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS000G029082P02AtanDown ^ 2)) * q11EdgeS000G029082P02AtanH5) = N3.frac (-893647869400678703481) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-893647869400678703481 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13290141184936314813436607 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G029082P02AtanDown ^ 2)) * q11EdgeS000G029082P02AtanH5)) = N3.frac (13290141184936314813436607) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13290141184936314813436607 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13290141184936314813436607 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G029082P02AtanDown ^ 2)) * q11EdgeS000G029082P02AtanH5)) = q11EdgeS000G029082P02AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G029082P02AtanDown ^ 2) 4 1 q11EdgeS000G029082P02AtanH5 q11EdgeS000G029082P02AtanH4 q11EdgeS000G029082P02AtanH5_exact hBridge33
private theorem root158SharedFracBridge_bde5638ef1dce734 : q11EdgeS000G029082P02AtanH3 = N3.frac (16067280572364635673106132786484224747366901739095) (((77 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS000G029082P02AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G029082P02AtanH3_exact : hsum (-q11EdgeS000G029082P02AtanDown ^ 2) 3 3 = q11EdgeS000G029082P02AtanH3 := by
  have hBridge1 : q11EdgeS000G029082P02AtanDown = N3.frac (29893943691) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (29893943691 : Int) * (29893943691 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (893647869400678703481 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G029082P02AtanDown * q11EdgeS000G029082P02AtanDown) = N3.frac (893647869400678703481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G029082P02AtanDown ^ 2) = (q11EdgeS000G029082P02AtanDown * q11EdgeS000G029082P02AtanDown) := pow_two q11EdgeS000G029082P02AtanDown
  have hBridge8 : (q11EdgeS000G029082P02AtanDown ^ 2) = N3.frac (893647869400678703481) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G029082P02AtanDown ^ 2)) = N3.frac (-893647869400678703481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (893647869400678703481) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G029082P02AtanH3 = N3.frac (16067280572364635673106132786484224747366901739095) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_bde5638ef1dce734
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G029082P02AtanH4 = N3.frac (13290141184936314813436607) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_17bbf6663b7f8779
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-893647869400678703481 : Int) * (13290141184936314813436607 : Int) * (((11 * 2 ^ 160 : Nat) : Int) : Int) = (-1319634039328061019200053342126924121193747663 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G029082P02AtanDown ^ 2)) * q11EdgeS000G029082P02AtanH4) = N3.frac (-1319634039328061019200053342126924121193747663) (((11 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 160 : Nat) : Int) + (-1319634039328061019200053342126924121193747663 : Int) * 7) * (((77 * 2 ^ 160 : Nat) : Int) : Int) = (16067280572364635673106132786484224747366901739095 : Int) * 7 * ((11 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G029082P02AtanDown ^ 2)) * q11EdgeS000G029082P02AtanH4)) = N3.frac (16067280572364635673106132786484224747366901739095) (((77 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (16067280572364635673106132786484224747366901739095 : Int) * ((77 * 2 ^ 160 : Nat) : Int) = (16067280572364635673106132786484224747366901739095 : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G029082P02AtanDown ^ 2)) * q11EdgeS000G029082P02AtanH4)) = q11EdgeS000G029082P02AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G029082P02AtanDown ^ 2) 3 2 q11EdgeS000G029082P02AtanH4 q11EdgeS000G029082P02AtanH3 q11EdgeS000G029082P02AtanH4_exact hBridge33
private theorem root158SharedFracBridge_99d024fcb27cb469 : q11EdgeS000G029082P02AtanH2 = N3.frac (135975431532682810507371741567227986986353260959061114646883739955880274277) (((385 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS000G029082P02AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G029082P02AtanH2_exact : hsum (-q11EdgeS000G029082P02AtanDown ^ 2) 2 4 = q11EdgeS000G029082P02AtanH2 := by
  have hBridge1 : q11EdgeS000G029082P02AtanDown = N3.frac (29893943691) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (29893943691 : Int) * (29893943691 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (893647869400678703481 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G029082P02AtanDown * q11EdgeS000G029082P02AtanDown) = N3.frac (893647869400678703481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G029082P02AtanDown ^ 2) = (q11EdgeS000G029082P02AtanDown * q11EdgeS000G029082P02AtanDown) := pow_two q11EdgeS000G029082P02AtanDown
  have hBridge8 : (q11EdgeS000G029082P02AtanDown ^ 2) = N3.frac (893647869400678703481) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G029082P02AtanDown ^ 2)) = N3.frac (-893647869400678703481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (893647869400678703481) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G029082P02AtanH2 = N3.frac (135975431532682810507371741567227986986353260959061114646883739955880274277) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_99d024fcb27cb469
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G029082P02AtanH3 = N3.frac (16067280572364635673106132786484224747366901739095) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_bde5638ef1dce734
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-893647869400678703481 : Int) * (16067280572364635673106132786484224747366901739095 : Int) * (((77 * 2 ^ 240 : Nat) : Int) : Int) = (-14358491050556574108433197995347746472599820072309025695987508730289695 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G029082P02AtanDown ^ 2)) * q11EdgeS000G029082P02AtanH3) = N3.frac (-14358491050556574108433197995347746472599820072309025695987508730289695) (((77 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 240 : Nat) : Int) + (-14358491050556574108433197995347746472599820072309025695987508730289695 : Int) * 5) * (((385 * 2 ^ 240 : Nat) : Int) : Int) = (135975431532682810507371741567227986986353260959061114646883739955880274277 : Int) * 5 * ((77 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G029082P02AtanDown ^ 2)) * q11EdgeS000G029082P02AtanH3)) = N3.frac (135975431532682810507371741567227986986353260959061114646883739955880274277) (((385 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (135975431532682810507371741567227986986353260959061114646883739955880274277 : Int) * ((385 * 2 ^ 240 : Nat) : Int) = (135975431532682810507371741567227986986353260959061114646883739955880274277 : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G029082P02AtanDown ^ 2)) * q11EdgeS000G029082P02AtanH3)) = q11EdgeS000G029082P02AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G029082P02AtanDown ^ 2) 2 3 q11EdgeS000G029082P02AtanH3 q11EdgeS000G029082P02AtanH2 q11EdgeS000G029082P02AtanH3_exact hBridge33
private theorem root158SharedFracBridge_769e59df490ec797 : q11EdgeS000G029082P02AtanH1 = N3.frac (821990466365510322150859471678775321350006536421625030150452162800340358513978894668383290366607049) (((1155 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS000G029082P02AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G029082P02AtanH1_exact : hsum (-q11EdgeS000G029082P02AtanDown ^ 2) 1 5 = q11EdgeS000G029082P02AtanH1 := by
  have hBridge1 : q11EdgeS000G029082P02AtanDown = N3.frac (29893943691) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (29893943691 : Int) * (29893943691 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (893647869400678703481 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G029082P02AtanDown * q11EdgeS000G029082P02AtanDown) = N3.frac (893647869400678703481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G029082P02AtanDown ^ 2) = (q11EdgeS000G029082P02AtanDown * q11EdgeS000G029082P02AtanDown) := pow_two q11EdgeS000G029082P02AtanDown
  have hBridge8 : (q11EdgeS000G029082P02AtanDown ^ 2) = N3.frac (893647869400678703481) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G029082P02AtanDown ^ 2)) = N3.frac (-893647869400678703481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (893647869400678703481) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G029082P02AtanH1 = N3.frac (821990466365510322150859471678775321350006536421625030150452162800340358513978894668383290366607049) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_769e59df490ec797
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G029082P02AtanH2 = N3.frac (135975431532682810507371741567227986986353260959061114646883739955880274277) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_99d024fcb27cb469
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-893647869400678703481 : Int) * (135975431532682810507371741567227986986353260959061114646883739955880274277 : Int) * (((385 * 2 ^ 320 : Nat) : Int) : Int) = (-121514154680019857074628398834080924011568228562095426386285403738078637189239030152371034658237 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G029082P02AtanDown ^ 2)) * q11EdgeS000G029082P02AtanH2) = N3.frac (-121514154680019857074628398834080924011568228562095426386285403738078637189239030152371034658237) (((385 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 320 : Nat) : Int) + (-121514154680019857074628398834080924011568228562095426386285403738078637189239030152371034658237 : Int) * 3) * (((1155 * 2 ^ 320 : Nat) : Int) : Int) = (821990466365510322150859471678775321350006536421625030150452162800340358513978894668383290366607049 : Int) * 3 * ((385 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G029082P02AtanDown ^ 2)) * q11EdgeS000G029082P02AtanH2)) = N3.frac (821990466365510322150859471678775321350006536421625030150452162800340358513978894668383290366607049) (((1155 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (821990466365510322150859471678775321350006536421625030150452162800340358513978894668383290366607049 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) = (821990466365510322150859471678775321350006536421625030150452162800340358513978894668383290366607049 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G029082P02AtanDown ^ 2)) * q11EdgeS000G029082P02AtanH2)) = q11EdgeS000G029082P02AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G029082P02AtanDown ^ 2) 1 4 q11EdgeS000G029082P02AtanH2 q11EdgeS000G029082P02AtanH1 q11EdgeS000G029082P02AtanH2_exact hBridge33
private theorem root158SharedFracBridge_92b94ec50c7f77f3 : q11EdgeS000G029082P02AtanH0 = N3.frac (993921346387148070834587316461986727474651295613026493822692084119174405829544704612731369022039181136714159392651013137237) (((385 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS000G029082P02AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G029082P02AtanH0_exact : hsum (-q11EdgeS000G029082P02AtanDown ^ 2) 0 6 = q11EdgeS000G029082P02AtanH0 := by
  have hBridge1 : q11EdgeS000G029082P02AtanDown = N3.frac (29893943691) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (29893943691 : Int) * (29893943691 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (893647869400678703481 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G029082P02AtanDown * q11EdgeS000G029082P02AtanDown) = N3.frac (893647869400678703481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G029082P02AtanDown ^ 2) = (q11EdgeS000G029082P02AtanDown * q11EdgeS000G029082P02AtanDown) := pow_two q11EdgeS000G029082P02AtanDown
  have hBridge8 : (q11EdgeS000G029082P02AtanDown ^ 2) = N3.frac (893647869400678703481) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G029082P02AtanDown ^ 2)) = N3.frac (-893647869400678703481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (893647869400678703481) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G029082P02AtanH0 = N3.frac (993921346387148070834587316461986727474651295613026493822692084119174405829544704612731369022039181136714159392651013137237) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_92b94ec50c7f77f3
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G029082P02AtanH1 = N3.frac (821990466365510322150859471678775321350006536421625030150452162800340358513978894668383290366607049) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_769e59df490ec797
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-893647869400678703481 : Int) * (821990466365510322150859471678775321350006536421625030150452162800340358513978894668383290366607049 : Int) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (-244856676311736182941564759172844142285434626224558617111768148974928646939155319682091990813883966108561816856771812523 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G029082P02AtanDown ^ 2)) * q11EdgeS000G029082P02AtanH1) = N3.frac (-244856676311736182941564759172844142285434626224558617111768148974928646939155319682091990813883966108561816856771812523) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 400 : Nat) : Int) + (-244856676311736182941564759172844142285434626224558617111768148974928646939155319682091990813883966108561816856771812523 : Int) * 1) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (993921346387148070834587316461986727474651295613026493822692084119174405829544704612731369022039181136714159392651013137237 : Int) * 1 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G029082P02AtanDown ^ 2)) * q11EdgeS000G029082P02AtanH1)) = N3.frac (993921346387148070834587316461986727474651295613026493822692084119174405829544704612731369022039181136714159392651013137237) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (993921346387148070834587316461986727474651295613026493822692084119174405829544704612731369022039181136714159392651013137237 : Int) * ((385 * 2 ^ 400 : Nat) : Int) = (993921346387148070834587316461986727474651295613026493822692084119174405829544704612731369022039181136714159392651013137237 : Int) * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G029082P02AtanDown ^ 2)) * q11EdgeS000G029082P02AtanH1)) = q11EdgeS000G029082P02AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G029082P02AtanDown ^ 2) 0 5 q11EdgeS000G029082P02AtanH1 q11EdgeS000G029082P02AtanH0 q11EdgeS000G029082P02AtanH1_exact hBridge33
theorem q11EdgeS000G029082P02AtanP0_exact : (q11EdgeS000G029082P02AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS000G029082P02AtanP0 := by
  have hBridge1 : q11EdgeS000G029082P02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G029082P02AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_1f3930d9034ab886 : q11EdgeS000G029082P02AtanP1 = N3.frac (893647869400678703481) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS000G029082P02AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G029082P02AtanP1_exact : (q11EdgeS000G029082P02AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS000G029082P02AtanP1 := by
  have hBridge1 : q11EdgeS000G029082P02AtanP1 = N3.frac (893647869400678703481) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_1f3930d9034ab886
  have hBridge2 : q11EdgeS000G029082P02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G029082P02AtanDown = N3.frac (29893943691) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (29893943691 : Int) * (29893943691 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (893647869400678703481 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G029082P02AtanDown * q11EdgeS000G029082P02AtanDown) = N3.frac (893647869400678703481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G029082P02AtanDown ^ 2) = (q11EdgeS000G029082P02AtanDown * q11EdgeS000G029082P02AtanDown) := pow_two q11EdgeS000G029082P02AtanDown
  have hBridge10 : (q11EdgeS000G029082P02AtanDown ^ 2) = N3.frac (893647869400678703481) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (893647869400678703481 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (893647869400678703481 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G029082P02AtanP0 * (q11EdgeS000G029082P02AtanDown ^ 2)) = N3.frac (893647869400678703481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (893647869400678703481 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (893647869400678703481 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G029082P02AtanP0 * (q11EdgeS000G029082P02AtanDown ^ 2)) = q11EdgeS000G029082P02AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G029082P02AtanDown ^ 2) 0 q11EdgeS000G029082P02AtanP0 q11EdgeS000G029082P02AtanP1 q11EdgeS000G029082P02AtanP0_exact hBridge19
private theorem root158SharedFracBridge_c0e684a58f891a53 : q11EdgeS000G029082P02AtanP2 = N3.frac (798606514484372500199500487401215121517361) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS000G029082P02AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G029082P02AtanP2_exact : (q11EdgeS000G029082P02AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS000G029082P02AtanP2 := by
  have hBridge1 : q11EdgeS000G029082P02AtanP2 = N3.frac (798606514484372500199500487401215121517361) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_c0e684a58f891a53
  have hBridge2 : q11EdgeS000G029082P02AtanP1 = N3.frac (893647869400678703481) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_1f3930d9034ab886
  have hBridge3 : q11EdgeS000G029082P02AtanDown = N3.frac (29893943691) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (29893943691 : Int) * (29893943691 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (893647869400678703481 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G029082P02AtanDown * q11EdgeS000G029082P02AtanDown) = N3.frac (893647869400678703481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G029082P02AtanDown ^ 2) = (q11EdgeS000G029082P02AtanDown * q11EdgeS000G029082P02AtanDown) := pow_two q11EdgeS000G029082P02AtanDown
  have hBridge10 : (q11EdgeS000G029082P02AtanDown ^ 2) = N3.frac (893647869400678703481) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (893647869400678703481 : Int) * (893647869400678703481 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (798606514484372500199500487401215121517361 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G029082P02AtanP1 * (q11EdgeS000G029082P02AtanDown ^ 2)) = N3.frac (798606514484372500199500487401215121517361) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (798606514484372500199500487401215121517361 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (798606514484372500199500487401215121517361 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G029082P02AtanP1 * (q11EdgeS000G029082P02AtanDown ^ 2)) = q11EdgeS000G029082P02AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G029082P02AtanDown ^ 2) 1 q11EdgeS000G029082P02AtanP1 q11EdgeS000G029082P02AtanP2 q11EdgeS000G029082P02AtanP1_exact hBridge19
private theorem root158SharedFracBridge_be4dede6fa32f62c : q11EdgeS000G029082P02AtanP3 = N3.frac (713673010158461741420564506046343510490312154107257070912633641) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS000G029082P02AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G029082P02AtanP3_exact : (q11EdgeS000G029082P02AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS000G029082P02AtanP3 := by
  have hBridge1 : q11EdgeS000G029082P02AtanP3 = N3.frac (713673010158461741420564506046343510490312154107257070912633641) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_be4dede6fa32f62c
  have hBridge2 : q11EdgeS000G029082P02AtanP2 = N3.frac (798606514484372500199500487401215121517361) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_c0e684a58f891a53
  have hBridge3 : q11EdgeS000G029082P02AtanDown = N3.frac (29893943691) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (29893943691 : Int) * (29893943691 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (893647869400678703481 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G029082P02AtanDown * q11EdgeS000G029082P02AtanDown) = N3.frac (893647869400678703481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G029082P02AtanDown ^ 2) = (q11EdgeS000G029082P02AtanDown * q11EdgeS000G029082P02AtanDown) := pow_two q11EdgeS000G029082P02AtanDown
  have hBridge10 : (q11EdgeS000G029082P02AtanDown ^ 2) = N3.frac (893647869400678703481) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (798606514484372500199500487401215121517361 : Int) * (893647869400678703481 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (713673010158461741420564506046343510490312154107257070912633641 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G029082P02AtanP2 * (q11EdgeS000G029082P02AtanDown ^ 2)) = N3.frac (713673010158461741420564506046343510490312154107257070912633641) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (713673010158461741420564506046343510490312154107257070912633641 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (713673010158461741420564506046343510490312154107257070912633641 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G029082P02AtanP2 * (q11EdgeS000G029082P02AtanDown ^ 2)) = q11EdgeS000G029082P02AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G029082P02AtanDown ^ 2) 2 q11EdgeS000G029082P02AtanP2 q11EdgeS000G029082P02AtanP3 q11EdgeS000G029082P02AtanP2_exact hBridge19
private theorem root158SharedFracBridge_32e8cc7d4c721b2c : q11EdgeS000G029082P02AtanP4 = N3.frac (637772364976878263958191496519085754825422704746766275374928970643804753699024404321) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS000G029082P02AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G029082P02AtanP4_exact : (q11EdgeS000G029082P02AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS000G029082P02AtanP4 := by
  have hBridge1 : q11EdgeS000G029082P02AtanP4 = N3.frac (637772364976878263958191496519085754825422704746766275374928970643804753699024404321) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_32e8cc7d4c721b2c
  have hBridge2 : q11EdgeS000G029082P02AtanP3 = N3.frac (713673010158461741420564506046343510490312154107257070912633641) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_be4dede6fa32f62c
  have hBridge3 : q11EdgeS000G029082P02AtanDown = N3.frac (29893943691) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (29893943691 : Int) * (29893943691 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (893647869400678703481 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G029082P02AtanDown * q11EdgeS000G029082P02AtanDown) = N3.frac (893647869400678703481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G029082P02AtanDown ^ 2) = (q11EdgeS000G029082P02AtanDown * q11EdgeS000G029082P02AtanDown) := pow_two q11EdgeS000G029082P02AtanDown
  have hBridge10 : (q11EdgeS000G029082P02AtanDown ^ 2) = N3.frac (893647869400678703481) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (713673010158461741420564506046343510490312154107257070912633641 : Int) * (893647869400678703481 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (637772364976878263958191496519085754825422704746766275374928970643804753699024404321 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G029082P02AtanP3 * (q11EdgeS000G029082P02AtanDown ^ 2)) = N3.frac (637772364976878263958191496519085754825422704746766275374928970643804753699024404321) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (637772364976878263958191496519085754825422704746766275374928970643804753699024404321 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (637772364976878263958191496519085754825422704746766275374928970643804753699024404321 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G029082P02AtanP3 * (q11EdgeS000G029082P02AtanDown ^ 2)) = q11EdgeS000G029082P02AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G029082P02AtanDown ^ 2) 3 q11EdgeS000G029082P02AtanP3 q11EdgeS000G029082P02AtanP4 q11EdgeS000G029082P02AtanP3_exact hBridge19
private theorem root158SharedFracBridge_7c779401e41f377a : q11EdgeS000G029082P02AtanP5 = N3.frac (569943915124219299173604051303740162642781871936070475465587026286761633325228624877485679166916614141401) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS000G029082P02AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G029082P02AtanP5_exact : (q11EdgeS000G029082P02AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS000G029082P02AtanP5 := by
  have hBridge1 : q11EdgeS000G029082P02AtanP5 = N3.frac (569943915124219299173604051303740162642781871936070475465587026286761633325228624877485679166916614141401) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_7c779401e41f377a
  have hBridge2 : q11EdgeS000G029082P02AtanP4 = N3.frac (637772364976878263958191496519085754825422704746766275374928970643804753699024404321) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_32e8cc7d4c721b2c
  have hBridge3 : q11EdgeS000G029082P02AtanDown = N3.frac (29893943691) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (29893943691 : Int) * (29893943691 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (893647869400678703481 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G029082P02AtanDown * q11EdgeS000G029082P02AtanDown) = N3.frac (893647869400678703481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G029082P02AtanDown ^ 2) = (q11EdgeS000G029082P02AtanDown * q11EdgeS000G029082P02AtanDown) := pow_two q11EdgeS000G029082P02AtanDown
  have hBridge10 : (q11EdgeS000G029082P02AtanDown ^ 2) = N3.frac (893647869400678703481) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (637772364976878263958191496519085754825422704746766275374928970643804753699024404321 : Int) * (893647869400678703481 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (569943915124219299173604051303740162642781871936070475465587026286761633325228624877485679166916614141401 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G029082P02AtanP4 * (q11EdgeS000G029082P02AtanDown ^ 2)) = N3.frac (569943915124219299173604051303740162642781871936070475465587026286761633325228624877485679166916614141401) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (569943915124219299173604051303740162642781871936070475465587026286761633325228624877485679166916614141401 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (569943915124219299173604051303740162642781871936070475465587026286761633325228624877485679166916614141401 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G029082P02AtanP4 * (q11EdgeS000G029082P02AtanDown ^ 2)) = q11EdgeS000G029082P02AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G029082P02AtanDown ^ 2) 4 q11EdgeS000G029082P02AtanP4 q11EdgeS000G029082P02AtanP5 q11EdgeS000G029082P02AtanP4_exact hBridge19
private theorem root158SharedFracBridge_faa711868df5075e : q11EdgeS000G029082P02AtanP6 = N3.frac (509329165428639835964022017352552194089867044181318195624073526302606146057203861514411991489352191923903149467083902684916881) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS000G029082P02AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G029082P02AtanP6_exact : (q11EdgeS000G029082P02AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS000G029082P02AtanP6 := by
  have hBridge1 : q11EdgeS000G029082P02AtanP6 = N3.frac (509329165428639835964022017352552194089867044181318195624073526302606146057203861514411991489352191923903149467083902684916881) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_faa711868df5075e
  have hBridge2 : q11EdgeS000G029082P02AtanP5 = N3.frac (569943915124219299173604051303740162642781871936070475465587026286761633325228624877485679166916614141401) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_7c779401e41f377a
  have hBridge3 : q11EdgeS000G029082P02AtanDown = N3.frac (29893943691) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (29893943691 : Int) * (29893943691 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (893647869400678703481 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G029082P02AtanDown * q11EdgeS000G029082P02AtanDown) = N3.frac (893647869400678703481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G029082P02AtanDown ^ 2) = (q11EdgeS000G029082P02AtanDown * q11EdgeS000G029082P02AtanDown) := pow_two q11EdgeS000G029082P02AtanDown
  have hBridge10 : (q11EdgeS000G029082P02AtanDown ^ 2) = N3.frac (893647869400678703481) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (569943915124219299173604051303740162642781871936070475465587026286761633325228624877485679166916614141401 : Int) * (893647869400678703481 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (509329165428639835964022017352552194089867044181318195624073526302606146057203861514411991489352191923903149467083902684916881 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G029082P02AtanP5 * (q11EdgeS000G029082P02AtanDown ^ 2)) = N3.frac (509329165428639835964022017352552194089867044181318195624073526302606146057203861514411991489352191923903149467083902684916881) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (509329165428639835964022017352552194089867044181318195624073526302606146057203861514411991489352191923903149467083902684916881 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (509329165428639835964022017352552194089867044181318195624073526302606146057203861514411991489352191923903149467083902684916881 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G029082P02AtanP5 * (q11EdgeS000G029082P02AtanDown ^ 2)) = q11EdgeS000G029082P02AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G029082P02AtanDown ^ 2) 5 q11EdgeS000G029082P02AtanP5 q11EdgeS000G029082P02AtanP6 q11EdgeS000G029082P02AtanP5_exact hBridge19
def q11EdgeS000G029082P02AtanSeries : QI := ⟨((466958446615650482998316116895690743996613617913254331079316403941661134189352368254098085052945386453110160898793798895042893097169766596280361787842872837061 : Rat) / (5005 * 2 ^ 520)), ((466958446631274834504371568205216631145699937457764558326005545629284574979564981788378126960371640402728025639538289236914784239233537105078479951635452951611 : Rat) / (5005 * 2 ^ 520))⟩
def q11EdgeS000G029082P02AtanShifted : QI := ⟨((466958446615650482998316116895690743996613617913254331079316403941661134189352368254098085052945386453110160898793798895042893097169766596280361787842872837061 : Rat) / (5005 * 2 ^ 520)), ((466958446631274834504371568205216631145699937457764558326005545629284574979564981788378126960371640402728025639538289236914784239233537105078479951635452951611 : Rat) / (5005 * 2 ^ 520))⟩
def q11EdgeS000G029082P02AtanPositive : QI := ⟨((505790651751498045980440799724746133684414905942058472524650028014855068791384574815457265132289941641702406489519338523251792145084674798732940098439878591193070797243218673 : Rat) / (95462799072265625 * 2 ^ 520)), ((505790651751796056836915699627698521326470366934738376697123419564550399405956352875747394812726827958036203796429299088075425553408910233169501817163920236629449896688420111 : Rat) / (95462799072265625 * 2 ^ 520))⟩
def q11EdgeS000G029082P02AtanValue : QI := ⟨((848611122585 : Rat) / 549755813888), ((424305561293 : Rat) / 274877906944)⟩
private theorem root158SharedFracBridge_9421df132c9bd3ef : q11EdgeS000G029082P02AtanSeries.lo = N3.frac (466958446615650482998316116895690743996613617913254331079316403941661134189352368254098085052945386453110160898793798895042893097169766596280361787842872837061) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G029082P02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_2bbd8894f5f5b8a1 : q11EdgeS000G029082P02AtanSeries.hi = N3.frac (466958446631274834504371568205216631145699937457764558326005545629284574979564981788378126960371640402728025639538289236914784239233537105078479951635452951611) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G029082P02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G029082P02AtanSeries_exact : atser q11EdgeS000G029082P02AtanRatio = q11EdgeS000G029082P02AtanSeries := by
  refine q11Atser082_exact q11EdgeS000G029082P02AtanRatio q11EdgeS000G029082P02AtanDown q11EdgeS000G029082P02AtanUp q11EdgeS000G029082P02AtanH0 q11EdgeS000G029082P02AtanP6 q11EdgeS000G029082P02AtanSeries
    q11EdgeS000G029082P02AtanDown_exact q11EdgeS000G029082P02AtanUp_exact q11EdgeS000G029082P02AtanH0_exact q11EdgeS000G029082P02AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G029082P02AtanDown = N3.frac (29893943691) (1099511627776) := rfl
  have hBridge5 : q11EdgeS000G029082P02AtanUp = N3.frac (7473485923) (274877906944) := rfl
  have hBridge6 : q11EdgeS000G029082P02AtanH0 = N3.frac (993921346387148070834587316461986727474651295613026493822692084119174405829544704612731369022039181136714159392651013137237) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_92b94ec50c7f77f3
  have hBridge7 : q11EdgeS000G029082P02AtanP6 = N3.frac (509329165428639835964022017352552194089867044181318195624073526302606146057203861514411991489352191923903149467083902684916881) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_faa711868df5075e
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (29893943691 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 29893943691 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS000G029082P02AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (29893943691 : Int) * (993921346387148070834587316461986727474651295613026493822692084119174405829544704612731369022039181136714159392651013137237 : Int) * (((385 * 2 ^ 440 : Nat) : Int) : Int) = (29712228762180310715608432613537428573116588460916009332426716500690035021276791543860219507254181018896682453646308145938664133321767 : Int) * 1099511627776 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS000G029082P02AtanDown * q11EdgeS000G029082P02AtanH0) = N3.frac (29712228762180310715608432613537428573116588460916009332426716500690035021276791543860219507254181018896682453646308145938664133321767) (((385 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (29893943691 : Int) * (509329165428639835964022017352552194089867044181318195624073526302606146057203861514411991489352191923903149467083902684916881 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (15225857391507783135027950888621420185260988412432935334139776599333915556784573901019594058557865651440585707106562844835428955629347771 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS000G029082P02AtanDown * q11EdgeS000G029082P02AtanP6) = N3.frac (15225857391507783135027950888621420185260988412432935334139776599333915556784573901019594058557865651440585707106562844835428955629347771) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (15225857391507783135027950888621420185260988412432935334139776599333915556784573901019594058557865651440585707106562844835428955629347771 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (15225857391507783135027950888621420185260988412432935334139776599333915556784573901019594058557865651440585707106562844835428955629347771 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS000G029082P02AtanDown * q11EdgeS000G029082P02AtanP6) / (13 : Rat)) = N3.frac (15225857391507783135027950888621420185260988412432935334139776599333915556784573901019594058557865651440585707106562844835428955629347771) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : ((29712228762180310715608432613537428573116588460916009332426716500690035021276791543860219507254181018896682453646308145938664133321767 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (15225857391507783135027950888621420185260988412432935334139776599333915556784573901019594058557865651440585707106562844835428955629347771 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (466958446615650482998316116895690743996613617913254331079316403941661134189352368254098085052945386453110160898793798895042893097169766596280361787842872837061 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS000G029082P02AtanDown * q11EdgeS000G029082P02AtanH0) - ((q11EdgeS000G029082P02AtanDown * q11EdgeS000G029082P02AtanP6) / (13 : Rat))) = N3.frac (466958446615650482998316116895690743996613617913254331079316403941661134189352368254098085052945386453110160898793798895042893097169766596280361787842872837061) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt37 : ((29712228762180310715608432613537428573116588460916009332426716500690035021276791543860219507254181018896682453646308145938664133321767 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (15225857391507783135027950888621420185260988412432935334139776599333915556784573901019594058557865651440585707106562844835428955629347771 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (466958446615650483010040027087151737010585140097492824621967365019234494396639996235585200031669508356895248323883355446652144091641819986803642083677470620731 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS000G029082P02AtanDown * q11EdgeS000G029082P02AtanH0) + ((q11EdgeS000G029082P02AtanDown * q11EdgeS000G029082P02AtanP6) / (13 : Rat))) = N3.frac (466958446615650483010040027087151737010585140097492824621967365019234494396639996235585200031669508356895248323883355446652144091641819986803642083677470620731) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((7473485923 : Int) * 1099511627776 - (29893943691 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS000G029082P02AtanUp - q11EdgeS000G029082P02AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt47 : ((466958446615650483010040027087151737010585140097492824621967365019234494396639996235585200031669508356895248323883355446652144091641819986803642083677470620731 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 520 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (466958446631274834504371568205216631145699937457764558326005545629284574979564981788378126960371640402728025639538289236914784239233537105078479951635452951611 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS000G029082P02AtanDown * q11EdgeS000G029082P02AtanH0) + ((q11EdgeS000G029082P02AtanDown * q11EdgeS000G029082P02AtanP6) / (13 : Rat))) + (q11EdgeS000G029082P02AtanUp - q11EdgeS000G029082P02AtanDown)) = N3.frac (466958446631274834504371568205216631145699937457764558326005545629284574979564981788378126960371640402728025639538289236914784239233537105078479951635452951611) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS000G029082P02AtanSeries.lo = N3.frac (466958446615650482998316116895690743996613617913254331079316403941661134189352368254098085052945386453110160898793798895042893097169766596280361787842872837061) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_9421df132c9bd3ef
  have hBridge52 : q11EdgeS000G029082P02AtanSeries.hi = N3.frac (466958446631274834504371568205216631145699937457764558326005545629284574979564981788378126960371640402728025639538289236914784239233537105078479951635452951611) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2bbd8894f5f5b8a1
  have hInt53 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt54 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (466958446615650482998316116895690743996613617913254331079316403941661134189352368254098085052945386453110160898793798895042893097169766596280361787842872837061 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (466958446615650482998316116895690743996613617913254331079316403941661134189352368254098085052945386453110160898793798895042893097169766596280361787842872837061 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS000G029082P02AtanDown * q11EdgeS000G029082P02AtanH0) - ((q11EdgeS000G029082P02AtanDown * q11EdgeS000G029082P02AtanP6) / (13 : Rat))) = q11EdgeS000G029082P02AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt58 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (466958446631274834504371568205216631145699937457764558326005545629284574979564981788378126960371640402728025639538289236914784239233537105078479951635452951611 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (466958446631274834504371568205216631145699937457764558326005545629284574979564981788378126960371640402728025639538289236914784239233537105078479951635452951611 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS000G029082P02AtanDown * q11EdgeS000G029082P02AtanH0) + ((q11EdgeS000G029082P02AtanDown * q11EdgeS000G029082P02AtanP6) / (13 : Rat))) + (q11EdgeS000G029082P02AtanUp - q11EdgeS000G029082P02AtanDown)) = q11EdgeS000G029082P02AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_06af7d12b3e15497 : q11EdgeS000G029082P02AtanShifted.lo = N3.frac (466958446615650482998316116895690743996613617913254331079316403941661134189352368254098085052945386453110160898793798895042893097169766596280361787842872837061) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G029082P02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_d88a6932bc5788df : q11EdgeS000G029082P02AtanShifted.hi = N3.frac (466958446631274834504371568205216631145699937457764558326005545629284574979564981788378126960371640402728025639538289236914784239233537105078479951635452951611) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G029082P02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G029082P02AtanShifted_exact : atanS q11EdgeS000G029082P02AtanReduced = q11EdgeS000G029082P02AtanShifted := by
  refine q11AtanS082_exact q11EdgeS000G029082P02AtanReduced q11EdgeS000G029082P02AtanRatio q11EdgeS000G029082P02AtanIndex q11EdgeS000G029082P02AtanSeries q11EdgeS000G029082P02AtanShifted
    q11EdgeS000G029082P02AtanIndex_exact q11EdgeS000G029082P02AtanRatio_exact q11EdgeS000G029082P02AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G029082P02AtanSeries.lo = N3.frac (466958446615650482998316116895690743996613617913254331079316403941661134189352368254098085052945386453110160898793798895042893097169766596280361787842872837061) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_9421df132c9bd3ef
  have hBridge5 : q11EdgeS000G029082P02AtanSeries.hi = N3.frac (466958446631274834504371568205216631145699937457764558326005545629284574979564981788378126960371640402728025639538289236914784239233537105078479951635452951611) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2bbd8894f5f5b8a1
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt8 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt9 : ((0 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (466958446615650482998316116895690743996613617913254331079316403941661134189352368254098085052945386453110160898793798895042893097169766596280361787842872837061 : Int) * 1) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (466958446615650482998316116895690743996613617913254331079316403941661134189352368254098085052945386453110160898793798895042893097169766596280361787842872837061 : Int) * 1 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS000G029082P02AtanSeries.lo) = N3.frac (466958446615650482998316116895690743996613617913254331079316403941661134189352368254098085052945386453110160898793798895042893097169766596280361787842872837061) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt13 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt14 : ((0 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (466958446631274834504371568205216631145699937457764558326005545629284574979564981788378126960371640402728025639538289236914784239233537105078479951635452951611 : Int) * 1) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (466958446631274834504371568205216631145699937457764558326005545629284574979564981788378126960371640402728025639538289236914784239233537105078479951635452951611 : Int) * 1 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS000G029082P02AtanSeries.hi) = N3.frac (466958446631274834504371568205216631145699937457764558326005545629284574979564981788378126960371640402728025639538289236914784239233537105078479951635452951611) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS000G029082P02AtanShifted.lo = N3.frac (466958446615650482998316116895690743996613617913254331079316403941661134189352368254098085052945386453110160898793798895042893097169766596280361787842872837061) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_06af7d12b3e15497
  have hBridge17 : q11EdgeS000G029082P02AtanShifted.hi = N3.frac (466958446631274834504371568205216631145699937457764558326005545629284574979564981788378126960371640402728025639538289236914784239233537105078479951635452951611) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d88a6932bc5788df
  have hInt18 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt19 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt20 : (466958446615650482998316116895690743996613617913254331079316403941661134189352368254098085052945386453110160898793798895042893097169766596280361787842872837061 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (466958446615650482998316116895690743996613617913254331079316403941661134189352368254098085052945386453110160898793798895042893097169766596280361787842872837061 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS000G029082P02AtanSeries.lo) = q11EdgeS000G029082P02AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt23 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt24 : (466958446631274834504371568205216631145699937457764558326005545629284574979564981788378126960371640402728025639538289236914784239233537105078479951635452951611 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (466958446631274834504371568205216631145699937457764558326005545629284574979564981788378126960371640402728025639538289236914784239233537105078479951635452951611 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS000G029082P02AtanSeries.hi) = q11EdgeS000G029082P02AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS000G029082P02AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_9163d916579c74a3 : q11EdgeS000G029082P02AtanPositive.lo = N3.frac (505790651751498045980440799724746133684414905942058472524650028014855068791384574815457265132289941641702406489519338523251792145084674798732940098439878591193070797243218673) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G029082P02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_0ed853e556b779a2 : q11EdgeS000G029082P02AtanPositive.hi = N3.frac (505790651751796056836915699627698521326470366934738376697123419564550399405956352875747394812726827958036203796429299088075425553408910233169501817163920236629449896688420111) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G029082P02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G029082P02AtanPositive_exact : atanP q11EdgeS000G029082P02AtanMagnitude = q11EdgeS000G029082P02AtanPositive := by
  refine q11AtanP082_exact q11EdgeS000G029082P02AtanMagnitude q11EdgeS000G029082P02AtanReduced q11EdgeS000G029082P02AtanShifted q11EdgeS000G029082P02AtanPositive
    q11EdgeS000G029082P02AtanReduced_exact q11EdgeS000G029082P02AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G029082P02AtanMagnitude = N3.frac (9530335096333999170509) (259114404550000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (259114404550000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 259114404549999999999 rfl
  have hInt7 : (1 : Int) * 259114404550000000000 < (9530335096333999170509 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9271220691783999170508 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS000G029082P02AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS000G029082P02AtanShifted.lo = N3.frac (466958446615650482998316116895690743996613617913254331079316403941661134189352368254098085052945386453110160898793798895042893097169766596280361787842872837061) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_06af7d12b3e15497
  have hBridge24 : q11EdgeS000G029082P02AtanShifted.hi = N3.frac (466958446631274834504371568205216631145699937457764558326005545629284574979564981788378126960371640402728025639538289236914784239233537105078479951635452951611) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d88a6932bc5788df
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt33 : ((157079632679489661923 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) - (466958446631274834504371568205216631145699937457764558326005545629284574979564981788378126960371640402728025639538289236914784239233537105078479951635452951611 : Int) * 100000000000000000000) * (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) = (505790651751498045980440799724746133684414905942058472524650028014855068791384574815457265132289941641702406489519338523251792145084674798732940098439878591193070797243218673 : Int) * 100000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G029082P02AtanShifted.hi) = N3.frac (505790651751498045980440799724746133684414905942058472524650028014855068791384574815457265132289941641702406489519338523251792145084674798732940098439878591193070797243218673) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt42 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt43 : ((314159265358979323847 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) - (466958446615650482998316116895690743996613617913254331079316403941661134189352368254098085052945386453110160898793798895042893097169766596280361787842872837061 : Int) * 200000000000000000000) * (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) = (505790651751796056836915699627698521326470366934738376697123419564550399405956352875747394812726827958036203796429299088075425553408910233169501817163920236629449896688420111 : Int) * 200000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G029082P02AtanShifted.lo) = N3.frac (505790651751796056836915699627698521326470366934738376697123419564550399405956352875747394812726827958036203796429299088075425553408910233169501817163920236629449896688420111) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS000G029082P02AtanPositive.lo = N3.frac (505790651751498045980440799724746133684414905942058472524650028014855068791384574815457265132289941641702406489519338523251792145084674798732940098439878591193070797243218673) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_9163d916579c74a3
  have hBridge46 : q11EdgeS000G029082P02AtanPositive.hi = N3.frac (505790651751796056836915699627698521326470366934738376697123419564550399405956352875747394812726827958036203796429299088075425553408910233169501817163920236629449896688420111) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0ed853e556b779a2
  have hInt47 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt48 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt49 : (505790651751498045980440799724746133684414905942058472524650028014855068791384574815457265132289941641702406489519338523251792145084674798732940098439878591193070797243218673 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) = (505790651751498045980440799724746133684414905942058472524650028014855068791384574815457265132289941641702406489519338523251792145084674798732940098439878591193070797243218673 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G029082P02AtanShifted.hi) = q11EdgeS000G029082P02AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt52 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt53 : (505790651751796056836915699627698521326470366934738376697123419564550399405956352875747394812726827958036203796429299088075425553408910233169501817163920236629449896688420111 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) = (505790651751796056836915699627698521326470366934738376697123419564550399405956352875747394812726827958036203796429299088075425553408910233169501817163920236629449896688420111 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G029082P02AtanShifted.lo) = q11EdgeS000G029082P02AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS000G029082P02AtanValue_exact : atanI q11EdgeS000G029082P02AtanArgument = q11EdgeS000G029082P02AtanValue := by
  refine q11AtanI082_exact q11EdgeS000G029082P02AtanArgument q11EdgeS000G029082P02AtanMagnitude q11EdgeS000G029082P02AtanPositive q11EdgeS000G029082P02AtanValue
    q11EdgeS000G029082P02AtanMagnitude_exact q11EdgeS000G029082P02AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G029082P02AtanArgument = N3.frac (9530335096333999170509) (259114404550000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (259114404550000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 259114404549999999999 rfl
  have hInt7 : (0 : Int) * 259114404550000000000 ≤ (9530335096333999170509 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9530335096333999170509 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS000G029082P02AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G029082P02AtanPositive.lo = N3.frac (505790651751498045980440799724746133684414905942058472524650028014855068791384574815457265132289941641702406489519338523251792145084674798732940098439878591193070797243218673) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_9163d916579c74a3
  have hBridge10 : q11EdgeS000G029082P02AtanPositive.hi = N3.frac (505790651751796056836915699627698521326470366934738376697123419564550399405956352875747394812726827958036203796429299088075425553408910233169501817163920236629449896688420111) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0ed853e556b779a2
  have hInt11 : 0 < ((95462799072265625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt12 : (1697222245170 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) ≤ (505790651751498045980440799724746133684414905942058472524650028014855068791384574815457265132289941641702406489519338523251792145084674798732940098439878591193070797243218673 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 300270398494483275597603295167166172605008920638146073201047451440902885753451649144009193778831433095299733661297180247801404366295819747145229687183538168901416527748661248 rfl
  have hInt13 : (505790651751498045980440799724746133684414905942058472524650028014855068791384574815457265132289941641702406489519338523251792145084674798732940098439878591193070797243218673 : Int) * 1099511627776 < ((1697222245170 : Int)+1) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 27396001355920525590716993485276502531876948170764712226230014505520107266656273799806142462991573035504023419871582860221243013947308097492955924512999431098583472251338751 rfl
  have hBridge14 : (rdn q11EdgeS000G029082P02AtanPositive.lo) = N3.frac (1697222245170) 1099511627776 := root129_rdn_cert (1697222245170 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((95462799072265625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt16 : ((1697222245172 : Int)-1) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) < (505790651751796056836915699627698521326470366934738376697123419564550399405956352875747394812726827958036203796429299088075425553408910233169501817163920236629449896688420111 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 300270400541716575991127171056869847999677309029148282626686146388782052993548077963485434042242360448311769877329952281053727894055192665466331394853626047319828135344603135 rfl
  have hInt17 : (505790651751796056836915699627698521326470366934738376697123419564550399405956352875747394812726827958036203796429299088075425553408910233169501817163920236629449896688420111 : Int) * 1099511627776 ≤ (1697222245172 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 27395999308687225197193117595572827137208559779762502800591319557640940026559844980329902199580645682491987203838810826968919486187935179171854216842911552680171864655396864 rfl
  have hBridge18 : (rup q11EdgeS000G029082P02AtanPositive.hi) = N3.frac (1697222245172) 1099511627776 := root129_rup_cert (1697222245172 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS000G029082P02AtanValue.lo = N3.frac (848611122585) (549755813888) := rfl
  have hBridge20 : q11EdgeS000G029082P02AtanValue.hi = N3.frac (424305561293) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1697222245170 : Int) * 549755813888 = (848611122585 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS000G029082P02AtanPositive.lo) = q11EdgeS000G029082P02AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1697222245172 : Int) * 274877906944 = (424305561293 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS000G029082P02AtanPositive.hi) = q11EdgeS000G029082P02AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS000G029082P02 : EV := ⟨⟨((-655908598927 : Rat) / 1099511627776), ((-163977149731 : Rat) / 274877906944)⟩, ⟨((1418148877141 : Rat) / 2199023255552), ((177268609643 : Rat) / 274877906944)⟩, ⟨((848611122585 : Rat) / 549755813888), ((424305561293 : Rat) / 274877906944)⟩⟩
theorem q11EdgeS000G029082P02AtU_exact : edge q11EdgeS000G029082P02U q11EdgeS000G029082Y = q11EdgeS000G029082P02 := by
  refine q11Edge082_exact q11EdgeS000G029082P02U q11EdgeS000G029082Y q11EdgeS000G029082P02LogArgument q11EdgeS000G029082P02AtanArgument q11EdgeS000G029082P02LogValue q11EdgeS000G029082P02AtanValue q11EdgeS000G029082P02
    q11EdgeS000G029082P02LogArgument_exact q11EdgeS000G029082P02AtanArgument_exact q11EdgeS000G029082P02LogValue_exact q11EdgeS000G029082P02AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G029082P02U = N3.frac (9530335096333999170509) (5002560602377731205000) := rfl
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
  have hInt17 : 0 < (5002560602377731205000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5002560602377731204999 rfl
  have hInt18 : (0 : Int) * 5002560602377731205000 ≤ (9530335096333999170509 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9530335096333999170509 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS000G029082P02U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1000512120475546241 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1000512120475546240 rfl
  have hInt22 : (0 : Int) * 1000512120475546241 ≤ (51822880910000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 51822880910000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS000G029082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS000G029082P02LogValue.lo = N3.frac (1418148877141) (1099511627776) := rfl
  have hBridge25 : q11EdgeS000G029082P02LogValue.hi = N3.frac (177268609643) (137438953472) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1418148877141 : Int) * (2199023255552 : Int) = (1418148877141 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G029082P02LogValue.lo) = N3.frac (1418148877141) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (177268609643 : Int) * (274877906944 : Int) = (177268609643 : Int) * 2 * 137438953472 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G029082P02LogValue.hi) = N3.frac (177268609643) (274877906944) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS000G029082P02AtanValue.lo = N3.frac (848611122585) (549755813888) := rfl
  have hBridge37 : q11EdgeS000G029082P02AtanValue.hi = N3.frac (424305561293) (274877906944) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1418148877141 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-780874378411 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G029082P02LogValue.lo) - (1 : Rat)) = N3.frac (-780874378411) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5002560602377731205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (11000747101936852666446679900160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (9530335096333999170509 : Int) * (-780874378411 : Int) * (11000747101936852666446679900160000 : Int) = (-7441994494398349407117004977481199 : Int) * 5002560602377731205000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS000G029082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G029082P02LogValue.lo) - (1 : Rat))) = N3.frac (-7441994494398349407117004977481199) (11000747101936852666446679900160000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1000512120475546241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (4297166836694083072830734336 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (51822880910000000 : Int) * (848611122585 : Int) * (4297166836694083072830734336 : Int) = (343574008942373955877734375 : Int) * 1000512120475546241 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS000G029082Y * q11EdgeS000G029082P02AtanValue.lo) = N3.frac (343574008942373955877734375) (4297166836694083072830734336) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (11000747101936852666446679900160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (4297166836694083072830734336 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (11000747101936852666446679900160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-7441994494398349407117004977481199 : Int) * 4297166836694083072830734336 + (343574008942373955877734375 : Int) * 11000747101936852666446679900160000) * (11000747101936852666446679900160000 : Int) = (-6562445031505872080070004977481199 : Int) * 11000747101936852666446679900160000 * 4297166836694083072830734336 := rfl
  have hBridge57 : ((q11EdgeS000G029082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G029082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS000G029082Y * q11EdgeS000G029082P02AtanValue.lo)) = N3.frac (-6562445031505872080070004977481199) (11000747101936852666446679900160000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((177268609643 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (-97609297301 : Int) * 274877906944 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G029082P02LogValue.hi) - (1 : Rat)) = N3.frac (-97609297301) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5002560602377731205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (1375093387742106583305834987520000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (9530335096333999170509 : Int) * (-97609297301 : Int) * (1375093387742106583305834987520000 : Int) = (-930249311796219800228500372496209 : Int) * 5002560602377731205000 * 274877906944 := rfl
  have hBridge67 : (q11EdgeS000G029082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G029082P02LogValue.hi) - (1 : Rat))) = N3.frac (-930249311796219800228500372496209) (1375093387742106583305834987520000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1000512120475546241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (2148583418347041536415367168 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (51822880910000000 : Int) * (424305561293 : Int) * (2148583418347041536415367168 : Int) = (171787004471389411067421875 : Int) * 1000512120475546241 * 274877906944 := rfl
  have hBridge72 : (q11EdgeS000G029082Y * q11EdgeS000G029082P02AtanValue.hi) = N3.frac (171787004471389411067421875) (2148583418347041536415367168) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (1375093387742106583305834987520000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (2148583418347041536415367168 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1375093387742106583305834987520000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-930249311796219800228500372496209 : Int) * 2148583418347041536415367168 + (171787004471389411067421875 : Int) * 1375093387742106583305834987520000) * (1375093387742106583305834987520000 : Int) = (-820305628934530577145350372496209 : Int) * 1375093387742106583305834987520000 * 2148583418347041536415367168 := rfl
  have hBridge77 : ((q11EdgeS000G029082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G029082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS000G029082Y * q11EdgeS000G029082P02AtanValue.hi)) = N3.frac (-820305628934530577145350372496209) (1375093387742106583305834987520000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (11000747101936852666446679900160000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-655908598927 : Int) * 11000747101936852666446679900160000 ≤ (-6562445031505872080070004977481199 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 111665216863696042022506202136576 rfl
  have hInt80 : (-6562445031505872080070004977481199 : Int) * 1099511627776 < ((-655908598927 : Int)+1) * 11000747101936852666446679900160000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10889081885073156624424173698023423 rfl
  have hBridge81 : (rdn ((q11EdgeS000G029082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G029082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS000G029082Y * q11EdgeS000G029082P02AtanValue.lo))) = N3.frac (-655908598927) 1099511627776 := root129_rdn_cert (-655908598927 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (1375093387742106583305834987520000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-655908598924 : Int)-1) * 1375093387742106583305834987520000 < (-820305628934530577145350372496209 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1335738872620090028333362436898815 rfl
  have hInt84 : (-820305628934530577145350372496209 : Int) * 1099511627776 ≤ (-655908598924 : Int) * 1375093387742106583305834987520000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 39354515122016554972472550621184 rfl
  have hBridge85 : (rup ((q11EdgeS000G029082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G029082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS000G029082Y * q11EdgeS000G029082P02AtanValue.hi))) = N3.frac (-655908598924) 1099511627776 := root129_rup_cert (-655908598924 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS000G029082P02.g.lo = N3.frac (-655908598927) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-655908598927 : Int) * 1099511627776 = (-655908598927 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS000G029082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G029082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS000G029082Y * q11EdgeS000G029082P02AtanValue.lo))) = q11EdgeS000G029082P02.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS000G029082P02.g.hi = N3.frac (-163977149731) (274877906944) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-655908598924 : Int) * 274877906944 = (-163977149731 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS000G029082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G029082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS000G029082Y * q11EdgeS000G029082P02AtanValue.hi))) = q11EdgeS000G029082P02.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS000G029082P02.l.lo = N3.frac (1418148877141) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1418148877141 : Int) * 2199023255552 = (1418148877141 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G029082P02LogValue.lo) = q11EdgeS000G029082P02.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS000G029082P02.l.hi = N3.frac (177268609643) (274877906944) := rfl
  have hInt102 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (177268609643 : Int) * 274877906944 = (177268609643 : Int) * 274877906944 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G029082P02LogValue.hi) = q11EdgeS000G029082P02.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS000G029082P02.a.lo = N3.frac (848611122585) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (848611122585 : Int) * 549755813888 = (848611122585 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS000G029082P02AtanValue.lo = q11EdgeS000G029082P02.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS000G029082P02.a.hi = N3.frac (424305561293) (274877906944) := rfl
  have hInt112 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (424305561293 : Int) * 274877906944 = (424305561293 : Int) * 274877906944 := rfl
  have hBridge115 : q11EdgeS000G029082P02AtanValue.hi = q11EdgeS000G029082P02.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS000G029082P02_exact : edge (q11EdgeS000G029082X - pinnedEdge 2) q11EdgeS000G029082Y = q11EdgeS000G029082P02 := by
  rw [q11EdgeS000G029082P02U_exact]
  exact q11EdgeS000G029082P02AtU_exact

end Li2Lean.P0.Q11Data
end
