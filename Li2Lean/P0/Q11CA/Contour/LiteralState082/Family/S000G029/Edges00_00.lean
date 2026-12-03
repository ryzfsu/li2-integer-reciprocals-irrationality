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
def q11EdgeS000G029082P00U : Rat := ((10780975246928431971759 : Rat) / 5002560602377731205000)
def q11EdgeS000G029082P00LogArgument : Rat := ((116296567549528865787821986081612304573554081 : Rat) / 25025612580461848892700651683230752025000000)
def q11EdgeS000G029082P00AtanArgument : Rat := ((10780975246928431971759 : Rat) / 259114404550000000000)
theorem q11EdgeS000G029082P00U_exact : q11EdgeS000G029082X - pinnedEdge 0 = q11EdgeS000G029082P00U := by
  have hBridge1 : q11EdgeS000G029082X = N3.frac (12031615397522864773009) (5002560602377731205000) := rfl
  have hBridge2 : pinnedEdge 0 = N3.frac (8) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5002560602377731205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5002560602377731205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12031615397522864773009 : Int) * 32 - (8 : Int) * 5002560602377731205000) * (5002560602377731205000 : Int) = (10780975246928431971759 : Int) * 5002560602377731205000 * 32 := rfl
  have hBridge7 : (q11EdgeS000G029082X - pinnedEdge 0) = N3.frac (10780975246928431971759) (5002560602377731205000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS000G029082P00U = N3.frac (10780975246928431971759) (5002560602377731205000) := rfl
  have hInt9 : (5002560602377731205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5002560602377731205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (10780975246928431971759 : Int) * 5002560602377731205000 = (10780975246928431971759 : Int) * 5002560602377731205000 := rfl
  have hBridge12 : (q11EdgeS000G029082X - pinnedEdge 0) = q11EdgeS000G029082P00U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS000G029082P00LogArgument_exact : q11EdgeS000G029082P00U ^ 2 + q11EdgeS000G029082Y ^ 2 = q11EdgeS000G029082P00LogArgument := by
  have hBridge1 : q11EdgeS000G029082P00U = N3.frac (10780975246928431971759) (5002560602377731205000) := rfl
  have hInt2 : (5002560602377731205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5002560602377731205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (25025612580461848892700651683230752025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (10780975246928431971759 : Int) * (10780975246928431971759 : Int) * (25025612580461848892700651683230752025000000 : Int) = (116229427274883564727119486081612304573554081 : Int) * 5002560602377731205000 * 5002560602377731205000 := rfl
  have hBridge6 : (q11EdgeS000G029082P00U * q11EdgeS000G029082P00U) = N3.frac (116229427274883564727119486081612304573554081) (25025612580461848892700651683230752025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G029082P00U ^ 2) = (q11EdgeS000G029082P00U * q11EdgeS000G029082P00U) := pow_two q11EdgeS000G029082P00U
  have hBridge8 : (q11EdgeS000G029082P00U ^ 2) = N3.frac (116229427274883564727119486081612304573554081) (25025612580461848892700651683230752025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((116229427274883564727119486081612304573554081 : Int) * 1001024503218473955708026067329230081 + (2685610985812042428100000000000000 : Int) * 25025612580461848892700651683230752025000000) * (25025612580461848892700651683230752025000000 : Int) = (116296567549528865787821986081612304573554081 : Int) * 25025612580461848892700651683230752025000000 * 1001024503218473955708026067329230081 := rfl
  have hBridge21 : ((q11EdgeS000G029082P00U ^ 2) + (q11EdgeS000G029082Y ^ 2)) = N3.frac (116296567549528865787821986081612304573554081) (25025612580461848892700651683230752025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS000G029082P00LogArgument = N3.frac (116296567549528865787821986081612304573554081) (25025612580461848892700651683230752025000000) := rfl
  have hInt23 : (25025612580461848892700651683230752025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (25025612580461848892700651683230752025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (116296567549528865787821986081612304573554081 : Int) * 25025612580461848892700651683230752025000000 = (116296567549528865787821986081612304573554081 : Int) * 25025612580461848892700651683230752025000000 := rfl
  have hBridge26 : ((q11EdgeS000G029082P00U ^ 2) + (q11EdgeS000G029082Y ^ 2)) = q11EdgeS000G029082P00LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS000G029082P00AtanArgument_exact : q11EdgeS000G029082P00U / q11EdgeS000G029082Y = q11EdgeS000G029082P00AtanArgument := by
  have hBridge1 : q11EdgeS000G029082P00U = N3.frac (10780975246928431971759) (5002560602377731205000) := rfl
  have hBridge2 : q11EdgeS000G029082Y = N3.frac (51822880910000000) (1000512120475546241) := rfl
  have hInt3 : (5002560602377731205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1000512120475546241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (259114404550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (51822880910000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (10780975246928431971759 : Int) * 1000512120475546241 * (259114404550000000000 : Int) = (10780975246928431971759 : Int) * 5002560602377731205000 * (51822880910000000 : Int) := rfl
  have hBridge8 : (q11EdgeS000G029082P00U / q11EdgeS000G029082Y) = N3.frac (10780975246928431971759) (259114404550000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS000G029082P00AtanArgument = N3.frac (10780975246928431971759) (259114404550000000000) := rfl
  have hInt10 : (259114404550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (259114404550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (10780975246928431971759 : Int) * 259114404550000000000 = (10780975246928431971759 : Int) * 259114404550000000000 := rfl
  have hBridge13 : (q11EdgeS000G029082P00U / q11EdgeS000G029082Y) = q11EdgeS000G029082P00AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS000G029082P00LogK : Int := 2
def q11EdgeS000G029082P00LogDown : Rat := ((1277385597255 : Rat) / 1099511627776)
def q11EdgeS000G029082P00LogUp : Rat := ((159673199657 : Rat) / 137438953472)
def q11EdgeS000G029082P00LogY : Rat := ((177873969479 : Rat) / 2376897225031)
theorem q11EdgeS000G029082P00LogK_exact : logRed q11EdgeS000G029082P00LogArgument = q11EdgeS000G029082P00LogK := by
  have hBridge1 : q11EdgeS000G029082P00LogArgument = N3.frac (116296567549528865787821986081612304573554081) (25025612580461848892700651683230752025000000) := rfl
  have hInt2 : (25025612580461848892700651683230752025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-10194047143373055002971717766808986136059679 : Int) * 116296567549528865787821986081612304573554081 + (47372774128931520379093238830777592532985366 : Int) * 25025612580461848892700651683230752025000000 = 1 := rfl
  have hBridge4 : q11EdgeS000G029082P00LogArgument.num = (116296567549528865787821986081612304573554081 : Int) ∧ q11EdgeS000G029082P00LogArgument.den = (25025612580461848892700651683230752025000000 : Nat) := N3.canonical hInt2 (-10194047143373055002971717766808986136059679) (47372774128931520379093238830777592532985366) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 146 ≤ 116296567549528865787821986081612304573554081 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (116296567549528865787821986081612304573554081 : Nat) < 2 ^ (146 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 116296567549528865787821986081612304573554081 = 146 := N3.log2 hInt5 hInt6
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
  have hInt21 : (116296567549528865787821986081612304573554081 : Int) * 1 * (100102450321847395570802606732923008100000000 : Int) = (116296567549528865787821986081612304573554081 : Int) * 25025612580461848892700651683230752025000000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS000G029082P00LogArgument / pow2z (2 : Int)) = N3.frac (116296567549528865787821986081612304573554081) (100102450321847395570802606732923008100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt41 : (116296567549528865787821986081612304573554081 : Int) * 3 ≤ (4 : Int) * 100102450321847395570802606732923008100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 51520098638802984919744468686855118679337757 rfl
  have hBridge42 : (q11EdgeS000G029082P00LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (100102450321847395570802606732923008100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 100102450321847395570802606732923008099999999 rfl
  have hInt45 : (2 : Int) * 100102450321847395570802606732923008100000000 ≤ (116296567549528865787821986081612304573554081 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 148684802004891806221860744778990897520662243 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS000G029082P00LogArgument / pow2z (2 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (146 : Int) - 144 = 2 := rfl
  have he : (Nat.log2 q11EdgeS000G029082P00LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS000G029082P00LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 116296567549528865787821986081612304573554081 : Int) - (Nat.log2 25025612580461848892700651683230752025000000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS000G029082P00LogArgument (2) he hBridge42 hBridge46
theorem q11EdgeS000G029082P00LogDown_exact : rdn (q11EdgeS000G029082P00LogArgument / pow2z q11EdgeS000G029082P00LogK) = q11EdgeS000G029082P00LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G029082P00LogK = pow2z (2 : Int) := by simp only [q11EdgeS000G029082P00LogK]
  have hBridge8 : pow2z q11EdgeS000G029082P00LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G029082P00LogArgument = N3.frac (116296567549528865787821986081612304573554081) (25025612580461848892700651683230752025000000) := rfl
  have hInt10 : (25025612580461848892700651683230752025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (100102450321847395570802606732923008100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (116296567549528865787821986081612304573554081 : Int) * 1 * (100102450321847395570802606732923008100000000 : Int) = (116296567549528865787821986081612304573554081 : Int) * 25025612580461848892700651683230752025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS000G029082P00LogArgument / pow2z q11EdgeS000G029082P00LogK) = N3.frac (116296567549528865787821986081612304573554081) (100102450321847395570802606732923008100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (100102450321847395570802606732923008100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1277385597255 : Int) * 100102450321847395570802606732923008100000000 ≤ (116296567549528865787821986081612304573554081 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 82020358091259113069020010469434356377753856 rfl
  have hInt18 : (116296567549528865787821986081612304573554081 : Int) * 1099511627776 < ((1277385597255 : Int)+1) * 100102450321847395570802606732923008100000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 18082092230588282501782596263488651722246143 rfl
  have hBridge19 : (rdn (q11EdgeS000G029082P00LogArgument / pow2z q11EdgeS000G029082P00LogK)) = N3.frac (1277385597255) 1099511627776 := root129_rdn_cert (1277385597255 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G029082P00LogDown = N3.frac (1277385597255) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1277385597255 : Int) * 1099511627776 = (1277385597255 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS000G029082P00LogArgument / pow2z q11EdgeS000G029082P00LogK)) = q11EdgeS000G029082P00LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G029082P00LogUp_exact : rup (q11EdgeS000G029082P00LogArgument / pow2z q11EdgeS000G029082P00LogK) = q11EdgeS000G029082P00LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G029082P00LogK = pow2z (2 : Int) := by simp only [q11EdgeS000G029082P00LogK]
  have hBridge8 : pow2z q11EdgeS000G029082P00LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G029082P00LogArgument = N3.frac (116296567549528865787821986081612304573554081) (25025612580461848892700651683230752025000000) := rfl
  have hInt10 : (25025612580461848892700651683230752025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (100102450321847395570802606732923008100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (116296567549528865787821986081612304573554081 : Int) * 1 * (100102450321847395570802606732923008100000000 : Int) = (116296567549528865787821986081612304573554081 : Int) * 25025612580461848892700651683230752025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS000G029082P00LogArgument / pow2z q11EdgeS000G029082P00LogK) = N3.frac (116296567549528865787821986081612304573554081) (100102450321847395570802606732923008100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (100102450321847395570802606732923008100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1277385597256 : Int)-1) * 100102450321847395570802606732923008100000000 < (116296567549528865787821986081612304573554081 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 82020358091259113069020010469434356377753855 rfl
  have hInt18 : (116296567549528865787821986081612304573554081 : Int) * 1099511627776 ≤ (1277385597256 : Int) * 100102450321847395570802606732923008100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 18082092230588282501782596263488651722246144 rfl
  have hBridge19 : (rup (q11EdgeS000G029082P00LogArgument / pow2z q11EdgeS000G029082P00LogK)) = N3.frac (1277385597256) 1099511627776 := root129_rup_cert (1277385597256 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G029082P00LogUp = N3.frac (159673199657) (137438953472) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1277385597256 : Int) * 137438953472 = (159673199657 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS000G029082P00LogArgument / pow2z q11EdgeS000G029082P00LogK)) = q11EdgeS000G029082P00LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G029082P00LogY_exact : logCoordinate q11EdgeS000G029082P00LogDown = q11EdgeS000G029082P00LogY := by
  have hBridge1 : q11EdgeS000G029082P00LogDown = N3.frac (1277385597255) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1277385597255 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (177873969479 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS000G029082P00LogDown - (1 : Rat)) = N3.frac (177873969479) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1277385597255 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2376897225031 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS000G029082P00LogDown + (1 : Rat)) = N3.frac (2376897225031) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2376897225031 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2376897225031 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (177873969479 : Int) * 1099511627776 * (2376897225031 : Int) = (177873969479 : Int) * 1099511627776 * (2376897225031 : Int) := rfl
  have hBridge19 : ((q11EdgeS000G029082P00LogDown - (1 : Rat)) / (q11EdgeS000G029082P00LogDown + (1 : Rat))) = N3.frac (177873969479) (2376897225031) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS000G029082P00LogDown = ((q11EdgeS000G029082P00LogDown - (1 : Rat)) / (q11EdgeS000G029082P00LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS000G029082P00LogDown = N3.frac (177873969479) (2376897225031) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS000G029082P00LogY = N3.frac (177873969479) (2376897225031) := rfl
  have hInt23 : (2376897225031 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2376897225031 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (177873969479 : Int) * 2376897225031 = (177873969479 : Int) * 2376897225031 := rfl
  have hBridge26 : logCoordinate q11EdgeS000G029082P00LogDown = q11EdgeS000G029082P00LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS000G029082P00LogH0 : Rat := ((2854446595644846128738224237901639800721523447416022710827178251471087443894322930790495092922079743625658380957554069952407284 : Rat) / 2849110118580100544551029849236087825007934060792429979424072054778527964908280737321337285587980099396270536540957411906746495)
def q11EdgeS000G029082P00LogH1 : Rat := ((168666896245316531833246716230695450206984098629830156037426283435163110937029143985150379685665089029 : Rat) / 504299372632836886944484932678873070787405327005521799112249920371797185887253088179409575541784533295)
def q11EdgeS000G029082P00LogH2 : Rat := ((17924166271909701669322692441020092603305026106494701893105733053452077465504 : Rat) / 89262207023649978427163731154358452421030433076772202949560895361117685072095)
def q11EdgeS000G029082P00LogH3 : Rat := ((453393149976381659645628267936894027466205059930937 : Rat) / 3159925248820004976400693878964788770253582411528579)
def q11EdgeS000G029082P00LogH4 : Rat := ((62430796943124696794243540 : Rat) / 559314401417646757042145139)
def q11EdgeS000G029082P00LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G029082P00LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G029082P00LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G029082P00LogP1 : Rat := ((31639149018216223531441 : Rat) / 5649640418360068252950961)
def q11EdgeS000G029082P00LogP2 : Rat := ((1001035750596892621388966767165424817115536481 : Rat) / 31918436856767727034350443221866553234884670823521)
def q11EdgeS000G029082P00LogP3 : Rat := ((31671919285697015580962925933634383410864553004766028535229085999121 : Rat) / 180327690956868643287199456877491823072788753690448894847597768406298353681)
def q11EdgeS000G029082P00LogP4 : Rat := ((1002072573973084206199421580457625239161557261112589761547771753087962545465846632441863361 : Rat) / 1018786611379468458473706934704794082398798640415195553762121051256155931085359774099817324326837441)
def q11EdgeS000G029082P00LogP5 : Rat := ((31704723495001911191710371780650782735448492803349208062437736720748107956473828591649752981594806711041809433201 : Rat) / 5755778017333536453638444139870884494965523355136222180654691019754601949309658055194620778965616362416708154628196791730801)
def q11EdgeS000G029082P00LogP6 : Rat := ((1003110471239706553666776176215108001336475878544905670548655640173990996733370479385963486183548125939434022868611822230463266812772641 : Rat) / 32518076125835925070426969762231185125098159627192463712620823884302895406542133966067381615995898790902530171201558459471537237258720219890966249761)
theorem q11EdgeS000G029082P00LogH6_exact : hsum (q11EdgeS000G029082P00LogY ^ 2) 6 0 = q11EdgeS000G029082P00LogH6 := by
  have hBridge1 : q11EdgeS000G029082P00LogY = N3.frac (177873969479) (2376897225031) := rfl
  have hInt2 : (2376897225031 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2376897225031 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5649640418360068252950961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (177873969479 : Int) * (177873969479 : Int) * (5649640418360068252950961 : Int) = (31639149018216223531441 : Int) * 2376897225031 * 2376897225031 := rfl
  have hBridge6 : (q11EdgeS000G029082P00LogY * q11EdgeS000G029082P00LogY) = N3.frac (31639149018216223531441) (5649640418360068252950961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G029082P00LogY ^ 2) = (q11EdgeS000G029082P00LogY * q11EdgeS000G029082P00LogY) := pow_two q11EdgeS000G029082P00LogY
  have hBridge8 : (q11EdgeS000G029082P00LogY ^ 2) = N3.frac (31639149018216223531441) (5649640418360068252950961) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G029082P00LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS000G029082P00LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS000G029082P00LogH5_exact : hsum (q11EdgeS000G029082P00LogY ^ 2) 5 1 = q11EdgeS000G029082P00LogH5 := by
  have hBridge1 : q11EdgeS000G029082P00LogY = N3.frac (177873969479) (2376897225031) := rfl
  have hInt2 : (2376897225031 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2376897225031 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5649640418360068252950961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (177873969479 : Int) * (177873969479 : Int) * (5649640418360068252950961 : Int) = (31639149018216223531441 : Int) * 2376897225031 * 2376897225031 := rfl
  have hBridge6 : (q11EdgeS000G029082P00LogY * q11EdgeS000G029082P00LogY) = N3.frac (31639149018216223531441) (5649640418360068252950961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G029082P00LogY ^ 2) = (q11EdgeS000G029082P00LogY * q11EdgeS000G029082P00LogY) := pow_two q11EdgeS000G029082P00LogY
  have hBridge8 : (q11EdgeS000G029082P00LogY ^ 2) = N3.frac (31639149018216223531441) (5649640418360068252950961) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G029082P00LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G029082P00LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (5649640418360068252950961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (31639149018216223531441 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 5649640418360068252950961 * 1 := rfl
  have hBridge23 : ((q11EdgeS000G029082P00LogY ^ 2) * q11EdgeS000G029082P00LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G029082P00LogY ^ 2) * q11EdgeS000G029082P00LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G029082P00LogY ^ 2) * q11EdgeS000G029082P00LogH6)) = q11EdgeS000G029082P00LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G029082P00LogY ^ 2) 5 0 q11EdgeS000G029082P00LogH6 q11EdgeS000G029082P00LogH5 q11EdgeS000G029082P00LogH6_exact hBridge32
theorem q11EdgeS000G029082P00LogH4_exact : hsum (q11EdgeS000G029082P00LogY ^ 2) 4 2 = q11EdgeS000G029082P00LogH4 := by
  have hBridge1 : q11EdgeS000G029082P00LogY = N3.frac (177873969479) (2376897225031) := rfl
  have hInt2 : (2376897225031 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2376897225031 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5649640418360068252950961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (177873969479 : Int) * (177873969479 : Int) * (5649640418360068252950961 : Int) = (31639149018216223531441 : Int) * 2376897225031 * 2376897225031 := rfl
  have hBridge6 : (q11EdgeS000G029082P00LogY * q11EdgeS000G029082P00LogY) = N3.frac (31639149018216223531441) (5649640418360068252950961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G029082P00LogY ^ 2) = (q11EdgeS000G029082P00LogY * q11EdgeS000G029082P00LogY) := pow_two q11EdgeS000G029082P00LogY
  have hBridge8 : (q11EdgeS000G029082P00LogY ^ 2) = N3.frac (31639149018216223531441) (5649640418360068252950961) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G029082P00LogH4 = N3.frac (62430796943124696794243540) (559314401417646757042145139) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G029082P00LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (5649640418360068252950961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (62146044601960750782460571 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (31639149018216223531441 : Int) * (1 : Int) * (62146044601960750782460571 : Int) = (31639149018216223531441 : Int) * 5649640418360068252950961 * 11 := rfl
  have hBridge23 : ((q11EdgeS000G029082P00LogY ^ 2) * q11EdgeS000G029082P00LogH5) = N3.frac (31639149018216223531441) (62146044601960750782460571) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (62146044601960750782460571 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (559314401417646757042145139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 62146044601960750782460571 + (31639149018216223531441 : Int) * 9) * (559314401417646757042145139 : Int) = (62430796943124696794243540 : Int) * 9 * 62146044601960750782460571 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G029082P00LogY ^ 2) * q11EdgeS000G029082P00LogH5)) = N3.frac (62430796943124696794243540) (559314401417646757042145139) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (559314401417646757042145139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (559314401417646757042145139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (62430796943124696794243540 : Int) * 559314401417646757042145139 = (62430796943124696794243540 : Int) * 559314401417646757042145139 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G029082P00LogY ^ 2) * q11EdgeS000G029082P00LogH5)) = q11EdgeS000G029082P00LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G029082P00LogY ^ 2) 4 1 q11EdgeS000G029082P00LogH5 q11EdgeS000G029082P00LogH4 q11EdgeS000G029082P00LogH5_exact hBridge32
theorem q11EdgeS000G029082P00LogH3_exact : hsum (q11EdgeS000G029082P00LogY ^ 2) 3 3 = q11EdgeS000G029082P00LogH3 := by
  have hBridge1 : q11EdgeS000G029082P00LogY = N3.frac (177873969479) (2376897225031) := rfl
  have hInt2 : (2376897225031 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2376897225031 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5649640418360068252950961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (177873969479 : Int) * (177873969479 : Int) * (5649640418360068252950961 : Int) = (31639149018216223531441 : Int) * 2376897225031 * 2376897225031 := rfl
  have hBridge6 : (q11EdgeS000G029082P00LogY * q11EdgeS000G029082P00LogY) = N3.frac (31639149018216223531441) (5649640418360068252950961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G029082P00LogY ^ 2) = (q11EdgeS000G029082P00LogY * q11EdgeS000G029082P00LogY) := pow_two q11EdgeS000G029082P00LogY
  have hBridge8 : (q11EdgeS000G029082P00LogY ^ 2) = N3.frac (31639149018216223531441) (5649640418360068252950961) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G029082P00LogH3 = N3.frac (453393149976381659645628267936894027466205059930937) (3159925248820004976400693878964788770253582411528579) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G029082P00LogH4 = N3.frac (62430796943124696794243540) (559314401417646757042145139) := rfl
  have hInt19 : (5649640418360068252950961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (559314401417646757042145139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3159925248820004976400693878964788770253582411528579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (31639149018216223531441 : Int) * (62430796943124696794243540 : Int) * (3159925248820004976400693878964788770253582411528579 : Int) = (1975257287809520159814856656209917429979001141140 : Int) * 5649640418360068252950961 * 559314401417646757042145139 := rfl
  have hBridge23 : ((q11EdgeS000G029082P00LogY ^ 2) * q11EdgeS000G029082P00LogH4) = N3.frac (1975257287809520159814856656209917429979001141140) (3159925248820004976400693878964788770253582411528579) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3159925248820004976400693878964788770253582411528579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (3159925248820004976400693878964788770253582411528579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3159925248820004976400693878964788770253582411528579 + (1975257287809520159814856656209917429979001141140 : Int) * 7) * (3159925248820004976400693878964788770253582411528579 : Int) = (453393149976381659645628267936894027466205059930937 : Int) * 7 * 3159925248820004976400693878964788770253582411528579 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G029082P00LogY ^ 2) * q11EdgeS000G029082P00LogH4)) = N3.frac (453393149976381659645628267936894027466205059930937) (3159925248820004976400693878964788770253582411528579) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (3159925248820004976400693878964788770253582411528579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3159925248820004976400693878964788770253582411528579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (453393149976381659645628267936894027466205059930937 : Int) * 3159925248820004976400693878964788770253582411528579 = (453393149976381659645628267936894027466205059930937 : Int) * 3159925248820004976400693878964788770253582411528579 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G029082P00LogY ^ 2) * q11EdgeS000G029082P00LogH4)) = q11EdgeS000G029082P00LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G029082P00LogY ^ 2) 3 2 q11EdgeS000G029082P00LogH4 q11EdgeS000G029082P00LogH3 q11EdgeS000G029082P00LogH4_exact hBridge32
theorem q11EdgeS000G029082P00LogH2_exact : hsum (q11EdgeS000G029082P00LogY ^ 2) 2 4 = q11EdgeS000G029082P00LogH2 := by
  have hBridge1 : q11EdgeS000G029082P00LogY = N3.frac (177873969479) (2376897225031) := rfl
  have hInt2 : (2376897225031 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2376897225031 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5649640418360068252950961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (177873969479 : Int) * (177873969479 : Int) * (5649640418360068252950961 : Int) = (31639149018216223531441 : Int) * 2376897225031 * 2376897225031 := rfl
  have hBridge6 : (q11EdgeS000G029082P00LogY * q11EdgeS000G029082P00LogY) = N3.frac (31639149018216223531441) (5649640418360068252950961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G029082P00LogY ^ 2) = (q11EdgeS000G029082P00LogY * q11EdgeS000G029082P00LogY) := pow_two q11EdgeS000G029082P00LogY
  have hBridge8 : (q11EdgeS000G029082P00LogY ^ 2) = N3.frac (31639149018216223531441) (5649640418360068252950961) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G029082P00LogH2 = N3.frac (17924166271909701669322692441020092603305026106494701893105733053452077465504) (89262207023649978427163731154358452421030433076772202949560895361117685072095) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G029082P00LogH3 = N3.frac (453393149976381659645628267936894027466205059930937) (3159925248820004976400693878964788770253582411528579) := rfl
  have hInt19 : (5649640418360068252950961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3159925248820004976400693878964788770253582411528579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (17852441404729995685432746230871690484206086615354440589912179072223537014419 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (31639149018216223531441 : Int) * (453393149976381659645628267936894027466205059930937 : Int) * (17852441404729995685432746230871690484206086615354440589912179072223537014419 : Int) = (14344973435941196777989242029680423819787898228052260638710796245708090217 : Int) * 5649640418360068252950961 * 3159925248820004976400693878964788770253582411528579 := rfl
  have hBridge23 : ((q11EdgeS000G029082P00LogY ^ 2) * q11EdgeS000G029082P00LogH3) = N3.frac (14344973435941196777989242029680423819787898228052260638710796245708090217) (17852441404729995685432746230871690484206086615354440589912179072223537014419) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (17852441404729995685432746230871690484206086615354440589912179072223537014419 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (89262207023649978427163731154358452421030433076772202949560895361117685072095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 17852441404729995685432746230871690484206086615354440589912179072223537014419 + (14344973435941196777989242029680423819787898228052260638710796245708090217 : Int) * 5) * (89262207023649978427163731154358452421030433076772202949560895361117685072095 : Int) = (17924166271909701669322692441020092603305026106494701893105733053452077465504 : Int) * 5 * 17852441404729995685432746230871690484206086615354440589912179072223537014419 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G029082P00LogY ^ 2) * q11EdgeS000G029082P00LogH3)) = N3.frac (17924166271909701669322692441020092603305026106494701893105733053452077465504) (89262207023649978427163731154358452421030433076772202949560895361117685072095) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (89262207023649978427163731154358452421030433076772202949560895361117685072095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (89262207023649978427163731154358452421030433076772202949560895361117685072095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (17924166271909701669322692441020092603305026106494701893105733053452077465504 : Int) * 89262207023649978427163731154358452421030433076772202949560895361117685072095 = (17924166271909701669322692441020092603305026106494701893105733053452077465504 : Int) * 89262207023649978427163731154358452421030433076772202949560895361117685072095 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G029082P00LogY ^ 2) * q11EdgeS000G029082P00LogH3)) = q11EdgeS000G029082P00LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G029082P00LogY ^ 2) 2 3 q11EdgeS000G029082P00LogH3 q11EdgeS000G029082P00LogH2 q11EdgeS000G029082P00LogH3_exact hBridge32
theorem q11EdgeS000G029082P00LogH1_exact : hsum (q11EdgeS000G029082P00LogY ^ 2) 1 5 = q11EdgeS000G029082P00LogH1 := by
  have hBridge1 : q11EdgeS000G029082P00LogY = N3.frac (177873969479) (2376897225031) := rfl
  have hInt2 : (2376897225031 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2376897225031 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5649640418360068252950961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (177873969479 : Int) * (177873969479 : Int) * (5649640418360068252950961 : Int) = (31639149018216223531441 : Int) * 2376897225031 * 2376897225031 := rfl
  have hBridge6 : (q11EdgeS000G029082P00LogY * q11EdgeS000G029082P00LogY) = N3.frac (31639149018216223531441) (5649640418360068252950961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G029082P00LogY ^ 2) = (q11EdgeS000G029082P00LogY * q11EdgeS000G029082P00LogY) := pow_two q11EdgeS000G029082P00LogY
  have hBridge8 : (q11EdgeS000G029082P00LogY ^ 2) = N3.frac (31639149018216223531441) (5649640418360068252950961) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G029082P00LogH1 = N3.frac (168666896245316531833246716230695450206984098629830156037426283435163110937029143985150379685665089029) (504299372632836886944484932678873070787405327005521799112249920371797185887253088179409575541784533295) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G029082P00LogH2 = N3.frac (17924166271909701669322692441020092603305026106494701893105733053452077465504) (89262207023649978427163731154358452421030433076772202949560895361117685072095) := rfl
  have hInt19 : (5649640418360068252950961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (89262207023649978427163731154358452421030433076772202949560895361117685072095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (504299372632836886944484932678873070787405327005521799112249920371797185887253088179409575541784533295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (31639149018216223531441 : Int) * (17924166271909701669322692441020092603305026106494701893105733053452077465504 : Int) * (504299372632836886944484932678873070787405327005521799112249920371797185887253088179409575541784533295 : Int) = (567105367704236185085072004404426611182322961322889666676309977897382307944781258680521171736911264 : Int) * 5649640418360068252950961 * 89262207023649978427163731154358452421030433076772202949560895361117685072095 := rfl
  have hBridge23 : ((q11EdgeS000G029082P00LogY ^ 2) * q11EdgeS000G029082P00LogH2) = N3.frac (567105367704236185085072004404426611182322961322889666676309977897382307944781258680521171736911264) (504299372632836886944484932678873070787405327005521799112249920371797185887253088179409575541784533295) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (504299372632836886944484932678873070787405327005521799112249920371797185887253088179409575541784533295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (504299372632836886944484932678873070787405327005521799112249920371797185887253088179409575541784533295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 504299372632836886944484932678873070787405327005521799112249920371797185887253088179409575541784533295 + (567105367704236185085072004404426611182322961322889666676309977897382307944781258680521171736911264 : Int) * 3) * (504299372632836886944484932678873070787405327005521799112249920371797185887253088179409575541784533295 : Int) = (168666896245316531833246716230695450206984098629830156037426283435163110937029143985150379685665089029 : Int) * 3 * 504299372632836886944484932678873070787405327005521799112249920371797185887253088179409575541784533295 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G029082P00LogY ^ 2) * q11EdgeS000G029082P00LogH2)) = N3.frac (168666896245316531833246716230695450206984098629830156037426283435163110937029143985150379685665089029) (504299372632836886944484932678873070787405327005521799112249920371797185887253088179409575541784533295) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (504299372632836886944484932678873070787405327005521799112249920371797185887253088179409575541784533295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (504299372632836886944484932678873070787405327005521799112249920371797185887253088179409575541784533295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (168666896245316531833246716230695450206984098629830156037426283435163110937029143985150379685665089029 : Int) * 504299372632836886944484932678873070787405327005521799112249920371797185887253088179409575541784533295 = (168666896245316531833246716230695450206984098629830156037426283435163110937029143985150379685665089029 : Int) * 504299372632836886944484932678873070787405327005521799112249920371797185887253088179409575541784533295 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G029082P00LogY ^ 2) * q11EdgeS000G029082P00LogH2)) = q11EdgeS000G029082P00LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G029082P00LogY ^ 2) 1 4 q11EdgeS000G029082P00LogH2 q11EdgeS000G029082P00LogH1 q11EdgeS000G029082P00LogH2_exact hBridge32
theorem q11EdgeS000G029082P00LogH0_exact : hsum (q11EdgeS000G029082P00LogY ^ 2) 0 6 = q11EdgeS000G029082P00LogH0 := by
  have hBridge1 : q11EdgeS000G029082P00LogY = N3.frac (177873969479) (2376897225031) := rfl
  have hInt2 : (2376897225031 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2376897225031 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5649640418360068252950961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (177873969479 : Int) * (177873969479 : Int) * (5649640418360068252950961 : Int) = (31639149018216223531441 : Int) * 2376897225031 * 2376897225031 := rfl
  have hBridge6 : (q11EdgeS000G029082P00LogY * q11EdgeS000G029082P00LogY) = N3.frac (31639149018216223531441) (5649640418360068252950961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G029082P00LogY ^ 2) = (q11EdgeS000G029082P00LogY * q11EdgeS000G029082P00LogY) := pow_two q11EdgeS000G029082P00LogY
  have hBridge8 : (q11EdgeS000G029082P00LogY ^ 2) = N3.frac (31639149018216223531441) (5649640418360068252950961) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G029082P00LogH0 = N3.frac (2854446595644846128738224237901639800721523447416022710827178251471087443894322930790495092922079743625658380957554069952407284) (2849110118580100544551029849236087825007934060792429979424072054778527964908280737321337285587980099396270536540957411906746495) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G029082P00LogH1 = N3.frac (168666896245316531833246716230695450206984098629830156037426283435163110937029143985150379685665089029) (504299372632836886944484932678873070787405327005521799112249920371797185887253088179409575541784533295) := rfl
  have hInt19 : (5649640418360068252950961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (504299372632836886944484932678873070787405327005521799112249920371797185887253088179409575541784533295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2849110118580100544551029849236087825007934060792429979424072054778527964908280737321337285587980099396270536540957411906746495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (31639149018216223531441 : Int) * (168666896245316531833246716230695450206984098629830156037426283435163110937029143985150379685665089029 : Int) * (2849110118580100544551029849236087825007934060792429979424072054778527964908280737321337285587980099396270536540957411906746495 : Int) = (5336477064745584187194388665551975713589386623592731403106196692559478986042193469157807334099644229387844416596658045660789 : Int) * 5649640418360068252950961 * 504299372632836886944484932678873070787405327005521799112249920371797185887253088179409575541784533295 := rfl
  have hBridge23 : ((q11EdgeS000G029082P00LogY ^ 2) * q11EdgeS000G029082P00LogH1) = N3.frac (5336477064745584187194388665551975713589386623592731403106196692559478986042193469157807334099644229387844416596658045660789) (2849110118580100544551029849236087825007934060792429979424072054778527964908280737321337285587980099396270536540957411906746495) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2849110118580100544551029849236087825007934060792429979424072054778527964908280737321337285587980099396270536540957411906746495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2849110118580100544551029849236087825007934060792429979424072054778527964908280737321337285587980099396270536540957411906746495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2849110118580100544551029849236087825007934060792429979424072054778527964908280737321337285587980099396270536540957411906746495 + (5336477064745584187194388665551975713589386623592731403106196692559478986042193469157807334099644229387844416596658045660789 : Int) * 1) * (2849110118580100544551029849236087825007934060792429979424072054778527964908280737321337285587980099396270536540957411906746495 : Int) = (2854446595644846128738224237901639800721523447416022710827178251471087443894322930790495092922079743625658380957554069952407284 : Int) * 1 * 2849110118580100544551029849236087825007934060792429979424072054778527964908280737321337285587980099396270536540957411906746495 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G029082P00LogY ^ 2) * q11EdgeS000G029082P00LogH1)) = N3.frac (2854446595644846128738224237901639800721523447416022710827178251471087443894322930790495092922079743625658380957554069952407284) (2849110118580100544551029849236087825007934060792429979424072054778527964908280737321337285587980099396270536540957411906746495) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2849110118580100544551029849236087825007934060792429979424072054778527964908280737321337285587980099396270536540957411906746495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2849110118580100544551029849236087825007934060792429979424072054778527964908280737321337285587980099396270536540957411906746495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2854446595644846128738224237901639800721523447416022710827178251471087443894322930790495092922079743625658380957554069952407284 : Int) * 2849110118580100544551029849236087825007934060792429979424072054778527964908280737321337285587980099396270536540957411906746495 = (2854446595644846128738224237901639800721523447416022710827178251471087443894322930790495092922079743625658380957554069952407284 : Int) * 2849110118580100544551029849236087825007934060792429979424072054778527964908280737321337285587980099396270536540957411906746495 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G029082P00LogY ^ 2) * q11EdgeS000G029082P00LogH1)) = q11EdgeS000G029082P00LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G029082P00LogY ^ 2) 0 5 q11EdgeS000G029082P00LogH1 q11EdgeS000G029082P00LogH0 q11EdgeS000G029082P00LogH1_exact hBridge32
theorem q11EdgeS000G029082P00LogP0_exact : (q11EdgeS000G029082P00LogY ^ 2) ^ (0 : Nat) = q11EdgeS000G029082P00LogP0 := by
  have hBridge1 : q11EdgeS000G029082P00LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G029082P00LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS000G029082P00LogP1_exact : (q11EdgeS000G029082P00LogY ^ 2) ^ (1 : Nat) = q11EdgeS000G029082P00LogP1 := by
  have hBridge1 : q11EdgeS000G029082P00LogP1 = N3.frac (31639149018216223531441) (5649640418360068252950961) := rfl
  have hBridge2 : q11EdgeS000G029082P00LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G029082P00LogY = N3.frac (177873969479) (2376897225031) := rfl
  have hInt4 : (2376897225031 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2376897225031 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5649640418360068252950961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (177873969479 : Int) * (177873969479 : Int) * (5649640418360068252950961 : Int) = (31639149018216223531441 : Int) * 2376897225031 * 2376897225031 := rfl
  have hBridge8 : (q11EdgeS000G029082P00LogY * q11EdgeS000G029082P00LogY) = N3.frac (31639149018216223531441) (5649640418360068252950961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G029082P00LogY ^ 2) = (q11EdgeS000G029082P00LogY * q11EdgeS000G029082P00LogY) := pow_two q11EdgeS000G029082P00LogY
  have hBridge10 : (q11EdgeS000G029082P00LogY ^ 2) = N3.frac (31639149018216223531441) (5649640418360068252950961) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5649640418360068252950961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5649640418360068252950961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (31639149018216223531441 : Int) * (5649640418360068252950961 : Int) = (31639149018216223531441 : Int) * 1 * 5649640418360068252950961 := rfl
  have hBridge15 : (q11EdgeS000G029082P00LogP0 * (q11EdgeS000G029082P00LogY ^ 2)) = N3.frac (31639149018216223531441) (5649640418360068252950961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5649640418360068252950961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5649640418360068252950961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (31639149018216223531441 : Int) * 5649640418360068252950961 = (31639149018216223531441 : Int) * 5649640418360068252950961 := rfl
  have hBridge19 : (q11EdgeS000G029082P00LogP0 * (q11EdgeS000G029082P00LogY ^ 2)) = q11EdgeS000G029082P00LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G029082P00LogY ^ 2) 0 q11EdgeS000G029082P00LogP0 q11EdgeS000G029082P00LogP1 q11EdgeS000G029082P00LogP0_exact hBridge19
theorem q11EdgeS000G029082P00LogP2_exact : (q11EdgeS000G029082P00LogY ^ 2) ^ (2 : Nat) = q11EdgeS000G029082P00LogP2 := by
  have hBridge1 : q11EdgeS000G029082P00LogP2 = N3.frac (1001035750596892621388966767165424817115536481) (31918436856767727034350443221866553234884670823521) := rfl
  have hBridge2 : q11EdgeS000G029082P00LogP1 = N3.frac (31639149018216223531441) (5649640418360068252950961) := rfl
  have hBridge3 : q11EdgeS000G029082P00LogY = N3.frac (177873969479) (2376897225031) := rfl
  have hInt4 : (2376897225031 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2376897225031 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5649640418360068252950961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (177873969479 : Int) * (177873969479 : Int) * (5649640418360068252950961 : Int) = (31639149018216223531441 : Int) * 2376897225031 * 2376897225031 := rfl
  have hBridge8 : (q11EdgeS000G029082P00LogY * q11EdgeS000G029082P00LogY) = N3.frac (31639149018216223531441) (5649640418360068252950961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G029082P00LogY ^ 2) = (q11EdgeS000G029082P00LogY * q11EdgeS000G029082P00LogY) := pow_two q11EdgeS000G029082P00LogY
  have hBridge10 : (q11EdgeS000G029082P00LogY ^ 2) = N3.frac (31639149018216223531441) (5649640418360068252950961) := hBridge9.trans hBridge8
  have hInt11 : (5649640418360068252950961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5649640418360068252950961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (31918436856767727034350443221866553234884670823521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (31639149018216223531441 : Int) * (31639149018216223531441 : Int) * (31918436856767727034350443221866553234884670823521 : Int) = (1001035750596892621388966767165424817115536481 : Int) * 5649640418360068252950961 * 5649640418360068252950961 := rfl
  have hBridge15 : (q11EdgeS000G029082P00LogP1 * (q11EdgeS000G029082P00LogY ^ 2)) = N3.frac (1001035750596892621388966767165424817115536481) (31918436856767727034350443221866553234884670823521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (31918436856767727034350443221866553234884670823521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (31918436856767727034350443221866553234884670823521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1001035750596892621388966767165424817115536481 : Int) * 31918436856767727034350443221866553234884670823521 = (1001035750596892621388966767165424817115536481 : Int) * 31918436856767727034350443221866553234884670823521 := rfl
  have hBridge19 : (q11EdgeS000G029082P00LogP1 * (q11EdgeS000G029082P00LogY ^ 2)) = q11EdgeS000G029082P00LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G029082P00LogY ^ 2) 1 q11EdgeS000G029082P00LogP1 q11EdgeS000G029082P00LogP2 q11EdgeS000G029082P00LogP1_exact hBridge19
theorem q11EdgeS000G029082P00LogP3_exact : (q11EdgeS000G029082P00LogY ^ 2) ^ (3 : Nat) = q11EdgeS000G029082P00LogP3 := by
  have hBridge1 : q11EdgeS000G029082P00LogP3 = N3.frac (31671919285697015580962925933634383410864553004766028535229085999121) (180327690956868643287199456877491823072788753690448894847597768406298353681) := rfl
  have hBridge2 : q11EdgeS000G029082P00LogP2 = N3.frac (1001035750596892621388966767165424817115536481) (31918436856767727034350443221866553234884670823521) := rfl
  have hBridge3 : q11EdgeS000G029082P00LogY = N3.frac (177873969479) (2376897225031) := rfl
  have hInt4 : (2376897225031 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2376897225031 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5649640418360068252950961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (177873969479 : Int) * (177873969479 : Int) * (5649640418360068252950961 : Int) = (31639149018216223531441 : Int) * 2376897225031 * 2376897225031 := rfl
  have hBridge8 : (q11EdgeS000G029082P00LogY * q11EdgeS000G029082P00LogY) = N3.frac (31639149018216223531441) (5649640418360068252950961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G029082P00LogY ^ 2) = (q11EdgeS000G029082P00LogY * q11EdgeS000G029082P00LogY) := pow_two q11EdgeS000G029082P00LogY
  have hBridge10 : (q11EdgeS000G029082P00LogY ^ 2) = N3.frac (31639149018216223531441) (5649640418360068252950961) := hBridge9.trans hBridge8
  have hInt11 : (31918436856767727034350443221866553234884670823521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5649640418360068252950961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (180327690956868643287199456877491823072788753690448894847597768406298353681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1001035750596892621388966767165424817115536481 : Int) * (31639149018216223531441 : Int) * (180327690956868643287199456877491823072788753690448894847597768406298353681 : Int) = (31671919285697015580962925933634383410864553004766028535229085999121 : Int) * 31918436856767727034350443221866553234884670823521 * 5649640418360068252950961 := rfl
  have hBridge15 : (q11EdgeS000G029082P00LogP2 * (q11EdgeS000G029082P00LogY ^ 2)) = N3.frac (31671919285697015580962925933634383410864553004766028535229085999121) (180327690956868643287199456877491823072788753690448894847597768406298353681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (180327690956868643287199456877491823072788753690448894847597768406298353681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (180327690956868643287199456877491823072788753690448894847597768406298353681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (31671919285697015580962925933634383410864553004766028535229085999121 : Int) * 180327690956868643287199456877491823072788753690448894847597768406298353681 = (31671919285697015580962925933634383410864553004766028535229085999121 : Int) * 180327690956868643287199456877491823072788753690448894847597768406298353681 := rfl
  have hBridge19 : (q11EdgeS000G029082P00LogP2 * (q11EdgeS000G029082P00LogY ^ 2)) = q11EdgeS000G029082P00LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G029082P00LogY ^ 2) 2 q11EdgeS000G029082P00LogP2 q11EdgeS000G029082P00LogP3 q11EdgeS000G029082P00LogP2_exact hBridge19
theorem q11EdgeS000G029082P00LogP4_exact : (q11EdgeS000G029082P00LogY ^ 2) ^ (4 : Nat) = q11EdgeS000G029082P00LogP4 := by
  have hBridge1 : q11EdgeS000G029082P00LogP4 = N3.frac (1002072573973084206199421580457625239161557261112589761547771753087962545465846632441863361) (1018786611379468458473706934704794082398798640415195553762121051256155931085359774099817324326837441) := rfl
  have hBridge2 : q11EdgeS000G029082P00LogP3 = N3.frac (31671919285697015580962925933634383410864553004766028535229085999121) (180327690956868643287199456877491823072788753690448894847597768406298353681) := rfl
  have hBridge3 : q11EdgeS000G029082P00LogY = N3.frac (177873969479) (2376897225031) := rfl
  have hInt4 : (2376897225031 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2376897225031 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5649640418360068252950961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (177873969479 : Int) * (177873969479 : Int) * (5649640418360068252950961 : Int) = (31639149018216223531441 : Int) * 2376897225031 * 2376897225031 := rfl
  have hBridge8 : (q11EdgeS000G029082P00LogY * q11EdgeS000G029082P00LogY) = N3.frac (31639149018216223531441) (5649640418360068252950961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G029082P00LogY ^ 2) = (q11EdgeS000G029082P00LogY * q11EdgeS000G029082P00LogY) := pow_two q11EdgeS000G029082P00LogY
  have hBridge10 : (q11EdgeS000G029082P00LogY ^ 2) = N3.frac (31639149018216223531441) (5649640418360068252950961) := hBridge9.trans hBridge8
  have hInt11 : (180327690956868643287199456877491823072788753690448894847597768406298353681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5649640418360068252950961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1018786611379468458473706934704794082398798640415195553762121051256155931085359774099817324326837441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (31671919285697015580962925933634383410864553004766028535229085999121 : Int) * (31639149018216223531441 : Int) * (1018786611379468458473706934704794082398798640415195553762121051256155931085359774099817324326837441 : Int) = (1002072573973084206199421580457625239161557261112589761547771753087962545465846632441863361 : Int) * 180327690956868643287199456877491823072788753690448894847597768406298353681 * 5649640418360068252950961 := rfl
  have hBridge15 : (q11EdgeS000G029082P00LogP3 * (q11EdgeS000G029082P00LogY ^ 2)) = N3.frac (1002072573973084206199421580457625239161557261112589761547771753087962545465846632441863361) (1018786611379468458473706934704794082398798640415195553762121051256155931085359774099817324326837441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1018786611379468458473706934704794082398798640415195553762121051256155931085359774099817324326837441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1018786611379468458473706934704794082398798640415195553762121051256155931085359774099817324326837441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1002072573973084206199421580457625239161557261112589761547771753087962545465846632441863361 : Int) * 1018786611379468458473706934704794082398798640415195553762121051256155931085359774099817324326837441 = (1002072573973084206199421580457625239161557261112589761547771753087962545465846632441863361 : Int) * 1018786611379468458473706934704794082398798640415195553762121051256155931085359774099817324326837441 := rfl
  have hBridge19 : (q11EdgeS000G029082P00LogP3 * (q11EdgeS000G029082P00LogY ^ 2)) = q11EdgeS000G029082P00LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G029082P00LogY ^ 2) 3 q11EdgeS000G029082P00LogP3 q11EdgeS000G029082P00LogP4 q11EdgeS000G029082P00LogP3_exact hBridge19
theorem q11EdgeS000G029082P00LogP5_exact : (q11EdgeS000G029082P00LogY ^ 2) ^ (5 : Nat) = q11EdgeS000G029082P00LogP5 := by
  have hBridge1 : q11EdgeS000G029082P00LogP5 = N3.frac (31704723495001911191710371780650782735448492803349208062437736720748107956473828591649752981594806711041809433201) (5755778017333536453638444139870884494965523355136222180654691019754601949309658055194620778965616362416708154628196791730801) := rfl
  have hBridge2 : q11EdgeS000G029082P00LogP4 = N3.frac (1002072573973084206199421580457625239161557261112589761547771753087962545465846632441863361) (1018786611379468458473706934704794082398798640415195553762121051256155931085359774099817324326837441) := rfl
  have hBridge3 : q11EdgeS000G029082P00LogY = N3.frac (177873969479) (2376897225031) := rfl
  have hInt4 : (2376897225031 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2376897225031 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5649640418360068252950961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (177873969479 : Int) * (177873969479 : Int) * (5649640418360068252950961 : Int) = (31639149018216223531441 : Int) * 2376897225031 * 2376897225031 := rfl
  have hBridge8 : (q11EdgeS000G029082P00LogY * q11EdgeS000G029082P00LogY) = N3.frac (31639149018216223531441) (5649640418360068252950961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G029082P00LogY ^ 2) = (q11EdgeS000G029082P00LogY * q11EdgeS000G029082P00LogY) := pow_two q11EdgeS000G029082P00LogY
  have hBridge10 : (q11EdgeS000G029082P00LogY ^ 2) = N3.frac (31639149018216223531441) (5649640418360068252950961) := hBridge9.trans hBridge8
  have hInt11 : (1018786611379468458473706934704794082398798640415195553762121051256155931085359774099817324326837441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5649640418360068252950961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5755778017333536453638444139870884494965523355136222180654691019754601949309658055194620778965616362416708154628196791730801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1002072573973084206199421580457625239161557261112589761547771753087962545465846632441863361 : Int) * (31639149018216223531441 : Int) * (5755778017333536453638444139870884494965523355136222180654691019754601949309658055194620778965616362416708154628196791730801 : Int) = (31704723495001911191710371780650782735448492803349208062437736720748107956473828591649752981594806711041809433201 : Int) * 1018786611379468458473706934704794082398798640415195553762121051256155931085359774099817324326837441 * 5649640418360068252950961 := rfl
  have hBridge15 : (q11EdgeS000G029082P00LogP4 * (q11EdgeS000G029082P00LogY ^ 2)) = N3.frac (31704723495001911191710371780650782735448492803349208062437736720748107956473828591649752981594806711041809433201) (5755778017333536453638444139870884494965523355136222180654691019754601949309658055194620778965616362416708154628196791730801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5755778017333536453638444139870884494965523355136222180654691019754601949309658055194620778965616362416708154628196791730801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5755778017333536453638444139870884494965523355136222180654691019754601949309658055194620778965616362416708154628196791730801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (31704723495001911191710371780650782735448492803349208062437736720748107956473828591649752981594806711041809433201 : Int) * 5755778017333536453638444139870884494965523355136222180654691019754601949309658055194620778965616362416708154628196791730801 = (31704723495001911191710371780650782735448492803349208062437736720748107956473828591649752981594806711041809433201 : Int) * 5755778017333536453638444139870884494965523355136222180654691019754601949309658055194620778965616362416708154628196791730801 := rfl
  have hBridge19 : (q11EdgeS000G029082P00LogP4 * (q11EdgeS000G029082P00LogY ^ 2)) = q11EdgeS000G029082P00LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G029082P00LogY ^ 2) 4 q11EdgeS000G029082P00LogP4 q11EdgeS000G029082P00LogP5 q11EdgeS000G029082P00LogP4_exact hBridge19
theorem q11EdgeS000G029082P00LogP6_exact : (q11EdgeS000G029082P00LogY ^ 2) ^ (6 : Nat) = q11EdgeS000G029082P00LogP6 := by
  have hBridge1 : q11EdgeS000G029082P00LogP6 = N3.frac (1003110471239706553666776176215108001336475878544905670548655640173990996733370479385963486183548125939434022868611822230463266812772641) (32518076125835925070426969762231185125098159627192463712620823884302895406542133966067381615995898790902530171201558459471537237258720219890966249761) := rfl
  have hBridge2 : q11EdgeS000G029082P00LogP5 = N3.frac (31704723495001911191710371780650782735448492803349208062437736720748107956473828591649752981594806711041809433201) (5755778017333536453638444139870884494965523355136222180654691019754601949309658055194620778965616362416708154628196791730801) := rfl
  have hBridge3 : q11EdgeS000G029082P00LogY = N3.frac (177873969479) (2376897225031) := rfl
  have hInt4 : (2376897225031 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2376897225031 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5649640418360068252950961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (177873969479 : Int) * (177873969479 : Int) * (5649640418360068252950961 : Int) = (31639149018216223531441 : Int) * 2376897225031 * 2376897225031 := rfl
  have hBridge8 : (q11EdgeS000G029082P00LogY * q11EdgeS000G029082P00LogY) = N3.frac (31639149018216223531441) (5649640418360068252950961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G029082P00LogY ^ 2) = (q11EdgeS000G029082P00LogY * q11EdgeS000G029082P00LogY) := pow_two q11EdgeS000G029082P00LogY
  have hBridge10 : (q11EdgeS000G029082P00LogY ^ 2) = N3.frac (31639149018216223531441) (5649640418360068252950961) := hBridge9.trans hBridge8
  have hInt11 : (5755778017333536453638444139870884494965523355136222180654691019754601949309658055194620778965616362416708154628196791730801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5649640418360068252950961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32518076125835925070426969762231185125098159627192463712620823884302895406542133966067381615995898790902530171201558459471537237258720219890966249761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (31704723495001911191710371780650782735448492803349208062437736720748107956473828591649752981594806711041809433201 : Int) * (31639149018216223531441 : Int) * (32518076125835925070426969762231185125098159627192463712620823884302895406542133966067381615995898790902530171201558459471537237258720219890966249761 : Int) = (1003110471239706553666776176215108001336475878544905670548655640173990996733370479385963486183548125939434022868611822230463266812772641 : Int) * 5755778017333536453638444139870884494965523355136222180654691019754601949309658055194620778965616362416708154628196791730801 * 5649640418360068252950961 := rfl
  have hBridge15 : (q11EdgeS000G029082P00LogP5 * (q11EdgeS000G029082P00LogY ^ 2)) = N3.frac (1003110471239706553666776176215108001336475878544905670548655640173990996733370479385963486183548125939434022868611822230463266812772641) (32518076125835925070426969762231185125098159627192463712620823884302895406542133966067381615995898790902530171201558459471537237258720219890966249761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (32518076125835925070426969762231185125098159627192463712620823884302895406542133966067381615995898790902530171201558459471537237258720219890966249761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (32518076125835925070426969762231185125098159627192463712620823884302895406542133966067381615995898790902530171201558459471537237258720219890966249761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1003110471239706553666776176215108001336475878544905670548655640173990996733370479385963486183548125939434022868611822230463266812772641 : Int) * 32518076125835925070426969762231185125098159627192463712620823884302895406542133966067381615995898790902530171201558459471537237258720219890966249761 = (1003110471239706553666776176215108001336475878544905670548655640173990996733370479385963486183548125939434022868611822230463266812772641 : Int) * 32518076125835925070426969762231185125098159627192463712620823884302895406542133966067381615995898790902530171201558459471537237258720219890966249761 := rfl
  have hBridge19 : (q11EdgeS000G029082P00LogP5 * (q11EdgeS000G029082P00LogY ^ 2)) = q11EdgeS000G029082P00LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G029082P00LogY ^ 2) 5 q11EdgeS000G029082P00LogP5 q11EdgeS000G029082P00LogP6 q11EdgeS000G029082P00LogP5_exact hBridge19
def q11EdgeS000G029082P00LogPositive : QI := ⟨((1689117857081 : Rat) / 1099511627776), ((1689117857083 : Rat) / 1099511627776)⟩
theorem q11EdgeS000G029082P00LogPositive_exact : logPos q11EdgeS000G029082P00LogArgument q11EdgeS000G029082P00LogK = q11EdgeS000G029082P00LogPositive := by
  refine q11LogPos082_exact q11EdgeS000G029082P00LogArgument q11EdgeS000G029082P00LogK q11EdgeS000G029082P00LogDown q11EdgeS000G029082P00LogUp q11EdgeS000G029082P00LogY q11EdgeS000G029082P00LogH0 q11EdgeS000G029082P00LogP6 q11EdgeS000G029082P00LogPositive
    q11EdgeS000G029082P00LogDown_exact q11EdgeS000G029082P00LogUp_exact q11EdgeS000G029082P00LogY_exact q11EdgeS000G029082P00LogH0_exact q11EdgeS000G029082P00LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G029082P00LogDown = N3.frac (1277385597255) (1099511627776) := rfl
  have hBridge5 : q11EdgeS000G029082P00LogUp = N3.frac (159673199657) (137438953472) := rfl
  have hBridge6 : q11EdgeS000G029082P00LogY = N3.frac (177873969479) (2376897225031) := rfl
  have hBridge7 : q11EdgeS000G029082P00LogH0 = N3.frac (2854446595644846128738224237901639800721523447416022710827178251471087443894322930790495092922079743625658380957554069952407284) (2849110118580100544551029849236087825007934060792429979424072054778527964908280737321337285587980099396270536540957411906746495) := rfl
  have hBridge8 : q11EdgeS000G029082P00LogP6 = N3.frac (1003110471239706553666776176215108001336475878544905670548655640173990996733370479385963486183548125939434022868611822230463266812772641) (32518076125835925070426969762231185125098159627192463712620823884302895406542133966067381615995898790902530171201558459471537237258720219890966249761) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1277385597255 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1277385597254 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS000G029082P00LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (2376897225031 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2376897225030 rfl
  have hInt15 : (0 : Int) * 2376897225031 ≤ (177873969479 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 177873969479 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS000G029082P00LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2376897225031 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2849110118580100544551029849236087825007934060792429979424072054778527964908280737321337285587980099396270536540957411906746495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (6772041934660784338240314836422507446443962794655754074984449294565277343073524230972197230260063847463446996734747157837097382513085516345 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (177873969479 : Int) * (2854446595644846128738224237901639800721523447416022710827178251471087443894322930790495092922079743625658380957554069952407284 : Int) * (6772041934660784338240314836422507446443962794655754074984449294565277343073524230972197230260063847463446996734747157837097382513085516345 : Int) = (507731746633166814626834202873174312917591903864060485081244347145860794846198921892798353501721281242874503655724527433206724216793285036 : Int) * 2376897225031 * 2849110118580100544551029849236087825007934060792429979424072054778527964908280737321337285587980099396270536540957411906746495 := rfl
  have hBridge21 : (q11EdgeS000G029082P00LogY * q11EdgeS000G029082P00LogH0) = N3.frac (507731746633166814626834202873174312917591903864060485081244347145860794846198921892798353501721281242874503655724527433206724216793285036) (6772041934660784338240314836422507446443962794655754074984449294565277343073524230972197230260063847463446996734747157837097382513085516345) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (6772041934660784338240314836422507446443962794655754074984449294565277343073524230972197230260063847463446996734747157837097382513085516345 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (6772041934660784338240314836422507446443962794655754074984449294565277343073524230972197230260063847463446996734747157837097382513085516345 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (507731746633166814626834202873174312917591903864060485081244347145860794846198921892798353501721281242874503655724527433206724216793285036 : Int) * (6772041934660784338240314836422507446443962794655754074984449294565277343073524230972197230260063847463446996734747157837097382513085516345 : Int) = (1015463493266333629253668405746348625835183807728120970162488694291721589692397843785596707003442562485749007311449054866413448433586570072 : Int) * 1 * 6772041934660784338240314836422507446443962794655754074984449294565277343073524230972197230260063847463446996734747157837097382513085516345 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS000G029082P00LogY * q11EdgeS000G029082P00LogH0)) = N3.frac (1015463493266333629253668405746348625835183807728120970162488694291721589692397843785596707003442562485749007311449054866413448433586570072) (6772041934660784338240314836422507446443962794655754074984449294565277343073524230972197230260063847463446996734747157837097382513085516345) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2376897225031 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (32518076125835925070426969762231185125098159627192463712620823884302895406542133966067381615995898790902530171201558459471537237258720219890966249761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (77292124906846221465106707670189449794936260209358844487884600142904518691688634827126609679024756277572952071925737653300420137968036352065247808442197766967591 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (177873969479 : Int) * (1003110471239706553666776176215108001336475878544905670548655640173990996733370479385963486183548125939434022868611822230463266812772641 : Int) * (77292124906846221465106707670189449794936260209358844487884600142904518691688634827126609679024756277572952071925737653300420137968036352065247808442197766967591 : Int) = (178427241345356870819840421104410446368413001629716262174105602524789680802572329351098467802420877545278535586265647294519996825085754352600224039 : Int) * 2376897225031 * 32518076125835925070426969762231185125098159627192463712620823884302895406542133966067381615995898790902530171201558459471537237258720219890966249761 := rfl
  have hBridge31 : (q11EdgeS000G029082P00LogY * q11EdgeS000G029082P00LogP6) = N3.frac (178427241345356870819840421104410446368413001629716262174105602524789680802572329351098467802420877545278535586265647294519996825085754352600224039) (77292124906846221465106707670189449794936260209358844487884600142904518691688634827126609679024756277572952071925737653300420137968036352065247808442197766967591) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2376897225031 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2376897225031 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (5649640418360068252950961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (177873969479 : Int) * (177873969479 : Int) * (5649640418360068252950961 : Int) = (31639149018216223531441 : Int) * 2376897225031 * 2376897225031 := rfl
  have hBridge36 : (q11EdgeS000G029082P00LogY * q11EdgeS000G029082P00LogY) = N3.frac (31639149018216223531441) (5649640418360068252950961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS000G029082P00LogY ^ 2) = (q11EdgeS000G029082P00LogY * q11EdgeS000G029082P00LogY) := pow_two q11EdgeS000G029082P00LogY
  have hBridge38 : (q11EdgeS000G029082P00LogY ^ 2) = N3.frac (31639149018216223531441) (5649640418360068252950961) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (5649640418360068252950961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (5649640418360068252950961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 5649640418360068252950961 - (31639149018216223531441 : Int) * 1) * (5649640418360068252950961 : Int) = (5618001269341852029419520 : Int) * 1 * 5649640418360068252950961 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS000G029082P00LogY ^ 2)) = N3.frac (5618001269341852029419520) (5649640418360068252950961) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (77292124906846221465106707670189449794936260209358844487884600142904518691688634827126609679024756277572952071925737653300420137968036352065247808442197766967591 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (5649640418360068252950961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (76859273100930379344337970834684728113722316504596486164647087779406701012234833112398973027927351608486276494411467138542528010128987796505528764706950605701120 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (5618001269341852029419520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (178427241345356870819840421104410446368413001629716262174105602524789680802572329351098467802420877545278535586265647294519996825085754352600224039 : Int) * 5649640418360068252950961 * (76859273100930379344337970834684728113722316504596486164647087779406701012234833112398973027927351608486276494411467138542528010128987796505528764706950605701120 : Int) = (178427241345356870819840421104410446368413001629716262174105602524789680802572329351098467802420877545278535586265647294519996825085754352600224039 : Int) * 77292124906846221465106707670189449794936260209358844487884600142904518691688634827126609679024756277572952071925737653300420137968036352065247808442197766967591 * (5618001269341852029419520 : Int) := rfl
  have hBridge49 : ((q11EdgeS000G029082P00LogY * q11EdgeS000G029082P00LogP6) / ((1 : Rat) - (q11EdgeS000G029082P00LogY ^ 2))) = N3.frac (178427241345356870819840421104410446368413001629716262174105602524789680802572329351098467802420877545278535586265647294519996825085754352600224039) (76859273100930379344337970834684728113722316504596486164647087779406701012234833112398973027927351608486276494411467138542528010128987796505528764706950605701120) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (76859273100930379344337970834684728113722316504596486164647087779406701012234833112398973027927351608486276494411467138542528010128987796505528764706950605701120 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (38429636550465189672168985417342364056861158252298243082323543889703350506117416556199486513963675804243138247205733569271264005064493898252764382353475302850560 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (178427241345356870819840421104410446368413001629716262174105602524789680802572329351098467802420877545278535586265647294519996825085754352600224039 : Int) * (38429636550465189672168985417342364056861158252298243082323543889703350506117416556199486513963675804243138247205733569271264005064493898252764382353475302850560 : Int) = (178427241345356870819840421104410446368413001629716262174105602524789680802572329351098467802420877545278535586265647294519996825085754352600224039 : Int) * 1 * 76859273100930379344337970834684728113722316504596486164647087779406701012234833112398973027927351608486276494411467138542528010128987796505528764706950605701120 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS000G029082P00LogY * q11EdgeS000G029082P00LogP6) / ((1 : Rat) - (q11EdgeS000G029082P00LogY ^ 2)))) = N3.frac (178427241345356870819840421104410446368413001629716262174105602524789680802572329351098467802420877545278535586265647294519996825085754352600224039) (38429636550465189672168985417342364056861158252298243082323543889703350506117416556199486513963675804243138247205733569271264005064493898252764382353475302850560) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge60 : (q11EdgeS000G029082P00LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS000G029082P00LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS000G029082P00LogK : Rat) = N3.frac (2) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS000G029082P00LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((159673199657 : Int) * 1099511627776 - (1277385597255 : Int) * 137438953472) * (1099511627776 : Int) = (1 : Int) * 137438953472 * 1099511627776 := rfl
  have hBridge70 : (q11EdgeS000G029082P00LogUp - q11EdgeS000G029082P00LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1277385597255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1277385597255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 1099511627776 * (1277385597255 : Int) = (1 : Int) * 1099511627776 * (1277385597255 : Int) := rfl
  have hBridge76 : ((q11EdgeS000G029082P00LogUp - q11EdgeS000G029082P00LogDown) / q11EdgeS000G029082P00LogDown) = N3.frac (1) (1277385597255) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (6772041934660784338240314836422507446443962794655754074984449294565277343073524230972197230260063847463446996734747157837097382513085516345 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (38429636550465189672168985417342364056861158252298243082323543889703350506117416556199486513963675804243138247205733569271264005064493898252764382353475302850560 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (1268178006165351259181576518772298013876418222325842021716676948360210566701874746354583054960801301540023562157789207785951712167128298642341224617664684994068480 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((1015463493266333629253668405746348625835183807728120970162488694291721589692397843785596707003442562485749007311449054866413448433586570072 : Int) * 38429636550465189672168985417342364056861158252298243082323543889703350506117416556199486513963675804243138247205733569271264005064493898252764382353475302850560 - (178427241345356870819840421104410446368413001629716262174105602524789680802572329351098467802420877545278535586265647294519996825085754352600224039 : Int) * 6772041934660784338240314836422507446443962794655754074984449294565277343073524230972197230260063847463446996734747157837097382513085516345) * (1268178006165351259181576518772298013876418222325842021716676948360210566701874746354583054960801301540023562157789207785951712167128298642341224617664684994068480 : Int) = (190162506471346563237669465211082480479455298566158615608564651555169637059194728820835541578086331154006806710507934942210236455708290229548759902810434658093561 : Int) * 6772041934660784338240314836422507446443962794655754074984449294565277343073524230972197230260063847463446996734747157837097382513085516345 * 38429636550465189672168985417342364056861158252298243082323543889703350506117416556199486513963675804243138247205733569271264005064493898252764382353475302850560 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS000G029082P00LogY * q11EdgeS000G029082P00LogH0)) - ((2 : Rat) * ((q11EdgeS000G029082P00LogY * q11EdgeS000G029082P00LogP6) / ((1 : Rat) - (q11EdgeS000G029082P00LogY ^ 2))))) = N3.frac (190162506471346563237669465211082480479455298566158615608564651555169637059194728820835541578086331154006806710507934942210236455708290229548759902810434658093561) (1268178006165351259181576518772298013876418222325842021716676948360210566701874746354583054960801301540023562157789207785951712167128298642341224617664684994068480) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS000G029082P00LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (1268178006165351259181576518772298013876418222325842021716676948360210566701874746354583054960801301540023562157789207785951712167128298642341224617664684994068480 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (120942879311118246000440265538434792888299772484382822200458235584279114408671831737001710411148195413591724601534767893405123917305784095987436734930485248000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((190162506471346563237669465211082480479455298566158615608564651555169637059194728820835541578086331154006806710507934942210236455708290229548759902810434658093561 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 1268178006165351259181576518772298013876418222325842021716676948360210566701874746354583054960801301540023562157789207785951712167128298642341224617664684994068480) * (120942879311118246000440265538434792888299772484382822200458235584279114408671831737001710411148195413591724601534767893405123917305784095987436734930485248000000000000000000000 : Int) = (185797741443122758233658857161273021062390123164561330296065601301131420975454937382214826097946739155931738700020806122643547299011011312895699919225427618810007801407606476457 : Int) * 1268178006165351259181576518772298013876418222325842021716676948360210566701874746354583054960801301540023562157789207785951712167128298642341224617664684994068480 * 500000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS000G029082P00LogY * q11EdgeS000G029082P00LogH0)) - ((2 : Rat) * ((q11EdgeS000G029082P00LogY * q11EdgeS000G029082P00LogP6) / ((1 : Rat) - (q11EdgeS000G029082P00LogY ^ 2))))) + ((q11EdgeS000G029082P00LogK : Rat) * L2.lo)) = N3.frac (185797741443122758233658857161273021062390123164561330296065601301131420975454937382214826097946739155931738700020806122643547299011011312895699919225427618810007801407606476457) (120942879311118246000440265538434792888299772484382822200458235584279114408671831737001710411148195413591724601534767893405123917305784095987436734930485248000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (6772041934660784338240314836422507446443962794655754074984449294565277343073524230972197230260063847463446996734747157837097382513085516345 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (38429636550465189672168985417342364056861158252298243082323543889703350506117416556199486513963675804243138247205733569271264005064493898252764382353475302850560 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (253635601233070251836315303754459602775283644465168404343335389672042113340374949270916610992160260308004712431557841557190342433425659728468244923532936998813696 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((1015463493266333629253668405746348625835183807728120970162488694291721589692397843785596707003442562485749007311449054866413448433586570072 : Int) * 38429636550465189672168985417342364056861158252298243082323543889703350506117416556199486513963675804243138247205733569271264005064493898252764382353475302850560 + (178427241345356870819840421104410446368413001629716262174105602524789680802572329351098467802420877545278535586265647294519996825085754352600224039 : Int) * 6772041934660784338240314836422507446443962794655754074984449294565277343073524230972197230260063847463446996734747157837097382513085516345) * (253635601233070251836315303754459602775283644465168404343335389672042113340374949270916610992160260308004712431557841557190342433425659728468244923532936998813696 : Int) = (38032501294271667887119651752911317989449637931123786173334442565694625605792272987953702270364700730576353297685184665111785997685945709867843112519541254576027 : Int) * 6772041934660784338240314836422507446443962794655754074984449294565277343073524230972197230260063847463446996734747157837097382513085516345 * 38429636550465189672168985417342364056861158252298243082323543889703350506117416556199486513963675804243138247205733569271264005064493898252764382353475302850560 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS000G029082P00LogY * q11EdgeS000G029082P00LogH0)) + ((2 : Rat) * ((q11EdgeS000G029082P00LogY * q11EdgeS000G029082P00LogP6) / ((1 : Rat) - (q11EdgeS000G029082P00LogY ^ 2))))) = N3.frac (38032501294271667887119651752911317989449637931123786173334442565694625605792272987953702270364700730576353297685184665111785997685945709867843112519541254576027) (253635601233070251836315303754459602775283644465168404343335389672042113340374949270916610992160260308004712431557841557190342433425659728468244923532936998813696) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (253635601233070251836315303754459602775283644465168404343335389672042113340374949270916610992160260308004712431557841557190342433425659728468244923532936998813696 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1277385597255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1268178006165351259181576518772298013876418222325842021716676948360210566701874746354583054960801301540023562157789207785951712167128298642341224617664684994068480 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((38032501294271667887119651752911317989449637931123786173334442565694625605792272987953702270364700730576353297685184665111785997685945709867843112519541254576027 : Int) * 1277385597255 + (1 : Int) * 253635601233070251836315303754459602775283644465168404343335389672042113340374949270916610992160260308004712431557841557190342433425659728468244923532936998813696) * (1268178006165351259181576518772298013876418222325842021716676948360210566701874746354583054960801301540023562157789207785951712167128298642341224617664684994068480 : Int) = (190162506472351131282391086927507456017816407566942008556688203521346580963061952006671399755296199542434108019723286522364226042351496087804014439090610326746631 : Int) * 253635601233070251836315303754459602775283644465168404343335389672042113340374949270916610992160260308004712431557841557190342433425659728468244923532936998813696 * 1277385597255 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS000G029082P00LogY * q11EdgeS000G029082P00LogH0)) + ((2 : Rat) * ((q11EdgeS000G029082P00LogY * q11EdgeS000G029082P00LogP6) / ((1 : Rat) - (q11EdgeS000G029082P00LogY ^ 2))))) + ((q11EdgeS000G029082P00LogUp - q11EdgeS000G029082P00LogDown) / q11EdgeS000G029082P00LogDown)) = N3.frac (190162506472351131282391086927507456017816407566942008556688203521346580963061952006671399755296199542434108019723286522364226042351496087804014439090610326746631) (1268178006165351259181576518772298013876418222325842021716676948360210566701874746354583054960801301540023562157789207785951712167128298642341224617664684994068480) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS000G029082P00LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (1268178006165351259181576518772298013876418222325842021716676948360210566701874746354583054960801301540023562157789207785951712167128298642341224617664684994068480 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (120942879311118246000440265538434792888299772484382822200458235584279114408671831737001710411148195413591724601534767893405123917305784095987436734930485248000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((190162506472351131282391086927507456017816407566942008556688203521346580963061952006671399755296199542434108019723286522364226042351496087804014439090610326746631 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 1268178006165351259181576518772298013876418222325842021716676948360210566701874746354583054960801301540023562157789207785951712167128298642341224617664684994068480) * (120942879311118246000440265538434792888299772484382822200458235584279114408671831737001710411148195413591724601534767893405123917305784095987436734930485248000000000000000000000 : Int) = (185797741443218561308234088496794306887807094565616474508395121375101131129730886582135125562231027360233235913302147120647891925529144883931767687380948274054620728771510415703 : Int) * 1268178006165351259181576518772298013876418222325842021716676948360210566701874746354583054960801301540023562157789207785951712167128298642341224617664684994068480 * 250000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS000G029082P00LogY * q11EdgeS000G029082P00LogH0)) + ((2 : Rat) * ((q11EdgeS000G029082P00LogY * q11EdgeS000G029082P00LogP6) / ((1 : Rat) - (q11EdgeS000G029082P00LogY ^ 2))))) + ((q11EdgeS000G029082P00LogUp - q11EdgeS000G029082P00LogDown) / q11EdgeS000G029082P00LogDown)) + ((q11EdgeS000G029082P00LogK : Rat) * L2.hi)) = N3.frac (185797741443218561308234088496794306887807094565616474508395121375101131129730886582135125562231027360233235913302147120647891925529144883931767687380948274054620728771510415703) (120942879311118246000440265538434792888299772484382822200458235584279114408671831737001710411148195413591724601534767893405123917305784095987436734930485248000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (120942879311118246000440265538434792888299772484382822200458235584279114408671831737001710411148195413591724601534767893405123917305784095987436734930485248000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (1689117857081 : Int) * 120942879311118246000440265538434792888299772484382822200458235584279114408671831737001710411148195413591724601534767893405123917305784095987436734930485248000000000000000000000 ≤ (185797741443122758233658857161273021062390123164561330296065601301131420975454937382214826097946739155931738700020806122643547299011011312895699919225427618810007801407606476457 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 30218044018096280843583930324726877451392416726025388731434525062173036283840649363818290963495943622254957150330239573638960369151929894540976646216472716936340997275891269632 rfl
  have hInt114 : (185797741443122758233658857161273021062390123164561330296065601301131420975454937382214826097946739155931738700020806122643547299011011312895699919225427618810007801407606476457 : Int) * 1099511627776 < ((1689117857081 : Int)+1) * 120942879311118246000440265538434792888299772484382822200458235584279114408671831737001710411148195413591724601534767893405123917305784095987436734930485248000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 90724835293021965156856335213707915436907355758357433469023710522106078124831182373183419447652251791336767451204528319766163548153854201446460088714012531063659002724108730367 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS000G029082P00LogY * q11EdgeS000G029082P00LogH0)) - ((2 : Rat) * ((q11EdgeS000G029082P00LogY * q11EdgeS000G029082P00LogP6) / ((1 : Rat) - (q11EdgeS000G029082P00LogY ^ 2))))) + ((q11EdgeS000G029082P00LogK : Rat) * L2.lo))) = N3.frac (1689117857081) 1099511627776 := root129_rdn_cert (1689117857081 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (120942879311118246000440265538434792888299772484382822200458235584279114408671831737001710411148195413591724601534767893405123917305784095987436734930485248000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((1689117857083 : Int)-1) * 120942879311118246000440265538434792888299772484382822200458235584279114408671831737001710411148195413591724601534767893405123917305784095987436734930485248000000000000000000000 < (185797741443218561308234088496794306887807094565616474508395121375101131129730886582135125562231027360233235913302147120647891925529144883931767687380948274054620728771510415703 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 14611759179136160333915052187062063673273581078498551958280227324758913367022131067415078885402994257558319512676799503265654323104744369477432680080458689874813943743961366527 rfl
  have hInt118 : (185797741443218561308234088496794306887807094565616474508395121375101131129730886582135125562231027360233235913302147120647891925529144883931767687380948274054620728771510415703 : Int) * 1099511627776 ≤ (1689117857083 : Int) * 120942879311118246000440265538434792888299772484382822200458235584279114408671831737001710411148195413591724601534767893405123917305784095987436734930485248000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 106331120131982085666525213351372729215026191405884270242178008259520201041649700669586631525745201156033405088857968390139469594201039726510004054850026558125186056256038633472 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS000G029082P00LogY * q11EdgeS000G029082P00LogH0)) + ((2 : Rat) * ((q11EdgeS000G029082P00LogY * q11EdgeS000G029082P00LogP6) / ((1 : Rat) - (q11EdgeS000G029082P00LogY ^ 2))))) + ((q11EdgeS000G029082P00LogUp - q11EdgeS000G029082P00LogDown) / q11EdgeS000G029082P00LogDown)) + ((q11EdgeS000G029082P00LogK : Rat) * L2.hi))) = N3.frac (1689117857083) 1099511627776 := root129_rup_cert (1689117857083 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS000G029082P00LogPositive.lo = N3.frac (1689117857081) (1099511627776) := rfl
  have hBridge121 : q11EdgeS000G029082P00LogPositive.hi = N3.frac (1689117857083) (1099511627776) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1689117857081 : Int) * 1099511627776 = (1689117857081 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS000G029082P00LogY * q11EdgeS000G029082P00LogH0)) - ((2 : Rat) * ((q11EdgeS000G029082P00LogY * q11EdgeS000G029082P00LogP6) / ((1 : Rat) - (q11EdgeS000G029082P00LogY ^ 2))))) + ((q11EdgeS000G029082P00LogK : Rat) * L2.lo))) = q11EdgeS000G029082P00LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1689117857083 : Int) * 1099511627776 = (1689117857083 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS000G029082P00LogY * q11EdgeS000G029082P00LogH0)) + ((2 : Rat) * ((q11EdgeS000G029082P00LogY * q11EdgeS000G029082P00LogP6) / ((1 : Rat) - (q11EdgeS000G029082P00LogY ^ 2))))) + ((q11EdgeS000G029082P00LogUp - q11EdgeS000G029082P00LogDown) / q11EdgeS000G029082P00LogDown)) + ((q11EdgeS000G029082P00LogK : Rat) * L2.hi))) = q11EdgeS000G029082P00LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS000G029082P00LogValue : QI := ⟨((1689117857081 : Rat) / 1099511627776), ((1689117857083 : Rat) / 1099511627776)⟩
theorem q11EdgeS000G029082P00LogValue_exact : logI q11EdgeS000G029082P00LogArgument = q11EdgeS000G029082P00LogValue := by
  refine q11LogI082_exact q11EdgeS000G029082P00LogArgument q11EdgeS000G029082P00LogK q11EdgeS000G029082P00LogPositive q11EdgeS000G029082P00LogValue q11EdgeS000G029082P00LogK_exact q11EdgeS000G029082P00LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G029082P00LogArgument = N3.frac (116296567549528865787821986081612304573554081) (25025612580461848892700651683230752025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (25025612580461848892700651683230752025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25025612580461848892700651683230752024999999 rfl
  have hInt7 : (0 : Int) * 25025612580461848892700651683230752025000000 < (116296567549528865787821986081612304573554081 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 116296567549528865787821986081612304573554080 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS000G029082P00LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G029082P00LogPositive.lo = N3.frac (1689117857081) (1099511627776) := rfl
  have hBridge10 : q11EdgeS000G029082P00LogPositive.hi = N3.frac (1689117857083) (1099511627776) := rfl
  have hBridge11 : q11EdgeS000G029082P00LogValue.lo = N3.frac (1689117857081) (1099511627776) := rfl
  have hBridge12 : q11EdgeS000G029082P00LogValue.hi = N3.frac (1689117857083) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1689117857081 : Int) * 1099511627776 = (1689117857081 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS000G029082P00LogPositive.lo = q11EdgeS000G029082P00LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1689117857083 : Int) * 1099511627776 = (1689117857083 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS000G029082P00LogPositive.hi = q11EdgeS000G029082P00LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS000G029082P00AtanMagnitude : Rat := ((10780975246928431971759 : Rat) / 259114404550000000000)
def q11EdgeS000G029082P00AtanReduced : Rat := ((259114404550000000000 : Rat) / 10780975246928431971759)
def q11EdgeS000G029082P00AtanRatio : Rat := ((259114404550000000000 : Rat) / 10780975246928431971759)
def q11EdgeS000G029082P00AtanDown : Rat := ((13213057919 : Rat) / 549755813888)
def q11EdgeS000G029082P00AtanUp : Rat := ((26426115839 : Rat) / 1099511627776)
def q11EdgeS000G029082P00AtanIndex : Nat := 0
theorem q11EdgeS000G029082P00AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS000G029082P00AtanArgument = q11EdgeS000G029082P00AtanMagnitude := by
  have hBridge1 : q11EdgeS000G029082P00AtanArgument = N3.frac (10780975246928431971759) (259114404550000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (259114404550000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 259114404549999999999 rfl
  have hInt5 : (0 : Int) * 259114404550000000000 ≤ (10780975246928431971759 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10780975246928431971759 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS000G029082P00AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS000G029082P00AtanMagnitude = N3.frac (10780975246928431971759) (259114404550000000000) := rfl
  have hInt8 : (259114404550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (259114404550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (10780975246928431971759 : Int) * 259114404550000000000 = (10780975246928431971759 : Int) * 259114404550000000000 := rfl
  have hBridge11 : q11EdgeS000G029082P00AtanArgument = q11EdgeS000G029082P00AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS000G029082P00AtanReduced_exact : q11AtanPArg082 q11EdgeS000G029082P00AtanMagnitude = q11EdgeS000G029082P00AtanReduced := by
  have hBridge1 : q11EdgeS000G029082P00AtanMagnitude = N3.frac (10780975246928431971759) (259114404550000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (259114404550000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 259114404549999999999 rfl
  have hInt5 : (1 : Int) * 259114404550000000000 < (10780975246928431971759 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10521860842378431971758 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS000G029082P00AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (259114404550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (10780975246928431971759 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (10780975246928431971759 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 259114404550000000000 * (10780975246928431971759 : Int) = (259114404550000000000 : Int) * 1 * (10780975246928431971759 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS000G029082P00AtanMagnitude) = N3.frac (259114404550000000000) (10780975246928431971759) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS000G029082P00AtanReduced = N3.frac (259114404550000000000) (10780975246928431971759) := rfl
  have hInt14 : (10780975246928431971759 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (10780975246928431971759 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (259114404550000000000 : Int) * 10780975246928431971759 = (259114404550000000000 : Int) * 10780975246928431971759 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS000G029082P00AtanMagnitude) = q11EdgeS000G029082P00AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS000G029082P00AtanIndex_exact : atIdx q11EdgeS000G029082P00AtanReduced = q11EdgeS000G029082P00AtanIndex := by
  have hBridge1 : q11EdgeS000G029082P00AtanReduced = N3.frac (259114404550000000000) (10780975246928431971759) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (10780975246928431971759 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10780975246928431971758 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (259114404550000000000 : Int) * 8 < (1 : Int) * 10780975246928431971759 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8708060010528431971758 rfl
  have hBridge13 : q11EdgeS000G029082P00AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS000G029082P00AtanIndex]
theorem q11EdgeS000G029082P00AtanRatio_exact : (q11EdgeS000G029082P00AtanReduced - (q11EdgeS000G029082P00AtanIndex : Rat) / 4) / (1 + q11EdgeS000G029082P00AtanReduced * ((q11EdgeS000G029082P00AtanIndex : Rat) / 4)) = q11EdgeS000G029082P00AtanRatio := by
  have hBridge1 : q11EdgeS000G029082P00AtanReduced = N3.frac (259114404550000000000) (10780975246928431971759) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS000G029082P00AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS000G029082P00AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS000G029082P00AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS000G029082P00AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (10780975246928431971759 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (10780975246928431971759 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((259114404550000000000 : Int) * 1 - (0 : Int) * 10780975246928431971759) * (10780975246928431971759 : Int) = (259114404550000000000 : Int) * 10780975246928431971759 * 1 := rfl
  have hBridge16 : (q11EdgeS000G029082P00AtanReduced - ((q11EdgeS000G029082P00AtanIndex : Rat) / (4 : Rat))) = N3.frac (259114404550000000000) (10780975246928431971759) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (10780975246928431971759 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (259114404550000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 10780975246928431971759 * 1 := rfl
  have hBridge22 : (q11EdgeS000G029082P00AtanReduced * ((q11EdgeS000G029082P00AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS000G029082P00AtanReduced * ((q11EdgeS000G029082P00AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (10780975246928431971759 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (10780975246928431971759 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (259114404550000000000 : Int) * 1 * (10780975246928431971759 : Int) = (259114404550000000000 : Int) * 10780975246928431971759 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS000G029082P00AtanReduced - ((q11EdgeS000G029082P00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G029082P00AtanReduced * ((q11EdgeS000G029082P00AtanIndex : Rat) / (4 : Rat))))) = N3.frac (259114404550000000000) (10780975246928431971759) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS000G029082P00AtanRatio = N3.frac (259114404550000000000) (10780975246928431971759) := rfl
  have hInt35 : (10780975246928431971759 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (10780975246928431971759 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (259114404550000000000 : Int) * 10780975246928431971759 = (259114404550000000000 : Int) * 10780975246928431971759 := rfl
  have hBridge38 : ((q11EdgeS000G029082P00AtanReduced - ((q11EdgeS000G029082P00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G029082P00AtanReduced * ((q11EdgeS000G029082P00AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS000G029082P00AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS000G029082P00AtanDown_exact : rdn q11EdgeS000G029082P00AtanRatio = q11EdgeS000G029082P00AtanDown := by
  have hBridge1 : q11EdgeS000G029082P00AtanRatio = N3.frac (259114404550000000000) (10780975246928431971759) := rfl
  have hInt2 : 0 < (10780975246928431971759 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (26426115838 : Int) * 10780975246928431971759 ≤ (259114404550000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5038083799393921380958 rfl
  have hInt4 : (259114404550000000000 : Int) * 1099511627776 < ((26426115838 : Int)+1) * 10780975246928431971759 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5742891447534510590800 rfl
  have hBridge5 : (rdn q11EdgeS000G029082P00AtanRatio) = N3.frac (26426115838) 1099511627776 := root129_rdn_cert (26426115838 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G029082P00AtanDown = N3.frac (13213057919) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (26426115838 : Int) * 549755813888 = (13213057919 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS000G029082P00AtanRatio) = q11EdgeS000G029082P00AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS000G029082P00AtanUp_exact : rup q11EdgeS000G029082P00AtanRatio = q11EdgeS000G029082P00AtanUp := by
  have hBridge1 : q11EdgeS000G029082P00AtanRatio = N3.frac (259114404550000000000) (10780975246928431971759) := rfl
  have hInt2 : 0 < (10780975246928431971759 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((26426115839 : Int)-1) * 10780975246928431971759 < (259114404550000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5038083799393921380957 rfl
  have hInt4 : (259114404550000000000 : Int) * 1099511627776 ≤ (26426115839 : Int) * 10780975246928431971759 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5742891447534510590801 rfl
  have hBridge5 : (rup q11EdgeS000G029082P00AtanRatio) = N3.frac (26426115839) 1099511627776 := root129_rup_cert (26426115839 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G029082P00AtanUp = N3.frac (26426115839) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (26426115839 : Int) * 1099511627776 = (26426115839 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS000G029082P00AtanRatio) = q11EdgeS000G029082P00AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS000G029082P00AtanH0 : Rat := ((8736107007080774834090911152961105763803015155821152088224686188370152730545040407499722665606151106423998370726862442437 : Rat) / (3465 * 2 ^ 390))
def q11EdgeS000G029082P00AtanH1 : Rat := ((9633634041656314254053106046264853996628566995834041817986745281079696933937277649998539240803643 : Rat) / (3465 * 2 ^ 312))
def q11EdgeS000G029082P00AtanH2 : Rat := ((19123750525883199875967934665048062880125071795921560696705252220592395717 : Rat) / (3465 * 2 ^ 234))
def q11EdgeS000G029082P00AtanH3 : Rat := ((9038980392506336772525510776199526101969007545919 : Rat) / (693 * 2 ^ 156))
def q11EdgeS000G029082P00AtanH4 : Rat := ((3322974739844092592946935 : Rat) / (99 * 2 ^ 78))
def q11EdgeS000G029082P00AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G029082P00AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G029082P00AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G029082P00AtanP1 : Rat := ((174584899570848610561 : Rat) / (1 * 2 ^ 78))
def q11EdgeS000G029082P00AtanP2 : Rat := ((30479887158163295364033172857424240734721 : Rat) / (1 * 2 ^ 156))
def q11EdgeS000G029082P00AtanP3 : Rat := ((5321328038438737180930483723270341887595917554914860639988481 : Rat) / (1 * 2 ^ 234))
def q11EdgeS000G029082P00AtanP4 : Rat := ((929023521174367765502337946301913286699903308650705475270520929536790613894947841 : Rat) / (1 * 2 ^ 312))
def q11EdgeS000G029082P00AtanP5 : Rat := ((162193478143183143969956956563622839508774090379093886395152846391178724339744572704370254452416748801 : Rat) / (1 * 2 ^ 390))
def q11EdgeS000G029082P00AtanP6 : Rat := ((28316532092674258368589414245013034691052861312680163129157616587609035447431785787758259170109884361991081040575812687361 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS000G029082P00AtanH6_exact : hsum (-q11EdgeS000G029082P00AtanDown ^ 2) 6 0 = q11EdgeS000G029082P00AtanH6 := by
  have hBridge1 : q11EdgeS000G029082P00AtanDown = N3.frac (13213057919) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (13213057919 : Int) * (13213057919 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (174584899570848610561 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G029082P00AtanDown * q11EdgeS000G029082P00AtanDown) = N3.frac (174584899570848610561) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G029082P00AtanDown ^ 2) = (q11EdgeS000G029082P00AtanDown * q11EdgeS000G029082P00AtanDown) := pow_two q11EdgeS000G029082P00AtanDown
  have hBridge8 : (q11EdgeS000G029082P00AtanDown ^ 2) = N3.frac (174584899570848610561) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G029082P00AtanDown ^ 2)) = N3.frac (-174584899570848610561) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (174584899570848610561) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G029082P00AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS000G029082P00AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS000G029082P00AtanH5_exact : hsum (-q11EdgeS000G029082P00AtanDown ^ 2) 5 1 = q11EdgeS000G029082P00AtanH5 := by
  have hBridge1 : q11EdgeS000G029082P00AtanDown = N3.frac (13213057919) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (13213057919 : Int) * (13213057919 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (174584899570848610561 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G029082P00AtanDown * q11EdgeS000G029082P00AtanDown) = N3.frac (174584899570848610561) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G029082P00AtanDown ^ 2) = (q11EdgeS000G029082P00AtanDown * q11EdgeS000G029082P00AtanDown) := pow_two q11EdgeS000G029082P00AtanDown
  have hBridge8 : (q11EdgeS000G029082P00AtanDown ^ 2) = N3.frac (174584899570848610561) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G029082P00AtanDown ^ 2)) = N3.frac (-174584899570848610561) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (174584899570848610561) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G029082P00AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G029082P00AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-174584899570848610561 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS000G029082P00AtanDown ^ 2)) * q11EdgeS000G029082P00AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G029082P00AtanDown ^ 2)) * q11EdgeS000G029082P00AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G029082P00AtanDown ^ 2)) * q11EdgeS000G029082P00AtanH6)) = q11EdgeS000G029082P00AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G029082P00AtanDown ^ 2) 5 0 q11EdgeS000G029082P00AtanH6 q11EdgeS000G029082P00AtanH5 q11EdgeS000G029082P00AtanH6_exact hBridge33
private theorem root158SharedFracBridge_97c0770dd413ba5e : q11EdgeS000G029082P00AtanH4 = N3.frac (3322974739844092592946935) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS000G029082P00AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G029082P00AtanH4_exact : hsum (-q11EdgeS000G029082P00AtanDown ^ 2) 4 2 = q11EdgeS000G029082P00AtanH4 := by
  have hBridge1 : q11EdgeS000G029082P00AtanDown = N3.frac (13213057919) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (13213057919 : Int) * (13213057919 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (174584899570848610561 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G029082P00AtanDown * q11EdgeS000G029082P00AtanDown) = N3.frac (174584899570848610561) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G029082P00AtanDown ^ 2) = (q11EdgeS000G029082P00AtanDown * q11EdgeS000G029082P00AtanDown) := pow_two q11EdgeS000G029082P00AtanDown
  have hBridge8 : (q11EdgeS000G029082P00AtanDown ^ 2) = N3.frac (174584899570848610561) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G029082P00AtanDown ^ 2)) = N3.frac (-174584899570848610561) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (174584899570848610561) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G029082P00AtanH4 = N3.frac (3322974739844092592946935) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_97c0770dd413ba5e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G029082P00AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-174584899570848610561 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-174584899570848610561 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS000G029082P00AtanDown ^ 2)) * q11EdgeS000G029082P00AtanH5) = N3.frac (-174584899570848610561) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-174584899570848610561 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3322974739844092592946935 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G029082P00AtanDown ^ 2)) * q11EdgeS000G029082P00AtanH5)) = N3.frac (3322974739844092592946935) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3322974739844092592946935 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3322974739844092592946935 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G029082P00AtanDown ^ 2)) * q11EdgeS000G029082P00AtanH5)) = q11EdgeS000G029082P00AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G029082P00AtanDown ^ 2) 4 1 q11EdgeS000G029082P00AtanH5 q11EdgeS000G029082P00AtanH4 q11EdgeS000G029082P00AtanH5_exact hBridge33
private theorem root158SharedFracBridge_0b453d2ee42fea7b : q11EdgeS000G029082P00AtanH3 = N3.frac (9038980392506336772525510776199526101969007545919) (((693 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS000G029082P00AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G029082P00AtanH3_exact : hsum (-q11EdgeS000G029082P00AtanDown ^ 2) 3 3 = q11EdgeS000G029082P00AtanH3 := by
  have hBridge1 : q11EdgeS000G029082P00AtanDown = N3.frac (13213057919) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (13213057919 : Int) * (13213057919 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (174584899570848610561 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G029082P00AtanDown * q11EdgeS000G029082P00AtanDown) = N3.frac (174584899570848610561) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G029082P00AtanDown ^ 2) = (q11EdgeS000G029082P00AtanDown * q11EdgeS000G029082P00AtanDown) := pow_two q11EdgeS000G029082P00AtanDown
  have hBridge8 : (q11EdgeS000G029082P00AtanDown ^ 2) = N3.frac (174584899570848610561) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G029082P00AtanDown ^ 2)) = N3.frac (-174584899570848610561) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (174584899570848610561) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G029082P00AtanH3 = N3.frac (9038980392506336772525510776199526101969007545919) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_0b453d2ee42fea7b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G029082P00AtanH4 = N3.frac (3322974739844092592946935) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_97c0770dd413ba5e
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-174584899570848610561 : Int) * (3322974739844092592946935 : Int) * (((99 * 2 ^ 156 : Nat) : Int) : Int) = (-580141211232147694255589461782154593153580535 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G029082P00AtanDown ^ 2)) * q11EdgeS000G029082P00AtanH4) = N3.frac (-580141211232147694255589461782154593153580535) (((99 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 156 : Nat) : Int) + (-580141211232147694255589461782154593153580535 : Int) * 7) * (((693 * 2 ^ 156 : Nat) : Int) : Int) = (9038980392506336772525510776199526101969007545919 : Int) * 7 * ((99 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G029082P00AtanDown ^ 2)) * q11EdgeS000G029082P00AtanH4)) = N3.frac (9038980392506336772525510776199526101969007545919) (((693 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (9038980392506336772525510776199526101969007545919 : Int) * ((693 * 2 ^ 156 : Nat) : Int) = (9038980392506336772525510776199526101969007545919 : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G029082P00AtanDown ^ 2)) * q11EdgeS000G029082P00AtanH4)) = q11EdgeS000G029082P00AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G029082P00AtanDown ^ 2) 3 2 q11EdgeS000G029082P00AtanH4 q11EdgeS000G029082P00AtanH3 q11EdgeS000G029082P00AtanH4_exact hBridge33
private theorem root158SharedFracBridge_aaab5df370296509 : q11EdgeS000G029082P00AtanH2 = N3.frac (19123750525883199875967934665048062880125071795921560696705252220592395717) (((3465 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS000G029082P00AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G029082P00AtanH2_exact : hsum (-q11EdgeS000G029082P00AtanDown ^ 2) 2 4 = q11EdgeS000G029082P00AtanH2 := by
  have hBridge1 : q11EdgeS000G029082P00AtanDown = N3.frac (13213057919) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (13213057919 : Int) * (13213057919 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (174584899570848610561 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G029082P00AtanDown * q11EdgeS000G029082P00AtanDown) = N3.frac (174584899570848610561) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G029082P00AtanDown ^ 2) = (q11EdgeS000G029082P00AtanDown * q11EdgeS000G029082P00AtanDown) := pow_two q11EdgeS000G029082P00AtanDown
  have hBridge8 : (q11EdgeS000G029082P00AtanDown ^ 2) = N3.frac (174584899570848610561) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G029082P00AtanDown ^ 2)) = N3.frac (-174584899570848610561) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (174584899570848610561) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G029082P00AtanH2 = N3.frac (19123750525883199875967934665048062880125071795921560696705252220592395717) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_aaab5df370296509
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G029082P00AtanH3 = N3.frac (9038980392506336772525510776199526101969007545919) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_0b453d2ee42fea7b
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-174584899570848610561 : Int) * (9038980392506336772525510776199526101969007545919 : Int) * (((693 * 2 ^ 234 : Nat) : Int) : Int) = (-1578069484048588560241717036770334813880454986950166841052985555850559 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G029082P00AtanDown ^ 2)) * q11EdgeS000G029082P00AtanH3) = N3.frac (-1578069484048588560241717036770334813880454986950166841052985555850559) (((693 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 234 : Nat) : Int) + (-1578069484048588560241717036770334813880454986950166841052985555850559 : Int) * 5) * (((3465 * 2 ^ 234 : Nat) : Int) : Int) = (19123750525883199875967934665048062880125071795921560696705252220592395717 : Int) * 5 * ((693 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G029082P00AtanDown ^ 2)) * q11EdgeS000G029082P00AtanH3)) = N3.frac (19123750525883199875967934665048062880125071795921560696705252220592395717) (((3465 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (19123750525883199875967934665048062880125071795921560696705252220592395717 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) = (19123750525883199875967934665048062880125071795921560696705252220592395717 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G029082P00AtanDown ^ 2)) * q11EdgeS000G029082P00AtanH3)) = q11EdgeS000G029082P00AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G029082P00AtanDown ^ 2) 2 3 q11EdgeS000G029082P00AtanH3 q11EdgeS000G029082P00AtanH2 q11EdgeS000G029082P00AtanH3_exact hBridge33
private theorem root158SharedFracBridge_d324ae1b717288df : q11EdgeS000G029082P00AtanH1 = N3.frac (9633634041656314254053106046264853996628566995834041817986745281079696933937277649998539240803643) (((3465 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS000G029082P00AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G029082P00AtanH1_exact : hsum (-q11EdgeS000G029082P00AtanDown ^ 2) 1 5 = q11EdgeS000G029082P00AtanH1 := by
  have hBridge1 : q11EdgeS000G029082P00AtanDown = N3.frac (13213057919) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (13213057919 : Int) * (13213057919 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (174584899570848610561 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G029082P00AtanDown * q11EdgeS000G029082P00AtanDown) = N3.frac (174584899570848610561) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G029082P00AtanDown ^ 2) = (q11EdgeS000G029082P00AtanDown * q11EdgeS000G029082P00AtanDown) := pow_two q11EdgeS000G029082P00AtanDown
  have hBridge8 : (q11EdgeS000G029082P00AtanDown ^ 2) = N3.frac (174584899570848610561) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G029082P00AtanDown ^ 2)) = N3.frac (-174584899570848610561) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (174584899570848610561) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G029082P00AtanH1 = N3.frac (9633634041656314254053106046264853996628566995834041817986745281079696933937277649998539240803643) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_d324ae1b717288df
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G029082P00AtanH2 = N3.frac (19123750525883199875967934665048062880125071795921560696705252220592395717) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_aaab5df370296509
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-174584899570848610561 : Int) * (19123750525883199875967934665048062880125071795921560696705252220592395717 : Int) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (-3338718064979281752558292117304957926603798392262671422758847961958469487096706550371737367237 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G029082P00AtanDown ^ 2)) * q11EdgeS000G029082P00AtanH2) = N3.frac (-3338718064979281752558292117304957926603798392262671422758847961958469487096706550371737367237) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) + (-3338718064979281752558292117304957926603798392262671422758847961958469487096706550371737367237 : Int) * 3) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (9633634041656314254053106046264853996628566995834041817986745281079696933937277649998539240803643 : Int) * 3 * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G029082P00AtanDown ^ 2)) * q11EdgeS000G029082P00AtanH2)) = N3.frac (9633634041656314254053106046264853996628566995834041817986745281079696933937277649998539240803643) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (9633634041656314254053106046264853996628566995834041817986745281079696933937277649998539240803643 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) = (9633634041656314254053106046264853996628566995834041817986745281079696933937277649998539240803643 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G029082P00AtanDown ^ 2)) * q11EdgeS000G029082P00AtanH2)) = q11EdgeS000G029082P00AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G029082P00AtanDown ^ 2) 1 4 q11EdgeS000G029082P00AtanH2 q11EdgeS000G029082P00AtanH1 q11EdgeS000G029082P00AtanH2_exact hBridge33
private theorem root158SharedFracBridge_73bc412385a765aa : q11EdgeS000G029082P00AtanH0 = N3.frac (8736107007080774834090911152961105763803015155821152088224686188370152730545040407499722665606151106423998370726862442437) (((3465 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS000G029082P00AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G029082P00AtanH0_exact : hsum (-q11EdgeS000G029082P00AtanDown ^ 2) 0 6 = q11EdgeS000G029082P00AtanH0 := by
  have hBridge1 : q11EdgeS000G029082P00AtanDown = N3.frac (13213057919) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (13213057919 : Int) * (13213057919 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (174584899570848610561 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G029082P00AtanDown * q11EdgeS000G029082P00AtanDown) = N3.frac (174584899570848610561) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G029082P00AtanDown ^ 2) = (q11EdgeS000G029082P00AtanDown * q11EdgeS000G029082P00AtanDown) := pow_two q11EdgeS000G029082P00AtanDown
  have hBridge8 : (q11EdgeS000G029082P00AtanDown ^ 2) = N3.frac (174584899570848610561) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G029082P00AtanDown ^ 2)) = N3.frac (-174584899570848610561) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (174584899570848610561) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G029082P00AtanH0 = N3.frac (8736107007080774834090911152961105763803015155821152088224686188370152730545040407499722665606151106423998370726862442437) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_73bc412385a765aa
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G029082P00AtanH1 = N3.frac (9633634041656314254053106046264853996628566995834041817986745281079696933937277649998539240803643) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_d324ae1b717288df
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-174584899570848610561 : Int) * (9633634041656314254053106046264853996628566995834041817986745281079696933937277649998539240803643 : Int) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (-1681887031664876024088779646742033611467824797265364859527356955378529502181017687505019077127786081279452403577073723 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G029082P00AtanDown ^ 2)) * q11EdgeS000G029082P00AtanH1) = N3.frac (-1681887031664876024088779646742033611467824797265364859527356955378529502181017687505019077127786081279452403577073723) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) + (-1681887031664876024088779646742033611467824797265364859527356955378529502181017687505019077127786081279452403577073723 : Int) * 1) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (8736107007080774834090911152961105763803015155821152088224686188370152730545040407499722665606151106423998370726862442437 : Int) * 1 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G029082P00AtanDown ^ 2)) * q11EdgeS000G029082P00AtanH1)) = N3.frac (8736107007080774834090911152961105763803015155821152088224686188370152730545040407499722665606151106423998370726862442437) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8736107007080774834090911152961105763803015155821152088224686188370152730545040407499722665606151106423998370726862442437 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) = (8736107007080774834090911152961105763803015155821152088224686188370152730545040407499722665606151106423998370726862442437 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G029082P00AtanDown ^ 2)) * q11EdgeS000G029082P00AtanH1)) = q11EdgeS000G029082P00AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G029082P00AtanDown ^ 2) 0 5 q11EdgeS000G029082P00AtanH1 q11EdgeS000G029082P00AtanH0 q11EdgeS000G029082P00AtanH1_exact hBridge33
theorem q11EdgeS000G029082P00AtanP0_exact : (q11EdgeS000G029082P00AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS000G029082P00AtanP0 := by
  have hBridge1 : q11EdgeS000G029082P00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G029082P00AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_1b14356af72c46ab : q11EdgeS000G029082P00AtanP1 = N3.frac (174584899570848610561) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS000G029082P00AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G029082P00AtanP1_exact : (q11EdgeS000G029082P00AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS000G029082P00AtanP1 := by
  have hBridge1 : q11EdgeS000G029082P00AtanP1 = N3.frac (174584899570848610561) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_1b14356af72c46ab
  have hBridge2 : q11EdgeS000G029082P00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G029082P00AtanDown = N3.frac (13213057919) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (13213057919 : Int) * (13213057919 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (174584899570848610561 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G029082P00AtanDown * q11EdgeS000G029082P00AtanDown) = N3.frac (174584899570848610561) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G029082P00AtanDown ^ 2) = (q11EdgeS000G029082P00AtanDown * q11EdgeS000G029082P00AtanDown) := pow_two q11EdgeS000G029082P00AtanDown
  have hBridge10 : (q11EdgeS000G029082P00AtanDown ^ 2) = N3.frac (174584899570848610561) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (174584899570848610561 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (174584899570848610561 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G029082P00AtanP0 * (q11EdgeS000G029082P00AtanDown ^ 2)) = N3.frac (174584899570848610561) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (174584899570848610561 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (174584899570848610561 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G029082P00AtanP0 * (q11EdgeS000G029082P00AtanDown ^ 2)) = q11EdgeS000G029082P00AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G029082P00AtanDown ^ 2) 0 q11EdgeS000G029082P00AtanP0 q11EdgeS000G029082P00AtanP1 q11EdgeS000G029082P00AtanP0_exact hBridge19
private theorem root158SharedFracBridge_565793f6410f25f3 : q11EdgeS000G029082P00AtanP2 = N3.frac (30479887158163295364033172857424240734721) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS000G029082P00AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G029082P00AtanP2_exact : (q11EdgeS000G029082P00AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS000G029082P00AtanP2 := by
  have hBridge1 : q11EdgeS000G029082P00AtanP2 = N3.frac (30479887158163295364033172857424240734721) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_565793f6410f25f3
  have hBridge2 : q11EdgeS000G029082P00AtanP1 = N3.frac (174584899570848610561) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_1b14356af72c46ab
  have hBridge3 : q11EdgeS000G029082P00AtanDown = N3.frac (13213057919) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (13213057919 : Int) * (13213057919 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (174584899570848610561 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G029082P00AtanDown * q11EdgeS000G029082P00AtanDown) = N3.frac (174584899570848610561) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G029082P00AtanDown ^ 2) = (q11EdgeS000G029082P00AtanDown * q11EdgeS000G029082P00AtanDown) := pow_two q11EdgeS000G029082P00AtanDown
  have hBridge10 : (q11EdgeS000G029082P00AtanDown ^ 2) = N3.frac (174584899570848610561) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (174584899570848610561 : Int) * (174584899570848610561 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (30479887158163295364033172857424240734721 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G029082P00AtanP1 * (q11EdgeS000G029082P00AtanDown ^ 2)) = N3.frac (30479887158163295364033172857424240734721) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (30479887158163295364033172857424240734721 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (30479887158163295364033172857424240734721 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G029082P00AtanP1 * (q11EdgeS000G029082P00AtanDown ^ 2)) = q11EdgeS000G029082P00AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G029082P00AtanDown ^ 2) 1 q11EdgeS000G029082P00AtanP1 q11EdgeS000G029082P00AtanP2 q11EdgeS000G029082P00AtanP1_exact hBridge19
private theorem root158SharedFracBridge_1e7c1957854cbc8b : q11EdgeS000G029082P00AtanP3 = N3.frac (5321328038438737180930483723270341887595917554914860639988481) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS000G029082P00AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G029082P00AtanP3_exact : (q11EdgeS000G029082P00AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS000G029082P00AtanP3 := by
  have hBridge1 : q11EdgeS000G029082P00AtanP3 = N3.frac (5321328038438737180930483723270341887595917554914860639988481) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_1e7c1957854cbc8b
  have hBridge2 : q11EdgeS000G029082P00AtanP2 = N3.frac (30479887158163295364033172857424240734721) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_565793f6410f25f3
  have hBridge3 : q11EdgeS000G029082P00AtanDown = N3.frac (13213057919) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (13213057919 : Int) * (13213057919 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (174584899570848610561 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G029082P00AtanDown * q11EdgeS000G029082P00AtanDown) = N3.frac (174584899570848610561) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G029082P00AtanDown ^ 2) = (q11EdgeS000G029082P00AtanDown * q11EdgeS000G029082P00AtanDown) := pow_two q11EdgeS000G029082P00AtanDown
  have hBridge10 : (q11EdgeS000G029082P00AtanDown ^ 2) = N3.frac (174584899570848610561) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (30479887158163295364033172857424240734721 : Int) * (174584899570848610561 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (5321328038438737180930483723270341887595917554914860639988481 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G029082P00AtanP2 * (q11EdgeS000G029082P00AtanDown ^ 2)) = N3.frac (5321328038438737180930483723270341887595917554914860639988481) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (5321328038438737180930483723270341887595917554914860639988481 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (5321328038438737180930483723270341887595917554914860639988481 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G029082P00AtanP2 * (q11EdgeS000G029082P00AtanDown ^ 2)) = q11EdgeS000G029082P00AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G029082P00AtanDown ^ 2) 2 q11EdgeS000G029082P00AtanP2 q11EdgeS000G029082P00AtanP3 q11EdgeS000G029082P00AtanP2_exact hBridge19
private theorem root158SharedFracBridge_ad91f721400b4f91 : q11EdgeS000G029082P00AtanP4 = N3.frac (929023521174367765502337946301913286699903308650705475270520929536790613894947841) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS000G029082P00AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G029082P00AtanP4_exact : (q11EdgeS000G029082P00AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS000G029082P00AtanP4 := by
  have hBridge1 : q11EdgeS000G029082P00AtanP4 = N3.frac (929023521174367765502337946301913286699903308650705475270520929536790613894947841) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_ad91f721400b4f91
  have hBridge2 : q11EdgeS000G029082P00AtanP3 = N3.frac (5321328038438737180930483723270341887595917554914860639988481) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_1e7c1957854cbc8b
  have hBridge3 : q11EdgeS000G029082P00AtanDown = N3.frac (13213057919) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (13213057919 : Int) * (13213057919 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (174584899570848610561 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G029082P00AtanDown * q11EdgeS000G029082P00AtanDown) = N3.frac (174584899570848610561) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G029082P00AtanDown ^ 2) = (q11EdgeS000G029082P00AtanDown * q11EdgeS000G029082P00AtanDown) := pow_two q11EdgeS000G029082P00AtanDown
  have hBridge10 : (q11EdgeS000G029082P00AtanDown ^ 2) = N3.frac (174584899570848610561) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (5321328038438737180930483723270341887595917554914860639988481 : Int) * (174584899570848610561 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (929023521174367765502337946301913286699903308650705475270520929536790613894947841 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G029082P00AtanP3 * (q11EdgeS000G029082P00AtanDown ^ 2)) = N3.frac (929023521174367765502337946301913286699903308650705475270520929536790613894947841) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (929023521174367765502337946301913286699903308650705475270520929536790613894947841 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (929023521174367765502337946301913286699903308650705475270520929536790613894947841 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G029082P00AtanP3 * (q11EdgeS000G029082P00AtanDown ^ 2)) = q11EdgeS000G029082P00AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G029082P00AtanDown ^ 2) 3 q11EdgeS000G029082P00AtanP3 q11EdgeS000G029082P00AtanP4 q11EdgeS000G029082P00AtanP3_exact hBridge19
private theorem root158SharedFracBridge_c3a8c54bb65a9ed5 : q11EdgeS000G029082P00AtanP5 = N3.frac (162193478143183143969956956563622839508774090379093886395152846391178724339744572704370254452416748801) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS000G029082P00AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G029082P00AtanP5_exact : (q11EdgeS000G029082P00AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS000G029082P00AtanP5 := by
  have hBridge1 : q11EdgeS000G029082P00AtanP5 = N3.frac (162193478143183143969956956563622839508774090379093886395152846391178724339744572704370254452416748801) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_c3a8c54bb65a9ed5
  have hBridge2 : q11EdgeS000G029082P00AtanP4 = N3.frac (929023521174367765502337946301913286699903308650705475270520929536790613894947841) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_ad91f721400b4f91
  have hBridge3 : q11EdgeS000G029082P00AtanDown = N3.frac (13213057919) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (13213057919 : Int) * (13213057919 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (174584899570848610561 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G029082P00AtanDown * q11EdgeS000G029082P00AtanDown) = N3.frac (174584899570848610561) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G029082P00AtanDown ^ 2) = (q11EdgeS000G029082P00AtanDown * q11EdgeS000G029082P00AtanDown) := pow_two q11EdgeS000G029082P00AtanDown
  have hBridge10 : (q11EdgeS000G029082P00AtanDown ^ 2) = N3.frac (174584899570848610561) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (929023521174367765502337946301913286699903308650705475270520929536790613894947841 : Int) * (174584899570848610561 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (162193478143183143969956956563622839508774090379093886395152846391178724339744572704370254452416748801 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G029082P00AtanP4 * (q11EdgeS000G029082P00AtanDown ^ 2)) = N3.frac (162193478143183143969956956563622839508774090379093886395152846391178724339744572704370254452416748801) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (162193478143183143969956956563622839508774090379093886395152846391178724339744572704370254452416748801 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (162193478143183143969956956563622839508774090379093886395152846391178724339744572704370254452416748801 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G029082P00AtanP4 * (q11EdgeS000G029082P00AtanDown ^ 2)) = q11EdgeS000G029082P00AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G029082P00AtanDown ^ 2) 4 q11EdgeS000G029082P00AtanP4 q11EdgeS000G029082P00AtanP5 q11EdgeS000G029082P00AtanP4_exact hBridge19
private theorem root158SharedFracBridge_253ca4b0d45c5651 : q11EdgeS000G029082P00AtanP6 = N3.frac (28316532092674258368589414245013034691052861312680163129157616587609035447431785787758259170109884361991081040575812687361) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS000G029082P00AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G029082P00AtanP6_exact : (q11EdgeS000G029082P00AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS000G029082P00AtanP6 := by
  have hBridge1 : q11EdgeS000G029082P00AtanP6 = N3.frac (28316532092674258368589414245013034691052861312680163129157616587609035447431785787758259170109884361991081040575812687361) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_253ca4b0d45c5651
  have hBridge2 : q11EdgeS000G029082P00AtanP5 = N3.frac (162193478143183143969956956563622839508774090379093886395152846391178724339744572704370254452416748801) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_c3a8c54bb65a9ed5
  have hBridge3 : q11EdgeS000G029082P00AtanDown = N3.frac (13213057919) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (13213057919 : Int) * (13213057919 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (174584899570848610561 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G029082P00AtanDown * q11EdgeS000G029082P00AtanDown) = N3.frac (174584899570848610561) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G029082P00AtanDown ^ 2) = (q11EdgeS000G029082P00AtanDown * q11EdgeS000G029082P00AtanDown) := pow_two q11EdgeS000G029082P00AtanDown
  have hBridge10 : (q11EdgeS000G029082P00AtanDown ^ 2) = N3.frac (174584899570848610561) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (162193478143183143969956956563622839508774090379093886395152846391178724339744572704370254452416748801 : Int) * (174584899570848610561 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (28316532092674258368589414245013034691052861312680163129157616587609035447431785787758259170109884361991081040575812687361 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G029082P00AtanP5 * (q11EdgeS000G029082P00AtanDown ^ 2)) = N3.frac (28316532092674258368589414245013034691052861312680163129157616587609035447431785787758259170109884361991081040575812687361) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (28316532092674258368589414245013034691052861312680163129157616587609035447431785787758259170109884361991081040575812687361 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (28316532092674258368589414245013034691052861312680163129157616587609035447431785787758259170109884361991081040575812687361 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G029082P00AtanP5 * (q11EdgeS000G029082P00AtanDown ^ 2)) = q11EdgeS000G029082P00AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G029082P00AtanDown ^ 2) 5 q11EdgeS000G029082P00AtanP5 q11EdgeS000G029082P00AtanP6 q11EdgeS000G029082P00AtanP5_exact hBridge19
def q11EdgeS000G029082P00AtanSeries : QI := ⟨((453528201565719750488674093908369339776435677483520557440221214074206845720270481054493008294870255628608879893665814412778707527150504231034094583388009481 : Rat) / (45045 * 2 ^ 507)), ((453528201582885175716972978226106058829983681016398479331819788497581894853258137517848636965703122972196211813375948797665043961711925955278544668818181111 : Rat) / (45045 * 2 ^ 507))⟩
def q11EdgeS000G029082P00AtanShifted : QI := ⟨((453528201565719750488674093908369339776435677483520557440221214074206845720270481054493008294870255628608879893665814412778707527150504231034094583388009481 : Rat) / (45045 * 2 ^ 507)), ((453528201582885175716972978226106058829983681016398479331819788497581894853258137517848636965703122972196211813375948797665043961711925955278544668818181111 : Rat) / (45045 * 2 ^ 507))⟩
def q11EdgeS000G029082P00AtanPositive : QI := ⟨((556812843529635446446388757046539382286828810135201788230219680588595734834731292301581706544688276041617395886685867539356772457632926104847226781154803226330961175101221 : Rat) / (859165191650390625 * 2 ^ 507)), ((556812843529962850951597093065571918102941027974724749128257051358865917546066351785222862753882916185038686260628341144523356824887908585837731475729925915563897985712347 : Rat) / (859165191650390625 * 2 ^ 507))⟩
def q11EdgeS000G029082P00AtanValue : QI := ⟨((1700687796951 : Rat) / 1099511627776), ((1700687796953 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_d0704c3c55f84ccb : q11EdgeS000G029082P00AtanSeries.lo = N3.frac (453528201565719750488674093908369339776435677483520557440221214074206845720270481054493008294870255628608879893665814412778707527150504231034094583388009481) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G029082P00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_02be1f81b9e80ff2 : q11EdgeS000G029082P00AtanSeries.hi = N3.frac (453528201582885175716972978226106058829983681016398479331819788497581894853258137517848636965703122972196211813375948797665043961711925955278544668818181111) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G029082P00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G029082P00AtanSeries_exact : atser q11EdgeS000G029082P00AtanRatio = q11EdgeS000G029082P00AtanSeries := by
  refine q11Atser082_exact q11EdgeS000G029082P00AtanRatio q11EdgeS000G029082P00AtanDown q11EdgeS000G029082P00AtanUp q11EdgeS000G029082P00AtanH0 q11EdgeS000G029082P00AtanP6 q11EdgeS000G029082P00AtanSeries
    q11EdgeS000G029082P00AtanDown_exact q11EdgeS000G029082P00AtanUp_exact q11EdgeS000G029082P00AtanH0_exact q11EdgeS000G029082P00AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G029082P00AtanDown = N3.frac (13213057919) (549755813888) := rfl
  have hBridge5 : q11EdgeS000G029082P00AtanUp = N3.frac (26426115839) (1099511627776) := rfl
  have hBridge6 : q11EdgeS000G029082P00AtanH0 = N3.frac (8736107007080774834090911152961105763803015155821152088224686188370152730545040407499722665606151106423998370726862442437) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_73bc412385a765aa
  have hBridge7 : q11EdgeS000G029082P00AtanP6 = N3.frac (28316532092674258368589414245013034691052861312680163129157616587609035447431785787758259170109884361991081040575812687361) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_253ca4b0d45c5651
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt10 : (0 : Int) * 549755813888 ≤ (13213057919 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 13213057919 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS000G029082P00AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (13213057919 : Int) * (8736107007080774834090911152961105763803015155821152088224686188370152730545040407499722665606151106423998370726862442437 : Int) * (((3465 * 2 ^ 429 : Nat) : Int) : Int) = (115430687871140020994240824775558158811413972960699692547020576492534172239567619342489197557091143811846223443975667581065884508603 : Int) * 549755813888 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS000G029082P00AtanDown * q11EdgeS000G029082P00AtanH0) = N3.frac (115430687871140020994240824775558158811413972960699692547020576492534172239567619342489197557091143811846223443975667581065884508603) (((3465 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (13213057919 : Int) * (28316532092674258368589414245013034691052861312680163129157616587609035447431785787758259170109884361991081040575812687361 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (374147978605727251424542380749640884282837727615117364547927865652073323094640265415250919585274775669380515950551002148595932261759 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS000G029082P00AtanDown * q11EdgeS000G029082P00AtanP6) = N3.frac (374147978605727251424542380749640884282837727615117364547927865652073323094640265415250919585274775669380515950551002148595932261759) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (374147978605727251424542380749640884282837727615117364547927865652073323094640265415250919585274775669380515950551002148595932261759 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (374147978605727251424542380749640884282837727615117364547927865652073323094640265415250919585274775669380515950551002148595932261759 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS000G029082P00AtanDown * q11EdgeS000G029082P00AtanP6) / (13 : Rat)) = N3.frac (374147978605727251424542380749640884282837727615117364547927865652073323094640265415250919585274775669380515950551002148595932261759) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((115430687871140020994240824775558158811413972960699692547020576492534172239567619342489197557091143811846223443975667581065884508603 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (374147978605727251424542380749640884282837727615117364547927865652073323094640265415250919585274775669380515950551002148595932261759 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (453528201565719750488674093908369339776435677483520557440221214074206845720270481054493008294870255628608879893665814412778707527150504231034094583388009481 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS000G029082P00AtanDown * q11EdgeS000G029082P00AtanH0) - ((q11EdgeS000G029082P00AtanDown * q11EdgeS000G029082P00AtanP6) / (13 : Rat))) = N3.frac (453528201565719750488674093908369339776435677483520557440221214074206845720270481054493008294870255628608879893665814412778707527150504231034094583388009481) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((115430687871140020994240824775558158811413972960699692547020576492534172239567619342489197557091143811846223443975667581065884508603 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (374147978605727251424542380749640884282837727615117364547927865652073323094640265415250919585274775669380515950551002148595932261759 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (453528201565719750491266939400107029628807756182115568768301279526579609056587621163461876423916112667936568766391768608167514502687822675923864393961999351 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS000G029082P00AtanDown * q11EdgeS000G029082P00AtanH0) + ((q11EdgeS000G029082P00AtanDown * q11EdgeS000G029082P00AtanP6) / (13 : Rat))) = N3.frac (453528201565719750491266939400107029628807756182115568768301279526579609056587621163461876423916112667936568766391768608167514502687822675923864393961999351) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((26426115839 : Int) * 549755813888 - (13213057919 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge43 : (q11EdgeS000G029082P00AtanUp - q11EdgeS000G029082P00AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((453528201565719750491266939400107029628807756182115568768301279526579609056587621163461876423916112667936568766391768608167514502687822675923864393961999351 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 507 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (453528201582885175716972978226106058829983681016398479331819788497581894853258137517848636965703122972196211813375948797665043961711925955278544668818181111 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS000G029082P00AtanDown * q11EdgeS000G029082P00AtanH0) + ((q11EdgeS000G029082P00AtanDown * q11EdgeS000G029082P00AtanP6) / (13 : Rat))) + (q11EdgeS000G029082P00AtanUp - q11EdgeS000G029082P00AtanDown)) = N3.frac (453528201582885175716972978226106058829983681016398479331819788497581894853258137517848636965703122972196211813375948797665043961711925955278544668818181111) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS000G029082P00AtanSeries.lo = N3.frac (453528201565719750488674093908369339776435677483520557440221214074206845720270481054493008294870255628608879893665814412778707527150504231034094583388009481) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_d0704c3c55f84ccb
  have hBridge52 : q11EdgeS000G029082P00AtanSeries.hi = N3.frac (453528201582885175716972978226106058829983681016398479331819788497581894853258137517848636965703122972196211813375948797665043961711925955278544668818181111) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_02be1f81b9e80ff2
  have hInt53 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (453528201565719750488674093908369339776435677483520557440221214074206845720270481054493008294870255628608879893665814412778707527150504231034094583388009481 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (453528201565719750488674093908369339776435677483520557440221214074206845720270481054493008294870255628608879893665814412778707527150504231034094583388009481 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS000G029082P00AtanDown * q11EdgeS000G029082P00AtanH0) - ((q11EdgeS000G029082P00AtanDown * q11EdgeS000G029082P00AtanP6) / (13 : Rat))) = q11EdgeS000G029082P00AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (453528201582885175716972978226106058829983681016398479331819788497581894853258137517848636965703122972196211813375948797665043961711925955278544668818181111 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (453528201582885175716972978226106058829983681016398479331819788497581894853258137517848636965703122972196211813375948797665043961711925955278544668818181111 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS000G029082P00AtanDown * q11EdgeS000G029082P00AtanH0) + ((q11EdgeS000G029082P00AtanDown * q11EdgeS000G029082P00AtanP6) / (13 : Rat))) + (q11EdgeS000G029082P00AtanUp - q11EdgeS000G029082P00AtanDown)) = q11EdgeS000G029082P00AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_05903e51675eab56 : q11EdgeS000G029082P00AtanShifted.lo = N3.frac (453528201565719750488674093908369339776435677483520557440221214074206845720270481054493008294870255628608879893665814412778707527150504231034094583388009481) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G029082P00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_7c04a14bee5eef99 : q11EdgeS000G029082P00AtanShifted.hi = N3.frac (453528201582885175716972978226106058829983681016398479331819788497581894853258137517848636965703122972196211813375948797665043961711925955278544668818181111) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G029082P00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G029082P00AtanShifted_exact : atanS q11EdgeS000G029082P00AtanReduced = q11EdgeS000G029082P00AtanShifted := by
  refine q11AtanS082_exact q11EdgeS000G029082P00AtanReduced q11EdgeS000G029082P00AtanRatio q11EdgeS000G029082P00AtanIndex q11EdgeS000G029082P00AtanSeries q11EdgeS000G029082P00AtanShifted
    q11EdgeS000G029082P00AtanIndex_exact q11EdgeS000G029082P00AtanRatio_exact q11EdgeS000G029082P00AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G029082P00AtanSeries.lo = N3.frac (453528201565719750488674093908369339776435677483520557440221214074206845720270481054493008294870255628608879893665814412778707527150504231034094583388009481) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_d0704c3c55f84ccb
  have hBridge5 : q11EdgeS000G029082P00AtanSeries.hi = N3.frac (453528201582885175716972978226106058829983681016398479331819788497581894853258137517848636965703122972196211813375948797665043961711925955278544668818181111) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_02be1f81b9e80ff2
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) + (453528201565719750488674093908369339776435677483520557440221214074206845720270481054493008294870255628608879893665814412778707527150504231034094583388009481 : Int) * 1) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (453528201565719750488674093908369339776435677483520557440221214074206845720270481054493008294870255628608879893665814412778707527150504231034094583388009481 : Int) * 1 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS000G029082P00AtanSeries.lo) = N3.frac (453528201565719750488674093908369339776435677483520557440221214074206845720270481054493008294870255628608879893665814412778707527150504231034094583388009481) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) + (453528201582885175716972978226106058829983681016398479331819788497581894853258137517848636965703122972196211813375948797665043961711925955278544668818181111 : Int) * 1) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (453528201582885175716972978226106058829983681016398479331819788497581894853258137517848636965703122972196211813375948797665043961711925955278544668818181111 : Int) * 1 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS000G029082P00AtanSeries.hi) = N3.frac (453528201582885175716972978226106058829983681016398479331819788497581894853258137517848636965703122972196211813375948797665043961711925955278544668818181111) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS000G029082P00AtanShifted.lo = N3.frac (453528201565719750488674093908369339776435677483520557440221214074206845720270481054493008294870255628608879893665814412778707527150504231034094583388009481) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_05903e51675eab56
  have hBridge17 : q11EdgeS000G029082P00AtanShifted.hi = N3.frac (453528201582885175716972978226106058829983681016398479331819788497581894853258137517848636965703122972196211813375948797665043961711925955278544668818181111) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_7c04a14bee5eef99
  have hInt18 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (453528201565719750488674093908369339776435677483520557440221214074206845720270481054493008294870255628608879893665814412778707527150504231034094583388009481 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (453528201565719750488674093908369339776435677483520557440221214074206845720270481054493008294870255628608879893665814412778707527150504231034094583388009481 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS000G029082P00AtanSeries.lo) = q11EdgeS000G029082P00AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (453528201582885175716972978226106058829983681016398479331819788497581894853258137517848636965703122972196211813375948797665043961711925955278544668818181111 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (453528201582885175716972978226106058829983681016398479331819788497581894853258137517848636965703122972196211813375948797665043961711925955278544668818181111 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS000G029082P00AtanSeries.hi) = q11EdgeS000G029082P00AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS000G029082P00AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_92b7241cb2bc946e : q11EdgeS000G029082P00AtanPositive.lo = N3.frac (556812843529635446446388757046539382286828810135201788230219680588595734834731292301581706544688276041617395886685867539356772457632926104847226781154803226330961175101221) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G029082P00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_3b02d9921ab561c8 : q11EdgeS000G029082P00AtanPositive.hi = N3.frac (556812843529962850951597093065571918102941027974724749128257051358865917546066351785222862753882916185038686260628341144523356824887908585837731475729925915563897985712347) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G029082P00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G029082P00AtanPositive_exact : atanP q11EdgeS000G029082P00AtanMagnitude = q11EdgeS000G029082P00AtanPositive := by
  refine q11AtanP082_exact q11EdgeS000G029082P00AtanMagnitude q11EdgeS000G029082P00AtanReduced q11EdgeS000G029082P00AtanShifted q11EdgeS000G029082P00AtanPositive
    q11EdgeS000G029082P00AtanReduced_exact q11EdgeS000G029082P00AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G029082P00AtanMagnitude = N3.frac (10780975246928431971759) (259114404550000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (259114404550000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 259114404549999999999 rfl
  have hInt7 : (1 : Int) * 259114404550000000000 < (10780975246928431971759 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10521860842378431971758 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS000G029082P00AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS000G029082P00AtanShifted.lo = N3.frac (453528201565719750488674093908369339776435677483520557440221214074206845720270481054493008294870255628608879893665814412778707527150504231034094583388009481) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_05903e51675eab56
  have hBridge24 : q11EdgeS000G029082P00AtanShifted.hi = N3.frac (453528201582885175716972978226106058829983681016398479331819788497581894853258137517848636965703122972196211813375948797665043961711925955278544668818181111) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_7c04a14bee5eef99
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) - (453528201582885175716972978226106058829983681016398479331819788497581894853258137517848636965703122972196211813375948797665043961711925955278544668818181111 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) = (556812843529635446446388757046539382286828810135201788230219680588595734834731292301581706544688276041617395886685867539356772457632926104847226781154803226330961175101221 : Int) * 100000000000000000000 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G029082P00AtanShifted.hi) = N3.frac (556812843529635446446388757046539382286828810135201788230219680588595734834731292301581706544688276041617395886685867539356772457632926104847226781154803226330961175101221) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) - (453528201565719750488674093908369339776435677483520557440221214074206845720270481054493008294870255628608879893665814412778707527150504231034094583388009481 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) = (556812843529962850951597093065571918102941027974724749128257051358865917546066351785222862753882916185038686260628341144523356824887908585837731475729925915563897985712347 : Int) * 200000000000000000000 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G029082P00AtanShifted.lo) = N3.frac (556812843529962850951597093065571918102941027974724749128257051358865917546066351785222862753882916185038686260628341144523356824887908585837731475729925915563897985712347) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS000G029082P00AtanPositive.lo = N3.frac (556812843529635446446388757046539382286828810135201788230219680588595734834731292301581706544688276041617395886685867539356772457632926104847226781154803226330961175101221) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_92b7241cb2bc946e
  have hBridge46 : q11EdgeS000G029082P00AtanPositive.hi = N3.frac (556812843529962850951597093065571918102941027974724749128257051358865917546066351785222862753882916185038686260628341144523356824887908585837731475729925915563897985712347) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_3b02d9921ab561c8
  have hInt47 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (556812843529635446446388757046539382286828810135201788230219680588595734834731292301581706544688276041617395886685867539356772457632926104847226781154803226330961175101221 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) = (556812843529635446446388757046539382286828810135201788230219680588595734834731292301581706544688276041617395886685867539356772457632926104847226781154803226330961175101221 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G029082P00AtanShifted.hi) = q11EdgeS000G029082P00AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (556812843529962850951597093065571918102941027974724749128257051358865917546066351785222862753882916185038686260628341144523356824887908585837731475729925915563897985712347 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) = (556812843529962850951597093065571918102941027974724749128257051358865917546066351785222862753882916185038686260628341144523356824887908585837731475729925915563897985712347 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G029082P00AtanShifted.lo) = q11EdgeS000G029082P00AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS000G029082P00AtanValue_exact : atanI q11EdgeS000G029082P00AtanArgument = q11EdgeS000G029082P00AtanValue := by
  refine q11AtanI082_exact q11EdgeS000G029082P00AtanArgument q11EdgeS000G029082P00AtanMagnitude q11EdgeS000G029082P00AtanPositive q11EdgeS000G029082P00AtanValue
    q11EdgeS000G029082P00AtanMagnitude_exact q11EdgeS000G029082P00AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G029082P00AtanArgument = N3.frac (10780975246928431971759) (259114404550000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (259114404550000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 259114404549999999999 rfl
  have hInt7 : (0 : Int) * 259114404550000000000 ≤ (10780975246928431971759 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10780975246928431971759 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS000G029082P00AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G029082P00AtanPositive.lo = N3.frac (556812843529635446446388757046539382286828810135201788230219680588595734834731292301581706544688276041617395886685867539356772457632926104847226781154803226330961175101221) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_92b7241cb2bc946e
  have hBridge10 : q11EdgeS000G029082P00AtanPositive.hi = N3.frac (556812843529962850951597093065571918102941027974724749128257051358865917546066351785222862753882916185038686260628341144523356824887908585837731475729925915563897985712347) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_3b02d9921ab561c8
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1700687796951 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) ≤ (556812843529635446446388757046539382286828810135201788230219680588595734834731292301581706544688276041617395886685867539356772457632926104847226781154803226330961175101221 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 281559226085906246617068597005357346780789693655741171625039976370519826137690827812170991037678552371794882802552809775210190752802253009670816560016465742201263275114496 rfl
  have hInt13 : (556812843529635446446388757046539382286828810135201788230219680588595734834731292301581706544688276041617395886685867539356772457632926104847226781154803226330961175101221 : Int) * 1099511627776 < ((1700687796951 : Int)+1) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 78425832343492460743146563867687584399871050885298509630513880260071840998658208625126131298308636980894791725098419225302971652250011468081096343458734257798736724885503 rfl
  have hBridge14 : (rdn q11EdgeS000G029082P00AtanPositive.lo) = N3.frac (1700687796951) 1099511627776 := root129_rdn_cert (1700687796951 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1700687796953 : Int)-1) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) < (556812843529962850951597093065571918102941027974724749128257051358865917546066351785222862753882916185038686260628341144523356824887908585837731475729925915563897985712347 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 281559228119320945547688608010877660215525633442969789668497659996872537997415498413162230809388439806954096475527882057257808867982782063981768409958207210190240871350271 rfl
  have hInt17 : (556812843529962850951597093065571918102941027974724749128257051358865917546066351785222862753882916185038686260628341144523356824887908585837731475729925915563897985712347 : Int) * 1099511627776 ≤ (1700687796953 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 78425830310077761812526552862167270965135111098069891587056196633719129138933538024134891526598749545735578052123346943255353537069482413770144493516992789809759128649728 rfl
  have hBridge18 : (rup q11EdgeS000G029082P00AtanPositive.hi) = N3.frac (1700687796953) 1099511627776 := root129_rup_cert (1700687796953 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS000G029082P00AtanValue.lo = N3.frac (1700687796951) (1099511627776) := rfl
  have hBridge20 : q11EdgeS000G029082P00AtanValue.hi = N3.frac (1700687796953) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1700687796951 : Int) * 1099511627776 = (1700687796951 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS000G029082P00AtanPositive.lo) = q11EdgeS000G029082P00AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1700687796953 : Int) * 1099511627776 = (1700687796953 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS000G029082P00AtanPositive.hi) = q11EdgeS000G029082P00AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS000G029082P00 : EV := ⟨⟨((-461356936419 : Rat) / 1099511627776), ((-14417404263 : Rat) / 34359738368)⟩, ⟨((1689117857081 : Rat) / 2199023255552), ((1689117857083 : Rat) / 2199023255552)⟩, ⟨((1700687796951 : Rat) / 1099511627776), ((1700687796953 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS000G029082P00AtU_exact : edge q11EdgeS000G029082P00U q11EdgeS000G029082Y = q11EdgeS000G029082P00 := by
  refine q11Edge082_exact q11EdgeS000G029082P00U q11EdgeS000G029082Y q11EdgeS000G029082P00LogArgument q11EdgeS000G029082P00AtanArgument q11EdgeS000G029082P00LogValue q11EdgeS000G029082P00AtanValue q11EdgeS000G029082P00
    q11EdgeS000G029082P00LogArgument_exact q11EdgeS000G029082P00AtanArgument_exact q11EdgeS000G029082P00LogValue_exact q11EdgeS000G029082P00AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G029082P00U = N3.frac (10780975246928431971759) (5002560602377731205000) := rfl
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
  have hInt18 : (0 : Int) * 5002560602377731205000 ≤ (10780975246928431971759 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10780975246928431971759 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS000G029082P00U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1000512120475546241 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1000512120475546240 rfl
  have hInt22 : (0 : Int) * 1000512120475546241 ≤ (51822880910000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 51822880910000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS000G029082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS000G029082P00LogValue.lo = N3.frac (1689117857081) (1099511627776) := rfl
  have hBridge25 : q11EdgeS000G029082P00LogValue.hi = N3.frac (1689117857083) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1689117857081 : Int) * (2199023255552 : Int) = (1689117857081 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G029082P00LogValue.lo) = N3.frac (1689117857081) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1689117857083 : Int) * (2199023255552 : Int) = (1689117857083 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G029082P00LogValue.hi) = N3.frac (1689117857083) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS000G029082P00AtanValue.lo = N3.frac (1700687796951) (1099511627776) := rfl
  have hBridge37 : q11EdgeS000G029082P00AtanValue.hi = N3.frac (1700687796953) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1689117857081 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-509905398471 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G029082P00LogValue.lo) - (1 : Rat)) = N3.frac (-509905398471) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5002560602377731205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (11000747101936852666446679900160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (10780975246928431971759 : Int) * (-509905398471 : Int) * (11000747101936852666446679900160000 : Int) = (-5497277479191029723378989113780489 : Int) * 5002560602377731205000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS000G029082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G029082P00LogValue.lo) - (1 : Rat))) = N3.frac (-5497277479191029723378989113780489) (11000747101936852666446679900160000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1000512120475546241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (8594333673388166145661468672 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (51822880910000000 : Int) * (1700687796951 : Int) * (8594333673388166145661468672 : Int) = (688551102863140110198515625 : Int) * 1000512120475546241 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS000G029082Y * q11EdgeS000G029082P00AtanValue.lo) = N3.frac (688551102863140110198515625) (8594333673388166145661468672) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (11000747101936852666446679900160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (8594333673388166145661468672 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (11000747101936852666446679900160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-5497277479191029723378989113780489 : Int) * 8594333673388166145661468672 + (688551102863140110198515625 : Int) * 11000747101936852666446679900160000) * (11000747101936852666446679900160000 : Int) = (-4615932067526210382324889113780489 : Int) * 11000747101936852666446679900160000 * 8594333673388166145661468672 := rfl
  have hBridge57 : ((q11EdgeS000G029082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G029082P00LogValue.lo) - (1 : Rat))) + (q11EdgeS000G029082Y * q11EdgeS000G029082P00AtanValue.lo)) = N3.frac (-4615932067526210382324889113780489) (11000747101936852666446679900160000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1689117857083 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-509905398469 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G029082P00LogValue.hi) - (1 : Rat)) = N3.frac (-509905398469) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5002560602377731205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (11000747101936852666446679900160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (10780975246928431971759 : Int) * (-509905398469 : Int) * (11000747101936852666446679900160000 : Int) = (-5497277479169467772885132249836971 : Int) * 5002560602377731205000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS000G029082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G029082P00LogValue.hi) - (1 : Rat))) = N3.frac (-5497277479169467772885132249836971) (11000747101936852666446679900160000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1000512120475546241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (8594333673388166145661468672 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (51822880910000000 : Int) * (1700687796953 : Int) * (8594333673388166145661468672 : Int) = (688551102863949842712734375 : Int) * 1000512120475546241 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS000G029082Y * q11EdgeS000G029082P00AtanValue.hi) = N3.frac (688551102863949842712734375) (8594333673388166145661468672) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (11000747101936852666446679900160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (8594333673388166145661468672 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (11000747101936852666446679900160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-5497277479169467772885132249836971 : Int) * 8594333673388166145661468672 + (688551102863949842712734375 : Int) * 11000747101936852666446679900160000) * (11000747101936852666446679900160000 : Int) = (-4615932067503611974212832249836971 : Int) * 11000747101936852666446679900160000 * 8594333673388166145661468672 := rfl
  have hBridge77 : ((q11EdgeS000G029082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G029082P00LogValue.hi) - (1 : Rat))) + (q11EdgeS000G029082Y * q11EdgeS000G029082P00AtanValue.hi)) = N3.frac (-4615932067503611974212832249836971) (11000747101936852666446679900160000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (11000747101936852666446679900160000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-461356936419 : Int) * 11000747101936852666446679900160000 ≤ (-4615932067526210382324889113780489 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 598320372141384580274854387777536 rfl
  have hInt80 : (-4615932067526210382324889113780489 : Int) * 1099511627776 < ((-461356936419 : Int)+1) * 11000747101936852666446679900160000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10402426729795468086171825512382463 rfl
  have hBridge81 : (rdn ((q11EdgeS000G029082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G029082P00LogValue.lo) - (1 : Rat))) + (q11EdgeS000G029082Y * q11EdgeS000G029082P00AtanValue.lo))) = N3.frac (-461356936419) 1099511627776 := root129_rdn_cert (-461356936419 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (11000747101936852666446679900160000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-461356936416 : Int)-1) * 11000747101936852666446679900160000 < (-4615932067503611974212832249836971 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3444038656701684733392733291413503 rfl
  have hInt84 : (-4615932067503611974212832249836971 : Int) * 1099511627776 ≤ (-461356936416 : Int) * 11000747101936852666446679900160000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7556708445235167933053946608746496 rfl
  have hBridge85 : (rup ((q11EdgeS000G029082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G029082P00LogValue.hi) - (1 : Rat))) + (q11EdgeS000G029082Y * q11EdgeS000G029082P00AtanValue.hi))) = N3.frac (-461356936416) 1099511627776 := root129_rup_cert (-461356936416 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS000G029082P00.g.lo = N3.frac (-461356936419) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-461356936419 : Int) * 1099511627776 = (-461356936419 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS000G029082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G029082P00LogValue.lo) - (1 : Rat))) + (q11EdgeS000G029082Y * q11EdgeS000G029082P00AtanValue.lo))) = q11EdgeS000G029082P00.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS000G029082P00.g.hi = N3.frac (-14417404263) (34359738368) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-461356936416 : Int) * 34359738368 = (-14417404263 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS000G029082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G029082P00LogValue.hi) - (1 : Rat))) + (q11EdgeS000G029082Y * q11EdgeS000G029082P00AtanValue.hi))) = q11EdgeS000G029082P00.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS000G029082P00.l.lo = N3.frac (1689117857081) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1689117857081 : Int) * 2199023255552 = (1689117857081 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G029082P00LogValue.lo) = q11EdgeS000G029082P00.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS000G029082P00.l.hi = N3.frac (1689117857083) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1689117857083 : Int) * 2199023255552 = (1689117857083 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G029082P00LogValue.hi) = q11EdgeS000G029082P00.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS000G029082P00.a.lo = N3.frac (1700687796951) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1700687796951 : Int) * 1099511627776 = (1700687796951 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS000G029082P00AtanValue.lo = q11EdgeS000G029082P00.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS000G029082P00.a.hi = N3.frac (1700687796953) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1700687796953 : Int) * 1099511627776 = (1700687796953 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS000G029082P00AtanValue.hi = q11EdgeS000G029082P00.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS000G029082P00_exact : edge (q11EdgeS000G029082X - pinnedEdge 0) q11EdgeS000G029082Y = q11EdgeS000G029082P00 := by
  rw [q11EdgeS000G029082P00U_exact]
  exact q11EdgeS000G029082P00AtU_exact

end Li2Lean.P0.Q11Data
end
