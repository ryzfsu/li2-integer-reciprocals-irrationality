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
def q11EdgeS000G029082P08U : Rat := ((5778414644550700766759 : Rat) / 5002560602377731205000)
def q11EdgeS000G029082P08LogArgument : Rat := ((33457216079003302547210239372100950519364081 : Rat) / 25025612580461848892700651683230752025000000)
def q11EdgeS000G029082P08AtanArgument : Rat := ((5778414644550700766759 : Rat) / 259114404550000000000)
theorem q11EdgeS000G029082P08U_exact : q11EdgeS000G029082X - pinnedEdge 8 = q11EdgeS000G029082P08U := by
  have hBridge1 : q11EdgeS000G029082X = N3.frac (12031615397522864773009) (5002560602377731205000) := rfl
  have hBridge2 : pinnedEdge 8 = N3.frac (40) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5002560602377731205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5002560602377731205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12031615397522864773009 : Int) * 32 - (40 : Int) * 5002560602377731205000) * (5002560602377731205000 : Int) = (5778414644550700766759 : Int) * 5002560602377731205000 * 32 := rfl
  have hBridge7 : (q11EdgeS000G029082X - pinnedEdge 8) = N3.frac (5778414644550700766759) (5002560602377731205000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS000G029082P08U = N3.frac (5778414644550700766759) (5002560602377731205000) := rfl
  have hInt9 : (5002560602377731205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5002560602377731205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (5778414644550700766759 : Int) * 5002560602377731205000 = (5778414644550700766759 : Int) * 5002560602377731205000 := rfl
  have hBridge12 : (q11EdgeS000G029082X - pinnedEdge 8) = q11EdgeS000G029082P08U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS000G029082P08LogArgument_exact : q11EdgeS000G029082P08U ^ 2 + q11EdgeS000G029082Y ^ 2 = q11EdgeS000G029082P08LogArgument := by
  have hBridge1 : q11EdgeS000G029082P08U = N3.frac (5778414644550700766759) (5002560602377731205000) := rfl
  have hInt2 : (5002560602377731205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5002560602377731205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (25025612580461848892700651683230752025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5778414644550700766759 : Int) * (5778414644550700766759 : Int) * (25025612580461848892700651683230752025000000 : Int) = (33390075804358001486507739372100950519364081 : Int) * 5002560602377731205000 * 5002560602377731205000 := rfl
  have hBridge6 : (q11EdgeS000G029082P08U * q11EdgeS000G029082P08U) = N3.frac (33390075804358001486507739372100950519364081) (25025612580461848892700651683230752025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G029082P08U ^ 2) = (q11EdgeS000G029082P08U * q11EdgeS000G029082P08U) := pow_two q11EdgeS000G029082P08U
  have hBridge8 : (q11EdgeS000G029082P08U ^ 2) = N3.frac (33390075804358001486507739372100950519364081) (25025612580461848892700651683230752025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((33390075804358001486507739372100950519364081 : Int) * 1001024503218473955708026067329230081 + (2685610985812042428100000000000000 : Int) * 25025612580461848892700651683230752025000000) * (25025612580461848892700651683230752025000000 : Int) = (33457216079003302547210239372100950519364081 : Int) * 25025612580461848892700651683230752025000000 * 1001024503218473955708026067329230081 := rfl
  have hBridge21 : ((q11EdgeS000G029082P08U ^ 2) + (q11EdgeS000G029082Y ^ 2)) = N3.frac (33457216079003302547210239372100950519364081) (25025612580461848892700651683230752025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS000G029082P08LogArgument = N3.frac (33457216079003302547210239372100950519364081) (25025612580461848892700651683230752025000000) := rfl
  have hInt23 : (25025612580461848892700651683230752025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (25025612580461848892700651683230752025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (33457216079003302547210239372100950519364081 : Int) * 25025612580461848892700651683230752025000000 = (33457216079003302547210239372100950519364081 : Int) * 25025612580461848892700651683230752025000000 := rfl
  have hBridge26 : ((q11EdgeS000G029082P08U ^ 2) + (q11EdgeS000G029082Y ^ 2)) = q11EdgeS000G029082P08LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS000G029082P08AtanArgument_exact : q11EdgeS000G029082P08U / q11EdgeS000G029082Y = q11EdgeS000G029082P08AtanArgument := by
  have hBridge1 : q11EdgeS000G029082P08U = N3.frac (5778414644550700766759) (5002560602377731205000) := rfl
  have hBridge2 : q11EdgeS000G029082Y = N3.frac (51822880910000000) (1000512120475546241) := rfl
  have hInt3 : (5002560602377731205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1000512120475546241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (259114404550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (51822880910000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (5778414644550700766759 : Int) * 1000512120475546241 * (259114404550000000000 : Int) = (5778414644550700766759 : Int) * 5002560602377731205000 * (51822880910000000 : Int) := rfl
  have hBridge8 : (q11EdgeS000G029082P08U / q11EdgeS000G029082Y) = N3.frac (5778414644550700766759) (259114404550000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS000G029082P08AtanArgument = N3.frac (5778414644550700766759) (259114404550000000000) := rfl
  have hInt10 : (259114404550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (259114404550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5778414644550700766759 : Int) * 259114404550000000000 = (5778414644550700766759 : Int) * 259114404550000000000 := rfl
  have hBridge13 : (q11EdgeS000G029082P08U / q11EdgeS000G029082Y) = q11EdgeS000G029082P08AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS000G029082P08LogK : Int := 1
def q11EdgeS000G029082P08LogDown : Rat := ((734978973913 : Rat) / 1099511627776)
def q11EdgeS000G029082P08LogUp : Rat := ((367489486957 : Rat) / 549755813888)
def q11EdgeS000G029082P08LogY : Rat := ((-364532653863 : Rat) / 1834490601689)
theorem q11EdgeS000G029082P08LogK_exact : logRed q11EdgeS000G029082P08LogArgument = q11EdgeS000G029082P08LogK := by
  have hBridge1 : q11EdgeS000G029082P08LogArgument = N3.frac (33457216079003302547210239372100950519364081) (25025612580461848892700651683230752025000000) := rfl
  have hInt2 : (25025612580461848892700651683230752025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-4674339634104082190498649046871241944269679 : Int) * 33457216079003302547210239372100950519364081 + (6249213307448369377918023260456598622181642 : Int) * 25025612580461848892700651683230752025000000 = 1 := rfl
  have hBridge4 : q11EdgeS000G029082P08LogArgument.num = (33457216079003302547210239372100950519364081 : Int) ∧ q11EdgeS000G029082P08LogArgument.den = (25025612580461848892700651683230752025000000 : Nat) := N3.canonical hInt2 (-4674339634104082190498649046871241944269679) (6249213307448369377918023260456598622181642) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 144 ≤ 33457216079003302547210239372100950519364081 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (33457216079003302547210239372100950519364081 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 33457216079003302547210239372100950519364081 = 144 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 25025612580461848892700651683230752025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (25025612580461848892700651683230752025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 25025612580461848892700651683230752025000000 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : 0 ≤ (0 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 0 rfl
  have hInt13 : ((2 : Int) ^ 0) = 1 := rfl
  have hBridge14 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (0 : Int) = (1 : Rat) := hBridge14
  have hBridge16 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge15.trans hBridge11
  have hInt17 : (25025612580461848892700651683230752025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (25025612580461848892700651683230752025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (33457216079003302547210239372100950519364081 : Int) * 1 * (25025612580461848892700651683230752025000000 : Int) = (33457216079003302547210239372100950519364081 : Int) * 25025612580461848892700651683230752025000000 * (1 : Int) := rfl
  have hBridge22 : (q11EdgeS000G029082P08LogArgument / pow2z (0 : Int)) = N3.frac (33457216079003302547210239372100950519364081) (25025612580461848892700651683230752025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (25025612580461848892700651683230752025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25025612580461848892700651683230752024999999 rfl
  have hInt41 : (4 : Int) * 25025612580461848892700651683230752025000000 < (33457216079003302547210239372100950519364081 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 269197915162512070828111383379843458092242 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS000G029082P08LogArgument / pow2z (0 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (144 : Int) - 144 = 0 := rfl
  have he : (Nat.log2 q11EdgeS000G029082P08LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS000G029082P08LogArgument.den : Int) = 0 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 33457216079003302547210239372100950519364081 : Int) - (Nat.log2 25025612580461848892700651683230752025000000 : Int)) = 0
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS000G029082P08LogArgument (0) he hBridge42
theorem q11EdgeS000G029082P08LogDown_exact : rdn (q11EdgeS000G029082P08LogArgument / pow2z q11EdgeS000G029082P08LogK) = q11EdgeS000G029082P08LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G029082P08LogK = pow2z (1 : Int) := by simp only [q11EdgeS000G029082P08LogK]
  have hBridge8 : pow2z q11EdgeS000G029082P08LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G029082P08LogArgument = N3.frac (33457216079003302547210239372100950519364081) (25025612580461848892700651683230752025000000) := rfl
  have hInt10 : (25025612580461848892700651683230752025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (50051225160923697785401303366461504050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (33457216079003302547210239372100950519364081 : Int) * 1 * (50051225160923697785401303366461504050000000 : Int) = (33457216079003302547210239372100950519364081 : Int) * 25025612580461848892700651683230752025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS000G029082P08LogArgument / pow2z q11EdgeS000G029082P08LogK) = N3.frac (33457216079003302547210239372100950519364081) (50051225160923697785401303366461504050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (50051225160923697785401303366461504050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (734978973913 : Int) * 50051225160923697785401303366461504050000000 ≤ (33457216079003302547210239372100950519364081 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 14053697762976960498611402259139461046313856 rfl
  have hInt18 : (33457216079003302547210239372100950519364081 : Int) * 1099511627776 < ((734978973913 : Int)+1) * 50051225160923697785401303366461504050000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 35997527397946737286789901107322043003686143 rfl
  have hBridge19 : (rdn (q11EdgeS000G029082P08LogArgument / pow2z q11EdgeS000G029082P08LogK)) = N3.frac (734978973913) 1099511627776 := root129_rdn_cert (734978973913 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G029082P08LogDown = N3.frac (734978973913) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (734978973913 : Int) * 1099511627776 = (734978973913 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS000G029082P08LogArgument / pow2z q11EdgeS000G029082P08LogK)) = q11EdgeS000G029082P08LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G029082P08LogUp_exact : rup (q11EdgeS000G029082P08LogArgument / pow2z q11EdgeS000G029082P08LogK) = q11EdgeS000G029082P08LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G029082P08LogK = pow2z (1 : Int) := by simp only [q11EdgeS000G029082P08LogK]
  have hBridge8 : pow2z q11EdgeS000G029082P08LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G029082P08LogArgument = N3.frac (33457216079003302547210239372100950519364081) (25025612580461848892700651683230752025000000) := rfl
  have hInt10 : (25025612580461848892700651683230752025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (50051225160923697785401303366461504050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (33457216079003302547210239372100950519364081 : Int) * 1 * (50051225160923697785401303366461504050000000 : Int) = (33457216079003302547210239372100950519364081 : Int) * 25025612580461848892700651683230752025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS000G029082P08LogArgument / pow2z q11EdgeS000G029082P08LogK) = N3.frac (33457216079003302547210239372100950519364081) (50051225160923697785401303366461504050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (50051225160923697785401303366461504050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((734978973914 : Int)-1) * 50051225160923697785401303366461504050000000 < (33457216079003302547210239372100950519364081 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 14053697762976960498611402259139461046313855 rfl
  have hInt18 : (33457216079003302547210239372100950519364081 : Int) * 1099511627776 ≤ (734978973914 : Int) * 50051225160923697785401303366461504050000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 35997527397946737286789901107322043003686144 rfl
  have hBridge19 : (rup (q11EdgeS000G029082P08LogArgument / pow2z q11EdgeS000G029082P08LogK)) = N3.frac (734978973914) 1099511627776 := root129_rup_cert (734978973914 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G029082P08LogUp = N3.frac (367489486957) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (734978973914 : Int) * 549755813888 = (367489486957 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS000G029082P08LogArgument / pow2z q11EdgeS000G029082P08LogK)) = q11EdgeS000G029082P08LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G029082P08LogY_exact : logCoordinate q11EdgeS000G029082P08LogDown = q11EdgeS000G029082P08LogY := by
  have hBridge1 : q11EdgeS000G029082P08LogDown = N3.frac (734978973913) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((734978973913 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-364532653863 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS000G029082P08LogDown - (1 : Rat)) = N3.frac (-364532653863) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((734978973913 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1834490601689 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS000G029082P08LogDown + (1 : Rat)) = N3.frac (1834490601689) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1834490601689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1834490601689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-364532653863 : Int) * 1099511627776 * (1834490601689 : Int) = (-364532653863 : Int) * 1099511627776 * (1834490601689 : Int) := rfl
  have hBridge19 : ((q11EdgeS000G029082P08LogDown - (1 : Rat)) / (q11EdgeS000G029082P08LogDown + (1 : Rat))) = N3.frac (-364532653863) (1834490601689) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS000G029082P08LogDown = ((q11EdgeS000G029082P08LogDown - (1 : Rat)) / (q11EdgeS000G029082P08LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS000G029082P08LogDown = N3.frac (-364532653863) (1834490601689) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS000G029082P08LogY = N3.frac (-364532653863) (1834490601689) := rfl
  have hInt23 : (1834490601689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1834490601689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-364532653863 : Int) * 1834490601689 = (-364532653863 : Int) * 1834490601689 := rfl
  have hBridge26 : logCoordinate q11EdgeS000G029082P08LogDown = q11EdgeS000G029082P08LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS000G029082P08LogH0 : Rat := ((24062126773916311901158253408822439379846579085229368124960068262524746714516337613673734312907560202049257044987177060750676 : Rat) / 23742016422506207695508129032617631914186352960152370565379123610700064879806687825075875528029922709070309017765331210018055)
def q11EdgeS000G029082P08LogH1 : Rat := ((7226834317611442394218508288235071552458950208892039095143786789511516118343263917848322924349539927 : Rat) / 21164493202009583170082465037872041574743955363353020259832301774007354628604018257477626897765291365)
def q11EdgeS000G029082P08LogH2 : Rat := ((431461972185461819911372663350390918835804037868008351907402212362127336096 : Rat) / 2096310629348088924159331964128737299959958058117668948040764487974954074855)
def q11EdgeS000G029082P08LogH3 : Rat := ((128531483691139340280543362961058371410400955705175 : Rat) / 872072697118123110764207027875178529049190908195757)
def q11EdgeS000G029082P08LogH4 : Rat := ((38214869946129577665584852 : Rat) / 333170221000841655715619379)
def q11EdgeS000G029082P08LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G029082P08LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G029082P08LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G029082P08LogP1 : Rat := ((132884055732401768822769 : Rat) / 3365355767685269249652721)
def q11EdgeS000G029082P08LogP2 : Rat := ((17658172267892059397096593071310765188132827361 : Rat) / 11325619443092507932002688673703617260379102703841)
def q11EdgeS000G029082P08LogP3 : Rat := ((2346489547778919758168361188276519293646249264255251196110032482982609 : Rat) / 38114738715419798621078762984158859999271964693048526328013899781362801361)
def q11EdgeS000G029082P08LogP4 : Rat := ((311811047842552196302451370151956551490177307844711964405977382737578862845643060843830224321 : Rat) / 128269655769755049515651303259830554998448214323351637938377586509135482597600110651379556956153281)
def q11EdgeS000G029082P08LogP5 : Rat := ((41434716659488300372192022732665226978718071674532670949250946436233203304574933412733394202933825366954349362364849 : Rat) / 431673025863749230827420527865775125712479144730043101188711338376364815996485233183197736873271321983096527595733294727601)
def q11EdgeS000G029082P08LogP6 : Rat := ((5506013197835719350594370778487761212255718008959191749748502865611669570566066512206282225269364627353683443871980336212046139176596446881 : Rat) / 1452733307344720880735844916035516896674309721153425988011488301419745439187618681527708112732893822045744032660227966721607398496060428709543452321)
theorem q11EdgeS000G029082P08LogH6_exact : hsum (q11EdgeS000G029082P08LogY ^ 2) 6 0 = q11EdgeS000G029082P08LogH6 := by
  have hBridge1 : q11EdgeS000G029082P08LogY = N3.frac (-364532653863) (1834490601689) := rfl
  have hInt2 : (1834490601689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1834490601689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3365355767685269249652721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-364532653863 : Int) * (-364532653863 : Int) * (3365355767685269249652721 : Int) = (132884055732401768822769 : Int) * 1834490601689 * 1834490601689 := rfl
  have hBridge6 : (q11EdgeS000G029082P08LogY * q11EdgeS000G029082P08LogY) = N3.frac (132884055732401768822769) (3365355767685269249652721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G029082P08LogY ^ 2) = (q11EdgeS000G029082P08LogY * q11EdgeS000G029082P08LogY) := pow_two q11EdgeS000G029082P08LogY
  have hBridge8 : (q11EdgeS000G029082P08LogY ^ 2) = N3.frac (132884055732401768822769) (3365355767685269249652721) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G029082P08LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS000G029082P08LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS000G029082P08LogH5_exact : hsum (q11EdgeS000G029082P08LogY ^ 2) 5 1 = q11EdgeS000G029082P08LogH5 := by
  have hBridge1 : q11EdgeS000G029082P08LogY = N3.frac (-364532653863) (1834490601689) := rfl
  have hInt2 : (1834490601689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1834490601689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3365355767685269249652721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-364532653863 : Int) * (-364532653863 : Int) * (3365355767685269249652721 : Int) = (132884055732401768822769 : Int) * 1834490601689 * 1834490601689 := rfl
  have hBridge6 : (q11EdgeS000G029082P08LogY * q11EdgeS000G029082P08LogY) = N3.frac (132884055732401768822769) (3365355767685269249652721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G029082P08LogY ^ 2) = (q11EdgeS000G029082P08LogY * q11EdgeS000G029082P08LogY) := pow_two q11EdgeS000G029082P08LogY
  have hBridge8 : (q11EdgeS000G029082P08LogY ^ 2) = N3.frac (132884055732401768822769) (3365355767685269249652721) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G029082P08LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G029082P08LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (3365355767685269249652721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (132884055732401768822769 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3365355767685269249652721 * 1 := rfl
  have hBridge23 : ((q11EdgeS000G029082P08LogY ^ 2) * q11EdgeS000G029082P08LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G029082P08LogY ^ 2) * q11EdgeS000G029082P08LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G029082P08LogY ^ 2) * q11EdgeS000G029082P08LogH6)) = q11EdgeS000G029082P08LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G029082P08LogY ^ 2) 5 0 q11EdgeS000G029082P08LogH6 q11EdgeS000G029082P08LogH5 q11EdgeS000G029082P08LogH6_exact hBridge32
theorem q11EdgeS000G029082P08LogH4_exact : hsum (q11EdgeS000G029082P08LogY ^ 2) 4 2 = q11EdgeS000G029082P08LogH4 := by
  have hBridge1 : q11EdgeS000G029082P08LogY = N3.frac (-364532653863) (1834490601689) := rfl
  have hInt2 : (1834490601689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1834490601689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3365355767685269249652721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-364532653863 : Int) * (-364532653863 : Int) * (3365355767685269249652721 : Int) = (132884055732401768822769 : Int) * 1834490601689 * 1834490601689 := rfl
  have hBridge6 : (q11EdgeS000G029082P08LogY * q11EdgeS000G029082P08LogY) = N3.frac (132884055732401768822769) (3365355767685269249652721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G029082P08LogY ^ 2) = (q11EdgeS000G029082P08LogY * q11EdgeS000G029082P08LogY) := pow_two q11EdgeS000G029082P08LogY
  have hBridge8 : (q11EdgeS000G029082P08LogY ^ 2) = N3.frac (132884055732401768822769) (3365355767685269249652721) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G029082P08LogH4 = N3.frac (38214869946129577665584852) (333170221000841655715619379) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G029082P08LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (3365355767685269249652721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (37018913444537961746179931 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (132884055732401768822769 : Int) * (1 : Int) * (37018913444537961746179931 : Int) = (132884055732401768822769 : Int) * 3365355767685269249652721 * 11 := rfl
  have hBridge23 : ((q11EdgeS000G029082P08LogY ^ 2) * q11EdgeS000G029082P08LogH5) = N3.frac (132884055732401768822769) (37018913444537961746179931) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (37018913444537961746179931 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (333170221000841655715619379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 37018913444537961746179931 + (132884055732401768822769 : Int) * 9) * (333170221000841655715619379 : Int) = (38214869946129577665584852 : Int) * 9 * 37018913444537961746179931 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G029082P08LogY ^ 2) * q11EdgeS000G029082P08LogH5)) = N3.frac (38214869946129577665584852) (333170221000841655715619379) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (333170221000841655715619379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (333170221000841655715619379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (38214869946129577665584852 : Int) * 333170221000841655715619379 = (38214869946129577665584852 : Int) * 333170221000841655715619379 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G029082P08LogY ^ 2) * q11EdgeS000G029082P08LogH5)) = q11EdgeS000G029082P08LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G029082P08LogY ^ 2) 4 1 q11EdgeS000G029082P08LogH5 q11EdgeS000G029082P08LogH4 q11EdgeS000G029082P08LogH5_exact hBridge32
theorem q11EdgeS000G029082P08LogH3_exact : hsum (q11EdgeS000G029082P08LogY ^ 2) 3 3 = q11EdgeS000G029082P08LogH3 := by
  have hBridge1 : q11EdgeS000G029082P08LogY = N3.frac (-364532653863) (1834490601689) := rfl
  have hInt2 : (1834490601689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1834490601689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3365355767685269249652721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-364532653863 : Int) * (-364532653863 : Int) * (3365355767685269249652721 : Int) = (132884055732401768822769 : Int) * 1834490601689 * 1834490601689 := rfl
  have hBridge6 : (q11EdgeS000G029082P08LogY * q11EdgeS000G029082P08LogY) = N3.frac (132884055732401768822769) (3365355767685269249652721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G029082P08LogY ^ 2) = (q11EdgeS000G029082P08LogY * q11EdgeS000G029082P08LogY) := pow_two q11EdgeS000G029082P08LogY
  have hBridge8 : (q11EdgeS000G029082P08LogY ^ 2) = N3.frac (132884055732401768822769) (3365355767685269249652721) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G029082P08LogH3 = N3.frac (128531483691139340280543362961058371410400955705175) (872072697118123110764207027875178529049190908195757) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G029082P08LogH4 = N3.frac (38214869946129577665584852) (333170221000841655715619379) := rfl
  have hInt19 : (3365355767685269249652721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (333170221000841655715619379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (124581813874017587252029575410739789864170129742251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (132884055732401768822769 : Int) * (38214869946129577665584852 : Int) * (124581813874017587252029575410739789864170129742251 : Int) = (564238545303107575501969650045511649461546566132 : Int) * 3365355767685269249652721 * 333170221000841655715619379 := rfl
  have hBridge23 : ((q11EdgeS000G029082P08LogY ^ 2) * q11EdgeS000G029082P08LogH4) = N3.frac (564238545303107575501969650045511649461546566132) (124581813874017587252029575410739789864170129742251) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (124581813874017587252029575410739789864170129742251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (872072697118123110764207027875178529049190908195757 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 124581813874017587252029575410739789864170129742251 + (564238545303107575501969650045511649461546566132 : Int) * 7) * (872072697118123110764207027875178529049190908195757 : Int) = (128531483691139340280543362961058371410400955705175 : Int) * 7 * 124581813874017587252029575410739789864170129742251 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G029082P08LogY ^ 2) * q11EdgeS000G029082P08LogH4)) = N3.frac (128531483691139340280543362961058371410400955705175) (872072697118123110764207027875178529049190908195757) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (872072697118123110764207027875178529049190908195757 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (872072697118123110764207027875178529049190908195757 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (128531483691139340280543362961058371410400955705175 : Int) * 872072697118123110764207027875178529049190908195757 = (128531483691139340280543362961058371410400955705175 : Int) * 872072697118123110764207027875178529049190908195757 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G029082P08LogY ^ 2) * q11EdgeS000G029082P08LogH4)) = q11EdgeS000G029082P08LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G029082P08LogY ^ 2) 3 2 q11EdgeS000G029082P08LogH4 q11EdgeS000G029082P08LogH3 q11EdgeS000G029082P08LogH4_exact hBridge32
theorem q11EdgeS000G029082P08LogH2_exact : hsum (q11EdgeS000G029082P08LogY ^ 2) 2 4 = q11EdgeS000G029082P08LogH2 := by
  have hBridge1 : q11EdgeS000G029082P08LogY = N3.frac (-364532653863) (1834490601689) := rfl
  have hInt2 : (1834490601689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1834490601689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3365355767685269249652721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-364532653863 : Int) * (-364532653863 : Int) * (3365355767685269249652721 : Int) = (132884055732401768822769 : Int) * 1834490601689 * 1834490601689 := rfl
  have hBridge6 : (q11EdgeS000G029082P08LogY * q11EdgeS000G029082P08LogY) = N3.frac (132884055732401768822769) (3365355767685269249652721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G029082P08LogY ^ 2) = (q11EdgeS000G029082P08LogY * q11EdgeS000G029082P08LogY) := pow_two q11EdgeS000G029082P08LogY
  have hBridge8 : (q11EdgeS000G029082P08LogY ^ 2) = N3.frac (132884055732401768822769) (3365355767685269249652721) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G029082P08LogH2 = N3.frac (431461972185461819911372663350390918835804037868008351907402212362127336096) (2096310629348088924159331964128737299959958058117668948040764487974954074855) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G029082P08LogH3 = N3.frac (128531483691139340280543362961058371410400955705175) (872072697118123110764207027875178529049190908195757) := rfl
  have hInt19 : (3365355767685269249652721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (872072697118123110764207027875178529049190908195757 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (419262125869617784831866392825747459991991611623533789608152897594990814971 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (132884055732401768822769 : Int) * (128531483691139340280543362961058371410400955705175 : Int) * (419262125869617784831866392825747459991991611623533789608152897594990814971 : Int) = (2439969263168807015901254104928691768762485248894912459849862953427304225 : Int) * 3365355767685269249652721 * 872072697118123110764207027875178529049190908195757 := rfl
  have hBridge23 : ((q11EdgeS000G029082P08LogY ^ 2) * q11EdgeS000G029082P08LogH3) = N3.frac (2439969263168807015901254104928691768762485248894912459849862953427304225) (419262125869617784831866392825747459991991611623533789608152897594990814971) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (419262125869617784831866392825747459991991611623533789608152897594990814971 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2096310629348088924159331964128737299959958058117668948040764487974954074855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 419262125869617784831866392825747459991991611623533789608152897594990814971 + (2439969263168807015901254104928691768762485248894912459849862953427304225 : Int) * 5) * (2096310629348088924159331964128737299959958058117668948040764487974954074855 : Int) = (431461972185461819911372663350390918835804037868008351907402212362127336096 : Int) * 5 * 419262125869617784831866392825747459991991611623533789608152897594990814971 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G029082P08LogY ^ 2) * q11EdgeS000G029082P08LogH3)) = N3.frac (431461972185461819911372663350390918835804037868008351907402212362127336096) (2096310629348088924159331964128737299959958058117668948040764487974954074855) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2096310629348088924159331964128737299959958058117668948040764487974954074855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2096310629348088924159331964128737299959958058117668948040764487974954074855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (431461972185461819911372663350390918835804037868008351907402212362127336096 : Int) * 2096310629348088924159331964128737299959958058117668948040764487974954074855 = (431461972185461819911372663350390918835804037868008351907402212362127336096 : Int) * 2096310629348088924159331964128737299959958058117668948040764487974954074855 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G029082P08LogY ^ 2) * q11EdgeS000G029082P08LogH3)) = q11EdgeS000G029082P08LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G029082P08LogY ^ 2) 2 3 q11EdgeS000G029082P08LogH3 q11EdgeS000G029082P08LogH2 q11EdgeS000G029082P08LogH3_exact hBridge32
theorem q11EdgeS000G029082P08LogH1_exact : hsum (q11EdgeS000G029082P08LogY ^ 2) 1 5 = q11EdgeS000G029082P08LogH1 := by
  have hBridge1 : q11EdgeS000G029082P08LogY = N3.frac (-364532653863) (1834490601689) := rfl
  have hInt2 : (1834490601689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1834490601689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3365355767685269249652721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-364532653863 : Int) * (-364532653863 : Int) * (3365355767685269249652721 : Int) = (132884055732401768822769 : Int) * 1834490601689 * 1834490601689 := rfl
  have hBridge6 : (q11EdgeS000G029082P08LogY * q11EdgeS000G029082P08LogY) = N3.frac (132884055732401768822769) (3365355767685269249652721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G029082P08LogY ^ 2) = (q11EdgeS000G029082P08LogY * q11EdgeS000G029082P08LogY) := pow_two q11EdgeS000G029082P08LogY
  have hBridge8 : (q11EdgeS000G029082P08LogY ^ 2) = N3.frac (132884055732401768822769) (3365355767685269249652721) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G029082P08LogH1 = N3.frac (7226834317611442394218508288235071552458950208892039095143786789511516118343263917848322924349539927) (21164493202009583170082465037872041574743955363353020259832301774007354628604018257477626897765291365) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G029082P08LogH2 = N3.frac (431461972185461819911372663350390918835804037868008351907402212362127336096) (2096310629348088924159331964128737299959958058117668948040764487974954074855) := rfl
  have hInt19 : (3365355767685269249652721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2096310629348088924159331964128737299959958058117668948040764487974954074855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (7054831067336527723360821679290680524914651787784340086610767258002451542868006085825875632588430455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (132884055732401768822769 : Int) * (431461972185461819911372663350390918835804037868008351907402212362127336096 : Int) * (7054831067336527723360821679290680524914651787784340086610767258002451542868006085825875632588430455 : Int) = (57334416758304890285895536314797009181432807035899669511006510503021525158419277340815763920369824 : Int) * 3365355767685269249652721 * 2096310629348088924159331964128737299959958058117668948040764487974954074855 := rfl
  have hBridge23 : ((q11EdgeS000G029082P08LogY ^ 2) * q11EdgeS000G029082P08LogH2) = N3.frac (57334416758304890285895536314797009181432807035899669511006510503021525158419277340815763920369824) (7054831067336527723360821679290680524914651787784340086610767258002451542868006085825875632588430455) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (7054831067336527723360821679290680524914651787784340086610767258002451542868006085825875632588430455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (21164493202009583170082465037872041574743955363353020259832301774007354628604018257477626897765291365 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 7054831067336527723360821679290680524914651787784340086610767258002451542868006085825875632588430455 + (57334416758304890285895536314797009181432807035899669511006510503021525158419277340815763920369824 : Int) * 3) * (21164493202009583170082465037872041574743955363353020259832301774007354628604018257477626897765291365 : Int) = (7226834317611442394218508288235071552458950208892039095143786789511516118343263917848322924349539927 : Int) * 3 * 7054831067336527723360821679290680524914651787784340086610767258002451542868006085825875632588430455 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G029082P08LogY ^ 2) * q11EdgeS000G029082P08LogH2)) = N3.frac (7226834317611442394218508288235071552458950208892039095143786789511516118343263917848322924349539927) (21164493202009583170082465037872041574743955363353020259832301774007354628604018257477626897765291365) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (21164493202009583170082465037872041574743955363353020259832301774007354628604018257477626897765291365 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (21164493202009583170082465037872041574743955363353020259832301774007354628604018257477626897765291365 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (7226834317611442394218508288235071552458950208892039095143786789511516118343263917848322924349539927 : Int) * 21164493202009583170082465037872041574743955363353020259832301774007354628604018257477626897765291365 = (7226834317611442394218508288235071552458950208892039095143786789511516118343263917848322924349539927 : Int) * 21164493202009583170082465037872041574743955363353020259832301774007354628604018257477626897765291365 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G029082P08LogY ^ 2) * q11EdgeS000G029082P08LogH2)) = q11EdgeS000G029082P08LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G029082P08LogY ^ 2) 1 4 q11EdgeS000G029082P08LogH2 q11EdgeS000G029082P08LogH1 q11EdgeS000G029082P08LogH2_exact hBridge32
theorem q11EdgeS000G029082P08LogH0_exact : hsum (q11EdgeS000G029082P08LogY ^ 2) 0 6 = q11EdgeS000G029082P08LogH0 := by
  have hBridge1 : q11EdgeS000G029082P08LogY = N3.frac (-364532653863) (1834490601689) := rfl
  have hInt2 : (1834490601689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1834490601689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3365355767685269249652721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-364532653863 : Int) * (-364532653863 : Int) * (3365355767685269249652721 : Int) = (132884055732401768822769 : Int) * 1834490601689 * 1834490601689 := rfl
  have hBridge6 : (q11EdgeS000G029082P08LogY * q11EdgeS000G029082P08LogY) = N3.frac (132884055732401768822769) (3365355767685269249652721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G029082P08LogY ^ 2) = (q11EdgeS000G029082P08LogY * q11EdgeS000G029082P08LogY) := pow_two q11EdgeS000G029082P08LogY
  have hBridge8 : (q11EdgeS000G029082P08LogY ^ 2) = N3.frac (132884055732401768822769) (3365355767685269249652721) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G029082P08LogH0 = N3.frac (24062126773916311901158253408822439379846579085229368124960068262524746714516337613673734312907560202049257044987177060750676) (23742016422506207695508129032617631914186352960152370565379123610700064879806687825075875528029922709070309017765331210018055) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G029082P08LogH1 = N3.frac (7226834317611442394218508288235071552458950208892039095143786789511516118343263917848322924349539927) (21164493202009583170082465037872041574743955363353020259832301774007354628604018257477626897765291365) := rfl
  have hInt19 : (3365355767685269249652721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (21164493202009583170082465037872041574743955363353020259832301774007354628604018257477626897765291365 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (23742016422506207695508129032617631914186352960152370565379123610700064879806687825075875528029922709070309017765331210018055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (132884055732401768822769 : Int) * (7226834317611442394218508288235071552458950208892039095143786789511516118343263917848322924349539927 : Int) * (23742016422506207695508129032617631914186352960152370565379123610700064879806687825075875528029922709070309017765331210018055 : Int) = (320110351410104205650124376204807465660226125076997559580944651824681834709649788597858784877637492978948027221845850732621 : Int) * 3365355767685269249652721 * 21164493202009583170082465037872041574743955363353020259832301774007354628604018257477626897765291365 := rfl
  have hBridge23 : ((q11EdgeS000G029082P08LogY ^ 2) * q11EdgeS000G029082P08LogH1) = N3.frac (320110351410104205650124376204807465660226125076997559580944651824681834709649788597858784877637492978948027221845850732621) (23742016422506207695508129032617631914186352960152370565379123610700064879806687825075875528029922709070309017765331210018055) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (23742016422506207695508129032617631914186352960152370565379123610700064879806687825075875528029922709070309017765331210018055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (23742016422506207695508129032617631914186352960152370565379123610700064879806687825075875528029922709070309017765331210018055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 23742016422506207695508129032617631914186352960152370565379123610700064879806687825075875528029922709070309017765331210018055 + (320110351410104205650124376204807465660226125076997559580944651824681834709649788597858784877637492978948027221845850732621 : Int) * 1) * (23742016422506207695508129032617631914186352960152370565379123610700064879806687825075875528029922709070309017765331210018055 : Int) = (24062126773916311901158253408822439379846579085229368124960068262524746714516337613673734312907560202049257044987177060750676 : Int) * 1 * 23742016422506207695508129032617631914186352960152370565379123610700064879806687825075875528029922709070309017765331210018055 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G029082P08LogY ^ 2) * q11EdgeS000G029082P08LogH1)) = N3.frac (24062126773916311901158253408822439379846579085229368124960068262524746714516337613673734312907560202049257044987177060750676) (23742016422506207695508129032617631914186352960152370565379123610700064879806687825075875528029922709070309017765331210018055) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (23742016422506207695508129032617631914186352960152370565379123610700064879806687825075875528029922709070309017765331210018055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (23742016422506207695508129032617631914186352960152370565379123610700064879806687825075875528029922709070309017765331210018055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (24062126773916311901158253408822439379846579085229368124960068262524746714516337613673734312907560202049257044987177060750676 : Int) * 23742016422506207695508129032617631914186352960152370565379123610700064879806687825075875528029922709070309017765331210018055 = (24062126773916311901158253408822439379846579085229368124960068262524746714516337613673734312907560202049257044987177060750676 : Int) * 23742016422506207695508129032617631914186352960152370565379123610700064879806687825075875528029922709070309017765331210018055 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G029082P08LogY ^ 2) * q11EdgeS000G029082P08LogH1)) = q11EdgeS000G029082P08LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G029082P08LogY ^ 2) 0 5 q11EdgeS000G029082P08LogH1 q11EdgeS000G029082P08LogH0 q11EdgeS000G029082P08LogH1_exact hBridge32
theorem q11EdgeS000G029082P08LogP0_exact : (q11EdgeS000G029082P08LogY ^ 2) ^ (0 : Nat) = q11EdgeS000G029082P08LogP0 := by
  have hBridge1 : q11EdgeS000G029082P08LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G029082P08LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS000G029082P08LogP1_exact : (q11EdgeS000G029082P08LogY ^ 2) ^ (1 : Nat) = q11EdgeS000G029082P08LogP1 := by
  have hBridge1 : q11EdgeS000G029082P08LogP1 = N3.frac (132884055732401768822769) (3365355767685269249652721) := rfl
  have hBridge2 : q11EdgeS000G029082P08LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G029082P08LogY = N3.frac (-364532653863) (1834490601689) := rfl
  have hInt4 : (1834490601689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1834490601689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3365355767685269249652721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-364532653863 : Int) * (-364532653863 : Int) * (3365355767685269249652721 : Int) = (132884055732401768822769 : Int) * 1834490601689 * 1834490601689 := rfl
  have hBridge8 : (q11EdgeS000G029082P08LogY * q11EdgeS000G029082P08LogY) = N3.frac (132884055732401768822769) (3365355767685269249652721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G029082P08LogY ^ 2) = (q11EdgeS000G029082P08LogY * q11EdgeS000G029082P08LogY) := pow_two q11EdgeS000G029082P08LogY
  have hBridge10 : (q11EdgeS000G029082P08LogY ^ 2) = N3.frac (132884055732401768822769) (3365355767685269249652721) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3365355767685269249652721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3365355767685269249652721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (132884055732401768822769 : Int) * (3365355767685269249652721 : Int) = (132884055732401768822769 : Int) * 1 * 3365355767685269249652721 := rfl
  have hBridge15 : (q11EdgeS000G029082P08LogP0 * (q11EdgeS000G029082P08LogY ^ 2)) = N3.frac (132884055732401768822769) (3365355767685269249652721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3365355767685269249652721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3365355767685269249652721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (132884055732401768822769 : Int) * 3365355767685269249652721 = (132884055732401768822769 : Int) * 3365355767685269249652721 := rfl
  have hBridge19 : (q11EdgeS000G029082P08LogP0 * (q11EdgeS000G029082P08LogY ^ 2)) = q11EdgeS000G029082P08LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G029082P08LogY ^ 2) 0 q11EdgeS000G029082P08LogP0 q11EdgeS000G029082P08LogP1 q11EdgeS000G029082P08LogP0_exact hBridge19
theorem q11EdgeS000G029082P08LogP2_exact : (q11EdgeS000G029082P08LogY ^ 2) ^ (2 : Nat) = q11EdgeS000G029082P08LogP2 := by
  have hBridge1 : q11EdgeS000G029082P08LogP2 = N3.frac (17658172267892059397096593071310765188132827361) (11325619443092507932002688673703617260379102703841) := rfl
  have hBridge2 : q11EdgeS000G029082P08LogP1 = N3.frac (132884055732401768822769) (3365355767685269249652721) := rfl
  have hBridge3 : q11EdgeS000G029082P08LogY = N3.frac (-364532653863) (1834490601689) := rfl
  have hInt4 : (1834490601689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1834490601689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3365355767685269249652721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-364532653863 : Int) * (-364532653863 : Int) * (3365355767685269249652721 : Int) = (132884055732401768822769 : Int) * 1834490601689 * 1834490601689 := rfl
  have hBridge8 : (q11EdgeS000G029082P08LogY * q11EdgeS000G029082P08LogY) = N3.frac (132884055732401768822769) (3365355767685269249652721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G029082P08LogY ^ 2) = (q11EdgeS000G029082P08LogY * q11EdgeS000G029082P08LogY) := pow_two q11EdgeS000G029082P08LogY
  have hBridge10 : (q11EdgeS000G029082P08LogY ^ 2) = N3.frac (132884055732401768822769) (3365355767685269249652721) := hBridge9.trans hBridge8
  have hInt11 : (3365355767685269249652721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3365355767685269249652721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (11325619443092507932002688673703617260379102703841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (132884055732401768822769 : Int) * (132884055732401768822769 : Int) * (11325619443092507932002688673703617260379102703841 : Int) = (17658172267892059397096593071310765188132827361 : Int) * 3365355767685269249652721 * 3365355767685269249652721 := rfl
  have hBridge15 : (q11EdgeS000G029082P08LogP1 * (q11EdgeS000G029082P08LogY ^ 2)) = N3.frac (17658172267892059397096593071310765188132827361) (11325619443092507932002688673703617260379102703841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (11325619443092507932002688673703617260379102703841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (11325619443092507932002688673703617260379102703841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (17658172267892059397096593071310765188132827361 : Int) * 11325619443092507932002688673703617260379102703841 = (17658172267892059397096593071310765188132827361 : Int) * 11325619443092507932002688673703617260379102703841 := rfl
  have hBridge19 : (q11EdgeS000G029082P08LogP1 * (q11EdgeS000G029082P08LogY ^ 2)) = q11EdgeS000G029082P08LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G029082P08LogY ^ 2) 1 q11EdgeS000G029082P08LogP1 q11EdgeS000G029082P08LogP2 q11EdgeS000G029082P08LogP1_exact hBridge19
theorem q11EdgeS000G029082P08LogP3_exact : (q11EdgeS000G029082P08LogY ^ 2) ^ (3 : Nat) = q11EdgeS000G029082P08LogP3 := by
  have hBridge1 : q11EdgeS000G029082P08LogP3 = N3.frac (2346489547778919758168361188276519293646249264255251196110032482982609) (38114738715419798621078762984158859999271964693048526328013899781362801361) := rfl
  have hBridge2 : q11EdgeS000G029082P08LogP2 = N3.frac (17658172267892059397096593071310765188132827361) (11325619443092507932002688673703617260379102703841) := rfl
  have hBridge3 : q11EdgeS000G029082P08LogY = N3.frac (-364532653863) (1834490601689) := rfl
  have hInt4 : (1834490601689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1834490601689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3365355767685269249652721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-364532653863 : Int) * (-364532653863 : Int) * (3365355767685269249652721 : Int) = (132884055732401768822769 : Int) * 1834490601689 * 1834490601689 := rfl
  have hBridge8 : (q11EdgeS000G029082P08LogY * q11EdgeS000G029082P08LogY) = N3.frac (132884055732401768822769) (3365355767685269249652721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G029082P08LogY ^ 2) = (q11EdgeS000G029082P08LogY * q11EdgeS000G029082P08LogY) := pow_two q11EdgeS000G029082P08LogY
  have hBridge10 : (q11EdgeS000G029082P08LogY ^ 2) = N3.frac (132884055732401768822769) (3365355767685269249652721) := hBridge9.trans hBridge8
  have hInt11 : (11325619443092507932002688673703617260379102703841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3365355767685269249652721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (38114738715419798621078762984158859999271964693048526328013899781362801361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (17658172267892059397096593071310765188132827361 : Int) * (132884055732401768822769 : Int) * (38114738715419798621078762984158859999271964693048526328013899781362801361 : Int) = (2346489547778919758168361188276519293646249264255251196110032482982609 : Int) * 11325619443092507932002688673703617260379102703841 * 3365355767685269249652721 := rfl
  have hBridge15 : (q11EdgeS000G029082P08LogP2 * (q11EdgeS000G029082P08LogY ^ 2)) = N3.frac (2346489547778919758168361188276519293646249264255251196110032482982609) (38114738715419798621078762984158859999271964693048526328013899781362801361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (38114738715419798621078762984158859999271964693048526328013899781362801361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (38114738715419798621078762984158859999271964693048526328013899781362801361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2346489547778919758168361188276519293646249264255251196110032482982609 : Int) * 38114738715419798621078762984158859999271964693048526328013899781362801361 = (2346489547778919758168361188276519293646249264255251196110032482982609 : Int) * 38114738715419798621078762984158859999271964693048526328013899781362801361 := rfl
  have hBridge19 : (q11EdgeS000G029082P08LogP2 * (q11EdgeS000G029082P08LogY ^ 2)) = q11EdgeS000G029082P08LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G029082P08LogY ^ 2) 2 q11EdgeS000G029082P08LogP2 q11EdgeS000G029082P08LogP3 q11EdgeS000G029082P08LogP2_exact hBridge19
theorem q11EdgeS000G029082P08LogP4_exact : (q11EdgeS000G029082P08LogY ^ 2) ^ (4 : Nat) = q11EdgeS000G029082P08LogP4 := by
  have hBridge1 : q11EdgeS000G029082P08LogP4 = N3.frac (311811047842552196302451370151956551490177307844711964405977382737578862845643060843830224321) (128269655769755049515651303259830554998448214323351637938377586509135482597600110651379556956153281) := rfl
  have hBridge2 : q11EdgeS000G029082P08LogP3 = N3.frac (2346489547778919758168361188276519293646249264255251196110032482982609) (38114738715419798621078762984158859999271964693048526328013899781362801361) := rfl
  have hBridge3 : q11EdgeS000G029082P08LogY = N3.frac (-364532653863) (1834490601689) := rfl
  have hInt4 : (1834490601689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1834490601689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3365355767685269249652721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-364532653863 : Int) * (-364532653863 : Int) * (3365355767685269249652721 : Int) = (132884055732401768822769 : Int) * 1834490601689 * 1834490601689 := rfl
  have hBridge8 : (q11EdgeS000G029082P08LogY * q11EdgeS000G029082P08LogY) = N3.frac (132884055732401768822769) (3365355767685269249652721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G029082P08LogY ^ 2) = (q11EdgeS000G029082P08LogY * q11EdgeS000G029082P08LogY) := pow_two q11EdgeS000G029082P08LogY
  have hBridge10 : (q11EdgeS000G029082P08LogY ^ 2) = N3.frac (132884055732401768822769) (3365355767685269249652721) := hBridge9.trans hBridge8
  have hInt11 : (38114738715419798621078762984158859999271964693048526328013899781362801361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3365355767685269249652721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (128269655769755049515651303259830554998448214323351637938377586509135482597600110651379556956153281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2346489547778919758168361188276519293646249264255251196110032482982609 : Int) * (132884055732401768822769 : Int) * (128269655769755049515651303259830554998448214323351637938377586509135482597600110651379556956153281 : Int) = (311811047842552196302451370151956551490177307844711964405977382737578862845643060843830224321 : Int) * 38114738715419798621078762984158859999271964693048526328013899781362801361 * 3365355767685269249652721 := rfl
  have hBridge15 : (q11EdgeS000G029082P08LogP3 * (q11EdgeS000G029082P08LogY ^ 2)) = N3.frac (311811047842552196302451370151956551490177307844711964405977382737578862845643060843830224321) (128269655769755049515651303259830554998448214323351637938377586509135482597600110651379556956153281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (128269655769755049515651303259830554998448214323351637938377586509135482597600110651379556956153281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (128269655769755049515651303259830554998448214323351637938377586509135482597600110651379556956153281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (311811047842552196302451370151956551490177307844711964405977382737578862845643060843830224321 : Int) * 128269655769755049515651303259830554998448214323351637938377586509135482597600110651379556956153281 = (311811047842552196302451370151956551490177307844711964405977382737578862845643060843830224321 : Int) * 128269655769755049515651303259830554998448214323351637938377586509135482597600110651379556956153281 := rfl
  have hBridge19 : (q11EdgeS000G029082P08LogP3 * (q11EdgeS000G029082P08LogY ^ 2)) = q11EdgeS000G029082P08LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G029082P08LogY ^ 2) 3 q11EdgeS000G029082P08LogP3 q11EdgeS000G029082P08LogP4 q11EdgeS000G029082P08LogP3_exact hBridge19
theorem q11EdgeS000G029082P08LogP5_exact : (q11EdgeS000G029082P08LogY ^ 2) ^ (5 : Nat) = q11EdgeS000G029082P08LogP5 := by
  have hBridge1 : q11EdgeS000G029082P08LogP5 = N3.frac (41434716659488300372192022732665226978718071674532670949250946436233203304574933412733394202933825366954349362364849) (431673025863749230827420527865775125712479144730043101188711338376364815996485233183197736873271321983096527595733294727601) := rfl
  have hBridge2 : q11EdgeS000G029082P08LogP4 = N3.frac (311811047842552196302451370151956551490177307844711964405977382737578862845643060843830224321) (128269655769755049515651303259830554998448214323351637938377586509135482597600110651379556956153281) := rfl
  have hBridge3 : q11EdgeS000G029082P08LogY = N3.frac (-364532653863) (1834490601689) := rfl
  have hInt4 : (1834490601689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1834490601689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3365355767685269249652721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-364532653863 : Int) * (-364532653863 : Int) * (3365355767685269249652721 : Int) = (132884055732401768822769 : Int) * 1834490601689 * 1834490601689 := rfl
  have hBridge8 : (q11EdgeS000G029082P08LogY * q11EdgeS000G029082P08LogY) = N3.frac (132884055732401768822769) (3365355767685269249652721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G029082P08LogY ^ 2) = (q11EdgeS000G029082P08LogY * q11EdgeS000G029082P08LogY) := pow_two q11EdgeS000G029082P08LogY
  have hBridge10 : (q11EdgeS000G029082P08LogY ^ 2) = N3.frac (132884055732401768822769) (3365355767685269249652721) := hBridge9.trans hBridge8
  have hInt11 : (128269655769755049515651303259830554998448214323351637938377586509135482597600110651379556956153281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3365355767685269249652721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (431673025863749230827420527865775125712479144730043101188711338376364815996485233183197736873271321983096527595733294727601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (311811047842552196302451370151956551490177307844711964405977382737578862845643060843830224321 : Int) * (132884055732401768822769 : Int) * (431673025863749230827420527865775125712479144730043101188711338376364815996485233183197736873271321983096527595733294727601 : Int) = (41434716659488300372192022732665226978718071674532670949250946436233203304574933412733394202933825366954349362364849 : Int) * 128269655769755049515651303259830554998448214323351637938377586509135482597600110651379556956153281 * 3365355767685269249652721 := rfl
  have hBridge15 : (q11EdgeS000G029082P08LogP4 * (q11EdgeS000G029082P08LogY ^ 2)) = N3.frac (41434716659488300372192022732665226978718071674532670949250946436233203304574933412733394202933825366954349362364849) (431673025863749230827420527865775125712479144730043101188711338376364815996485233183197736873271321983096527595733294727601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (431673025863749230827420527865775125712479144730043101188711338376364815996485233183197736873271321983096527595733294727601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (431673025863749230827420527865775125712479144730043101188711338376364815996485233183197736873271321983096527595733294727601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (41434716659488300372192022732665226978718071674532670949250946436233203304574933412733394202933825366954349362364849 : Int) * 431673025863749230827420527865775125712479144730043101188711338376364815996485233183197736873271321983096527595733294727601 = (41434716659488300372192022732665226978718071674532670949250946436233203304574933412733394202933825366954349362364849 : Int) * 431673025863749230827420527865775125712479144730043101188711338376364815996485233183197736873271321983096527595733294727601 := rfl
  have hBridge19 : (q11EdgeS000G029082P08LogP4 * (q11EdgeS000G029082P08LogY ^ 2)) = q11EdgeS000G029082P08LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G029082P08LogY ^ 2) 4 q11EdgeS000G029082P08LogP4 q11EdgeS000G029082P08LogP5 q11EdgeS000G029082P08LogP4_exact hBridge19
theorem q11EdgeS000G029082P08LogP6_exact : (q11EdgeS000G029082P08LogY ^ 2) ^ (6 : Nat) = q11EdgeS000G029082P08LogP6 := by
  have hBridge1 : q11EdgeS000G029082P08LogP6 = N3.frac (5506013197835719350594370778487761212255718008959191749748502865611669570566066512206282225269364627353683443871980336212046139176596446881) (1452733307344720880735844916035516896674309721153425988011488301419745439187618681527708112732893822045744032660227966721607398496060428709543452321) := rfl
  have hBridge2 : q11EdgeS000G029082P08LogP5 = N3.frac (41434716659488300372192022732665226978718071674532670949250946436233203304574933412733394202933825366954349362364849) (431673025863749230827420527865775125712479144730043101188711338376364815996485233183197736873271321983096527595733294727601) := rfl
  have hBridge3 : q11EdgeS000G029082P08LogY = N3.frac (-364532653863) (1834490601689) := rfl
  have hInt4 : (1834490601689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1834490601689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3365355767685269249652721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-364532653863 : Int) * (-364532653863 : Int) * (3365355767685269249652721 : Int) = (132884055732401768822769 : Int) * 1834490601689 * 1834490601689 := rfl
  have hBridge8 : (q11EdgeS000G029082P08LogY * q11EdgeS000G029082P08LogY) = N3.frac (132884055732401768822769) (3365355767685269249652721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G029082P08LogY ^ 2) = (q11EdgeS000G029082P08LogY * q11EdgeS000G029082P08LogY) := pow_two q11EdgeS000G029082P08LogY
  have hBridge10 : (q11EdgeS000G029082P08LogY ^ 2) = N3.frac (132884055732401768822769) (3365355767685269249652721) := hBridge9.trans hBridge8
  have hInt11 : (431673025863749230827420527865775125712479144730043101188711338376364815996485233183197736873271321983096527595733294727601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3365355767685269249652721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1452733307344720880735844916035516896674309721153425988011488301419745439187618681527708112732893822045744032660227966721607398496060428709543452321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (41434716659488300372192022732665226978718071674532670949250946436233203304574933412733394202933825366954349362364849 : Int) * (132884055732401768822769 : Int) * (1452733307344720880735844916035516896674309721153425988011488301419745439187618681527708112732893822045744032660227966721607398496060428709543452321 : Int) = (5506013197835719350594370778487761212255718008959191749748502865611669570566066512206282225269364627353683443871980336212046139176596446881 : Int) * 431673025863749230827420527865775125712479144730043101188711338376364815996485233183197736873271321983096527595733294727601 * 3365355767685269249652721 := rfl
  have hBridge15 : (q11EdgeS000G029082P08LogP5 * (q11EdgeS000G029082P08LogY ^ 2)) = N3.frac (5506013197835719350594370778487761212255718008959191749748502865611669570566066512206282225269364627353683443871980336212046139176596446881) (1452733307344720880735844916035516896674309721153425988011488301419745439187618681527708112732893822045744032660227966721607398496060428709543452321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1452733307344720880735844916035516896674309721153425988011488301419745439187618681527708112732893822045744032660227966721607398496060428709543452321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1452733307344720880735844916035516896674309721153425988011488301419745439187618681527708112732893822045744032660227966721607398496060428709543452321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (5506013197835719350594370778487761212255718008959191749748502865611669570566066512206282225269364627353683443871980336212046139176596446881 : Int) * 1452733307344720880735844916035516896674309721153425988011488301419745439187618681527708112732893822045744032660227966721607398496060428709543452321 = (5506013197835719350594370778487761212255718008959191749748502865611669570566066512206282225269364627353683443871980336212046139176596446881 : Int) * 1452733307344720880735844916035516896674309721153425988011488301419745439187618681527708112732893822045744032660227966721607398496060428709543452321 := rfl
  have hBridge19 : (q11EdgeS000G029082P08LogP5 * (q11EdgeS000G029082P08LogY ^ 2)) = q11EdgeS000G029082P08LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G029082P08LogY ^ 2) 5 q11EdgeS000G029082P08LogP5 q11EdgeS000G029082P08LogP6 q11EdgeS000G029082P08LogP5_exact hBridge19
def q11EdgeS000G029082P08LogPositive : QI := ⟨((39907830823 : Rat) / 137438953472), ((319262650035 : Rat) / 1099511627776)⟩
theorem q11EdgeS000G029082P08LogPositive_exact : logPos q11EdgeS000G029082P08LogArgument q11EdgeS000G029082P08LogK = q11EdgeS000G029082P08LogPositive := by
  refine q11LogPos082_exact q11EdgeS000G029082P08LogArgument q11EdgeS000G029082P08LogK q11EdgeS000G029082P08LogDown q11EdgeS000G029082P08LogUp q11EdgeS000G029082P08LogY q11EdgeS000G029082P08LogH0 q11EdgeS000G029082P08LogP6 q11EdgeS000G029082P08LogPositive
    q11EdgeS000G029082P08LogDown_exact q11EdgeS000G029082P08LogUp_exact q11EdgeS000G029082P08LogY_exact q11EdgeS000G029082P08LogH0_exact q11EdgeS000G029082P08LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G029082P08LogDown = N3.frac (734978973913) (1099511627776) := rfl
  have hBridge5 : q11EdgeS000G029082P08LogUp = N3.frac (367489486957) (549755813888) := rfl
  have hBridge6 : q11EdgeS000G029082P08LogY = N3.frac (-364532653863) (1834490601689) := rfl
  have hBridge7 : q11EdgeS000G029082P08LogH0 = N3.frac (24062126773916311901158253408822439379846579085229368124960068262524746714516337613673734312907560202049257044987177060750676) (23742016422506207695508129032617631914186352960152370565379123610700064879806687825075875528029922709070309017765331210018055) := rfl
  have hBridge8 : q11EdgeS000G029082P08LogP6 = N3.frac (5506013197835719350594370778487761212255718008959191749748502865611669570566066512206282225269364627353683443871980336212046139176596446881) (1452733307344720880735844916035516896674309721153425988011488301419745439187618681527708112732893822045744032660227966721607398496060428709543452321) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (734978973913 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 734978973912 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS000G029082P08LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1834490601689 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1834490601688 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-364532653863 : Int) * 1 < (0 : Int) * 1834490601689 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 364532653862 rfl
  have hBridge16 : q11EdgeS000G029082P08LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS000G029082P08LogY) = N3.frac (364532653863) (1834490601689) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-364532653863) (1834490601689))
  have hInt18 : (1834490601689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (23742016422506207695508129032617631914186352960152370565379123610700064879806687825075875528029922709070309017765331210018055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (43554505992233532196670309731637369076926051456742448519602041584992668219867908214229633679494083495358556087805485041670392141503494895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-364532653863 : Int) * (24062126773916311901158253408822439379846579085229368124960068262524746714516337613673734312907560202049257044987177060750676 : Int) * (43554505992233532196670309731637369076926051456742448519602041584992668219867908214229633679494083495358556087805485041670392141503494895 : Int) = (-8771430930483659783194469058663910124880913391720572426658273894639785308554530576783774806101757776249456161656624834760119897251261388 : Int) * 1834490601689 * 23742016422506207695508129032617631914186352960152370565379123610700064879806687825075875528029922709070309017765331210018055 := rfl
  have hBridge22 : (q11EdgeS000G029082P08LogY * q11EdgeS000G029082P08LogH0) = N3.frac (-8771430930483659783194469058663910124880913391720572426658273894639785308554530576783774806101757776249456161656624834760119897251261388) (43554505992233532196670309731637369076926051456742448519602041584992668219867908214229633679494083495358556087805485041670392141503494895) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (43554505992233532196670309731637369076926051456742448519602041584992668219867908214229633679494083495358556087805485041670392141503494895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (43554505992233532196670309731637369076926051456742448519602041584992668219867908214229633679494083495358556087805485041670392141503494895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-8771430930483659783194469058663910124880913391720572426658273894639785308554530576783774806101757776249456161656624834760119897251261388 : Int) * (43554505992233532196670309731637369076926051456742448519602041584992668219867908214229633679494083495358556087805485041670392141503494895 : Int) = (-17542861860967319566388938117327820249761826783441144853316547789279570617109061153567549612203515552498912323313249669520239794502522776 : Int) * 1 * 43554505992233532196670309731637369076926051456742448519602041584992668219867908214229633679494083495358556087805485041670392141503494895 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS000G029082P08LogY * q11EdgeS000G029082P08LogH0)) = N3.frac (-17542861860967319566388938117327820249761826783441144853316547789279570617109061153567549612203515552498912323313249669520239794502522776) (43554505992233532196670309731637369076926051456742448519602041584992668219867908214229633679494083495358556087805485041670392141503494895) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1834490601689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1452733307344720880735844916035516896674309721153425988011488301419745439187618681527708112732893822045744032660227966721607398496060428709543452321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2665025599084467971438862149087787076274180483427490251830924474715893403680508154434862125452533029746847863356542869971026625224271889559473657664841573570169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (364532653863 : Int) * (5506013197835719350594370778487761212255718008959191749748502865611669570566066512206282225269364627353683443871980336212046139176596446881 : Int) * (2665025599084467971438862149087787076274180483427490251830924474715893403680508154434862125452533029746847863356542869971026625224271889559473657664841573570169 : Int) = (2007121603211758022767828906310760904569010926402456579003316312412482349340689776867528342878206687641056268523058396384728179823447756401307238951303 : Int) * 1834490601689 * 1452733307344720880735844916035516896674309721153425988011488301419745439187618681527708112732893822045744032660227966721607398496060428709543452321 := rfl
  have hBridge32 : ((-q11EdgeS000G029082P08LogY) * q11EdgeS000G029082P08LogP6) = N3.frac (2007121603211758022767828906310760904569010926402456579003316312412482349340689776867528342878206687641056268523058396384728179823447756401307238951303) (2665025599084467971438862149087787076274180483427490251830924474715893403680508154434862125452533029746847863356542869971026625224271889559473657664841573570169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1834490601689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1834490601689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (3365355767685269249652721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-364532653863 : Int) * (-364532653863 : Int) * (3365355767685269249652721 : Int) = (132884055732401768822769 : Int) * 1834490601689 * 1834490601689 := rfl
  have hBridge37 : (q11EdgeS000G029082P08LogY * q11EdgeS000G029082P08LogY) = N3.frac (132884055732401768822769) (3365355767685269249652721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS000G029082P08LogY ^ 2) = (q11EdgeS000G029082P08LogY * q11EdgeS000G029082P08LogY) := pow_two q11EdgeS000G029082P08LogY
  have hBridge39 : (q11EdgeS000G029082P08LogY ^ 2) = N3.frac (132884055732401768822769) (3365355767685269249652721) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (3365355767685269249652721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (3365355767685269249652721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 3365355767685269249652721 - (132884055732401768822769 : Int) * 1) * (3365355767685269249652721 : Int) = (3232471711952867480829952 : Int) * 1 * 3365355767685269249652721 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS000G029082P08LogY ^ 2)) = N3.frac (3232471711952867480829952) (3365355767685269249652721) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (2665025599084467971438862149087787076274180483427490251830924474715893403680508154434862125452533029746847863356542869971026625224271889559473657664841573570169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3365355767685269249652721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (2559794700872300926090128715529674621638642494934593738010124810724793432087630266580568602440683036987954550951517001614525352503768285954746895189393149001728 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3232471711952867480829952 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (2007121603211758022767828906310760904569010926402456579003316312412482349340689776867528342878206687641056268523058396384728179823447756401307238951303 : Int) * 3365355767685269249652721 * (2559794700872300926090128715529674621638642494934593738010124810724793432087630266580568602440683036987954550951517001614525352503768285954746895189393149001728 : Int) = (2007121603211758022767828906310760904569010926402456579003316312412482349340689776867528342878206687641056268523058396384728179823447756401307238951303 : Int) * 2665025599084467971438862149087787076274180483427490251830924474715893403680508154434862125452533029746847863356542869971026625224271889559473657664841573570169 * (3232471711952867480829952 : Int) := rfl
  have hBridge50 : (((-q11EdgeS000G029082P08LogY) * q11EdgeS000G029082P08LogP6) / ((1 : Rat) - (q11EdgeS000G029082P08LogY ^ 2))) = N3.frac (2007121603211758022767828906310760904569010926402456579003316312412482349340689776867528342878206687641056268523058396384728179823447756401307238951303) (2559794700872300926090128715529674621638642494934593738010124810724793432087630266580568602440683036987954550951517001614525352503768285954746895189393149001728) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (2559794700872300926090128715529674621638642494934593738010124810724793432087630266580568602440683036987954550951517001614525352503768285954746895189393149001728 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (1279897350436150463045064357764837310819321247467296869005062405362396716043815133290284301220341518493977275475758500807262676251884142977373447594696574500864 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (2007121603211758022767828906310760904569010926402456579003316312412482349340689776867528342878206687641056268523058396384728179823447756401307238951303 : Int) * (1279897350436150463045064357764837310819321247467296869005062405362396716043815133290284301220341518493977275475758500807262676251884142977373447594696574500864 : Int) = (2007121603211758022767828906310760904569010926402456579003316312412482349340689776867528342878206687641056268523058396384728179823447756401307238951303 : Int) * 1 * 2559794700872300926090128715529674621638642494934593738010124810724793432087630266580568602440683036987954550951517001614525352503768285954746895189393149001728 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS000G029082P08LogY) * q11EdgeS000G029082P08LogP6) / ((1 : Rat) - (q11EdgeS000G029082P08LogY ^ 2)))) = N3.frac (2007121603211758022767828906310760904569010926402456579003316312412482349340689776867528342878206687641056268523058396384728179823447756401307238951303) (1279897350436150463045064357764837310819321247467296869005062405362396716043815133290284301220341518493977275475758500807262676251884142977373447594696574500864) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge61 : (q11EdgeS000G029082P08LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS000G029082P08LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge62 : (q11EdgeS000G029082P08LogK : Rat) = N3.frac (1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS000G029082P08LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((367489486957 : Int) * 1099511627776 - (734978973913 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS000G029082P08LogUp - q11EdgeS000G029082P08LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (734978973913 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (734978973913 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (734978973913 : Int) = (1 : Int) * 1099511627776 * (734978973913 : Int) := rfl
  have hBridge77 : ((q11EdgeS000G029082P08LogUp - q11EdgeS000G029082P08LogDown) / q11EdgeS000G029082P08LogDown) = N3.frac (1) (734978973913) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (43554505992233532196670309731637369076926051456742448519602041584992668219867908214229633679494083495358556087805485041670392141503494895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (1279897350436150463045064357764837310819321247467296869005062405362396716043815133290284301220341518493977275475758500807262676251884142977373447594696574500864 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (70394354273988275467478539677066052095062668610701327795278432294931819382409832330965636567118783517168750151166717544399447193853627863755539617708311597547520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-17542861860967319566388938117327820249761826783441144853316547789279570617109061153567549612203515552498912323313249669520239794502522776 : Int) * 1279897350436150463045064357764837310819321247467296869005062405362396716043815133290284301220341518493977275475758500807262676251884142977373447594696574500864 - (2007121603211758022767828906310760904569010926402456579003316312412482349340689776867528342878206687641056268523058396384728179823447756401307238951303 : Int) * 43554505992233532196670309731637369076926051456742448519602041584992668219867908214229633679494083495358556087805485041670392141503494895) * (70394354273988275467478539677066052095062668610701327795278432294931819382409832330965636567118783517168750151166717544399447193853627863755539617708311597547520 : Int) = (-28353402466528537267575092418433113268664747725691403717666803017327924521487541074183460241920852823042520565646766656912358211875509931916720864640239273815041 : Int) * 43554505992233532196670309731637369076926051456742448519602041584992668219867908214229633679494083495358556087805485041670392141503494895 * 1279897350436150463045064357764837310819321247467296869005062405362396716043815133290284301220341518493977275475758500807262676251884142977373447594696574500864 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS000G029082P08LogY * q11EdgeS000G029082P08LogH0)) - ((2 : Rat) * (((-q11EdgeS000G029082P08LogY) * q11EdgeS000G029082P08LogP6) / ((1 : Rat) - (q11EdgeS000G029082P08LogY ^ 2))))) = N3.frac (-28353402466528537267575092418433113268664747725691403717666803017327924521487541074183460241920852823042520565646766656912358211875509931916720864640239273815041) (70394354273988275467478539677066052095062668610701327795278432294931819382409832330965636567118783517168750151166717544399447193853627863755539617708311597547520) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS000G029082P08LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (70394354273988275467478539677066052095062668610701327795278432294931819382409832330965636567118783517168750151166717544399447193853627863755539617708311597547520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (6713328769110515162227491347986798486238734112806446818855136136525327623597129090401233345710638381687998786083862070503182143578875337958864175577956352000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-28353402466528537267575092418433113268664747725691403717666803017327924521487541074183460241920852823042520565646766656912358211875509931916720864640239273815041 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 70394354273988275467478539677066052095062668610701327795278432294931819382409832330965636567118783517168750151166717544399447193853627863755539617708311597547520) * (6713328769110515162227491347986798486238734112806446818855136136525327623597129090401233345710638381687998786083862070503182143578875337958864175577956352000000000000000000000 : Int) = (1949333736975133105366622960139354003433522676869129804526419463388912065386911279230158694567495004165952406928321137813840540223506588842485205224144298884563430207728926159 : Int) * 70394354273988275467478539677066052095062668610701327795278432294931819382409832330965636567118783517168750151166717544399447193853627863755539617708311597547520 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS000G029082P08LogY * q11EdgeS000G029082P08LogH0)) - ((2 : Rat) * (((-q11EdgeS000G029082P08LogY) * q11EdgeS000G029082P08LogP6) / ((1 : Rat) - (q11EdgeS000G029082P08LogY ^ 2))))) + ((q11EdgeS000G029082P08LogK : Rat) * L2.lo)) = N3.frac (1949333736975133105366622960139354003433522676869129804526419463388912065386911279230158694567495004165952406928321137813840540223506588842485205224144298884563430207728926159) (6713328769110515162227491347986798486238734112806446818855136136525327623597129090401233345710638381687998786083862070503182143578875337958864175577956352000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (43554505992233532196670309731637369076926051456742448519602041584992668219867908214229633679494083495358556087805485041670392141503494895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1279897350436150463045064357764837310819321247467296869005062405362396716043815133290284301220341518493977275475758500807262676251884142977373447594696574500864 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (70394354273988275467478539677066052095062668610701327795278432294931819382409832330965636567118783517168750151166717544399447193853627863755539617708311597547520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-17542861860967319566388938117327820249761826783441144853316547789279570617109061153567549612203515552498912323313249669520239794502522776 : Int) * 1279897350436150463045064357764837310819321247467296869005062405362396716043815133290284301220341518493977275475758500807262676251884142977373447594696574500864 + (2007121603211758022767828906310760904569010926402456579003316312412482349340689776867528342878206687641056268523058396384728179823447756401307238951303 : Int) * 43554505992233532196670309731637369076926051456742448519602041584992668219867908214229633679494083495358556087805485041670392141503494895) * (70394354273988275467478539677066052095062668610701327795278432294931819382409832330965636567118783517168750151166717544399447193853627863755539617708311597547520 : Int) = (-28353402245745160914281709913971933574481048223100201813396579326963130156114482646707584786492735106439784925130577119375934609555410151337467660496442989171711 : Int) * 43554505992233532196670309731637369076926051456742448519602041584992668219867908214229633679494083495358556087805485041670392141503494895 * 1279897350436150463045064357764837310819321247467296869005062405362396716043815133290284301220341518493977275475758500807262676251884142977373447594696574500864 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS000G029082P08LogY * q11EdgeS000G029082P08LogH0)) + ((2 : Rat) * (((-q11EdgeS000G029082P08LogY) * q11EdgeS000G029082P08LogP6) / ((1 : Rat) - (q11EdgeS000G029082P08LogY ^ 2))))) = N3.frac (-28353402245745160914281709913971933574481048223100201813396579326963130156114482646707584786492735106439784925130577119375934609555410151337467660496442989171711) (70394354273988275467478539677066052095062668610701327795278432294931819382409832330965636567118783517168750151166717544399447193853627863755539617708311597547520) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (70394354273988275467478539677066052095062668610701327795278432294931819382409832330965636567118783517168750151166717544399447193853627863755539617708311597547520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (734978973913 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (70394354273988275467478539677066052095062668610701327795278432294931819382409832330965636567118783517168750151166717544399447193853627863755539617708311597547520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-28353402245745160914281709913971933574481048223100201813396579326963130156114482646707584786492735106439784925130577119375934609555410151337467660496442989171711 : Int) * 734978973913 + (1 : Int) * 70394354273988275467478539677066052095062668610701327795278432294931819382409832330965636567118783517168750151166717544399447193853627863755539617708311597547520) * (70394354273988275467478539677066052095062668610701327795278432294931819382409832330965636567118783517168750151166717544399447193853627863755539617708311597547520 : Int) = (-28353402245649383542720709439972951420040562828301159714597412875718763111740786383332679850444071534734191461098291235886190603071753687230330168096454276764671 : Int) * 70394354273988275467478539677066052095062668610701327795278432294931819382409832330965636567118783517168750151166717544399447193853627863755539617708311597547520 * 734978973913 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS000G029082P08LogY * q11EdgeS000G029082P08LogH0)) + ((2 : Rat) * (((-q11EdgeS000G029082P08LogY) * q11EdgeS000G029082P08LogP6) / ((1 : Rat) - (q11EdgeS000G029082P08LogY ^ 2))))) + ((q11EdgeS000G029082P08LogUp - q11EdgeS000G029082P08LogDown) / q11EdgeS000G029082P08LogDown)) = N3.frac (-28353402245649383542720709439972951420040562828301159714597412875718763111740786383332679850444071534734191461098291235886190603071753687230330168096454276764671) (70394354273988275467478539677066052095062668610701327795278432294931819382409832330965636567118783517168750151166717544399447193853627863755539617708311597547520) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS000G029082P08LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (70394354273988275467478539677066052095062668610701327795278432294931819382409832330965636567118783517168750151166717544399447193853627863755539617708311597547520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (6713328769110515162227491347986798486238734112806446818855136136525327623597129090401233345710638381687998786083862070503182143578875337958864175577956352000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-28353402245649383542720709439972951420040562828301159714597412875718763111740786383332679850444071534734191461098291235886190603071753687230330168096454276764671 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 70394354273988275467478539677066052095062668610701327795278432294931819382409832330965636567118783517168750151166717544399447193853627863755539617708311597547520) * (6713328769110515162227491347986798486238734112806446818855136136525327623597129090401233345710638381687998786083862070503182143578875337958864175577956352000000000000000000000 : Int) = (1949333758039810699067487497639177585519290750625091227939167114510038501386021798939336876297688249161002335699873624666804594231506291508843213011623568380920922618170163761 : Int) * 70394354273988275467478539677066052095062668610701327795278432294931819382409832330965636567118783517168750151166717544399447193853627863755539617708311597547520 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS000G029082P08LogY * q11EdgeS000G029082P08LogH0)) + ((2 : Rat) * (((-q11EdgeS000G029082P08LogY) * q11EdgeS000G029082P08LogP6) / ((1 : Rat) - (q11EdgeS000G029082P08LogY ^ 2))))) + ((q11EdgeS000G029082P08LogUp - q11EdgeS000G029082P08LogDown) / q11EdgeS000G029082P08LogDown)) + ((q11EdgeS000G029082P08LogK : Rat) * L2.hi)) = N3.frac (1949333758039810699067487497639177585519290750625091227939167114510038501386021798939336876297688249161002335699873624666804594231506291508843213011623568380920922618170163761) (6713328769110515162227491347986798486238734112806446818855136136525327623597129090401233345710638381687998786083862070503182143578875337958864175577956352000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (6713328769110515162227491347986798486238734112806446818855136136525327623597129090401233345710638381687998786083862070503182143578875337958864175577956352000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (319262646584 : Int) * 6713328769110515162227491347986798486238734112806446818855136136525327623597129090401233345710638381687998786083862070503182143578875337958864175577956352000000000000000000000 ≤ (1949333736975133105366622960139354003433522676869129804526419463388912065386911279230158694567495004165952406928321137813840540223506588842485205224144298884563430207728926159 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5471500839512335721649679102631654941716355574541761139018295505986164285451898005374206347372978383390440791704306690444910405907654443592714253722696698822201417242597392384 rfl
  have hInt115 : (1949333736975133105366622960139354003433522676869129804526419463388912065386911279230158694567495004165952406928321137813840540223506588842485205224144298884563430207728926159 : Int) * 1099511627776 < ((319262646584 : Int)+1) * 6713328769110515162227491347986798486238734112806446818855136136525327623597129090401233345710638381687998786083862070503182143578875337958864175577956352000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1241827929598179440577812245355143544522378538264685679836840630539163338145231085027026998337659998297557994379555380058271737671220894366149921855259653177798582757402607615 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS000G029082P08LogY * q11EdgeS000G029082P08LogH0)) - ((2 : Rat) * (((-q11EdgeS000G029082P08LogY) * q11EdgeS000G029082P08LogP6) / ((1 : Rat) - (q11EdgeS000G029082P08LogY ^ 2))))) + ((q11EdgeS000G029082P08LogK : Rat) * L2.lo))) = N3.frac (319262646584) 1099511627776 := root129_rdn_cert (319262646584 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (6713328769110515162227491347986798486238734112806446818855136136525327623597129090401233345710638381687998786083862070503182143578875337958864175577956352000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((319262650035 : Int)-1) * 6713328769110515162227491347986798486238734112806446818855136136525327623597129090401233345710638381687998786083862070503182143578875337958864175577956352000000000000000000000 < (1949333758039810699067487497639177585519290750625091227939167114510038501386021798939336876297688249161002335699873624666804594231506291508843213011623568380920922618170163761 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5345197034907357681708948600130885436712837232712363081708903481693355288920368842507882497217473805797159664703510047218245063199039061495124385568692481840012471413596225535 rfl
  have hInt119 : (1949333758039810699067487497639177585519290750625091227939167114510038501386021798939336876297688249161002335699873624666804594231506291508843213011623568380920922618170163761 : Int) * 1099511627776 ≤ (319262650035 : Int) * 6713328769110515162227491347986798486238734112806446818855136136525327623597129090401233345710638381687998786083862070503182143578875337958864175577956352000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1368131734203157480518542747855913049525896880094083737146232654831972334676760247893350848493164575890839121380352023284937080379836276463739790009263870159987528586403774464 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS000G029082P08LogY * q11EdgeS000G029082P08LogH0)) + ((2 : Rat) * (((-q11EdgeS000G029082P08LogY) * q11EdgeS000G029082P08LogP6) / ((1 : Rat) - (q11EdgeS000G029082P08LogY ^ 2))))) + ((q11EdgeS000G029082P08LogUp - q11EdgeS000G029082P08LogDown) / q11EdgeS000G029082P08LogDown)) + ((q11EdgeS000G029082P08LogK : Rat) * L2.hi))) = N3.frac (319262650035) 1099511627776 := root129_rup_cert (319262650035 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS000G029082P08LogPositive.lo = N3.frac (39907830823) (137438953472) := rfl
  have hBridge122 : q11EdgeS000G029082P08LogPositive.hi = N3.frac (319262650035) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (319262646584 : Int) * 137438953472 = (39907830823 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS000G029082P08LogY * q11EdgeS000G029082P08LogH0)) - ((2 : Rat) * (((-q11EdgeS000G029082P08LogY) * q11EdgeS000G029082P08LogP6) / ((1 : Rat) - (q11EdgeS000G029082P08LogY ^ 2))))) + ((q11EdgeS000G029082P08LogK : Rat) * L2.lo))) = q11EdgeS000G029082P08LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (319262650035 : Int) * 1099511627776 = (319262650035 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS000G029082P08LogY * q11EdgeS000G029082P08LogH0)) + ((2 : Rat) * (((-q11EdgeS000G029082P08LogY) * q11EdgeS000G029082P08LogP6) / ((1 : Rat) - (q11EdgeS000G029082P08LogY ^ 2))))) + ((q11EdgeS000G029082P08LogUp - q11EdgeS000G029082P08LogDown) / q11EdgeS000G029082P08LogDown)) + ((q11EdgeS000G029082P08LogK : Rat) * L2.hi))) = q11EdgeS000G029082P08LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS000G029082P08LogValue : QI := ⟨((39907830823 : Rat) / 137438953472), ((319262650035 : Rat) / 1099511627776)⟩
theorem q11EdgeS000G029082P08LogValue_exact : logI q11EdgeS000G029082P08LogArgument = q11EdgeS000G029082P08LogValue := by
  refine q11LogI082_exact q11EdgeS000G029082P08LogArgument q11EdgeS000G029082P08LogK q11EdgeS000G029082P08LogPositive q11EdgeS000G029082P08LogValue q11EdgeS000G029082P08LogK_exact q11EdgeS000G029082P08LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G029082P08LogArgument = N3.frac (33457216079003302547210239372100950519364081) (25025612580461848892700651683230752025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (25025612580461848892700651683230752025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25025612580461848892700651683230752024999999 rfl
  have hInt7 : (0 : Int) * 25025612580461848892700651683230752025000000 < (33457216079003302547210239372100950519364081 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 33457216079003302547210239372100950519364080 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS000G029082P08LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G029082P08LogPositive.lo = N3.frac (39907830823) (137438953472) := rfl
  have hBridge10 : q11EdgeS000G029082P08LogPositive.hi = N3.frac (319262650035) (1099511627776) := rfl
  have hBridge11 : q11EdgeS000G029082P08LogValue.lo = N3.frac (39907830823) (137438953472) := rfl
  have hBridge12 : q11EdgeS000G029082P08LogValue.hi = N3.frac (319262650035) (1099511627776) := rfl
  have hInt13 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (39907830823 : Int) * 137438953472 = (39907830823 : Int) * 137438953472 := rfl
  have hBridge16 : q11EdgeS000G029082P08LogPositive.lo = q11EdgeS000G029082P08LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (319262650035 : Int) * 1099511627776 = (319262650035 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS000G029082P08LogPositive.hi = q11EdgeS000G029082P08LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS000G029082P08AtanMagnitude : Rat := ((5778414644550700766759 : Rat) / 259114404550000000000)
def q11EdgeS000G029082P08AtanReduced : Rat := ((259114404550000000000 : Rat) / 5778414644550700766759)
def q11EdgeS000G029082P08AtanRatio : Rat := ((259114404550000000000 : Rat) / 5778414644550700766759)
def q11EdgeS000G029082P08AtanDown : Rat := ((6163007465 : Rat) / 137438953472)
def q11EdgeS000G029082P08AtanUp : Rat := ((49304059721 : Rat) / 1099511627776)
def q11EdgeS000G029082P08AtanIndex : Nat := 0
theorem q11EdgeS000G029082P08AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS000G029082P08AtanArgument = q11EdgeS000G029082P08AtanMagnitude := by
  have hBridge1 : q11EdgeS000G029082P08AtanArgument = N3.frac (5778414644550700766759) (259114404550000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (259114404550000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 259114404549999999999 rfl
  have hInt5 : (0 : Int) * 259114404550000000000 ≤ (5778414644550700766759 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5778414644550700766759 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS000G029082P08AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS000G029082P08AtanMagnitude = N3.frac (5778414644550700766759) (259114404550000000000) := rfl
  have hInt8 : (259114404550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (259114404550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5778414644550700766759 : Int) * 259114404550000000000 = (5778414644550700766759 : Int) * 259114404550000000000 := rfl
  have hBridge11 : q11EdgeS000G029082P08AtanArgument = q11EdgeS000G029082P08AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS000G029082P08AtanReduced_exact : q11AtanPArg082 q11EdgeS000G029082P08AtanMagnitude = q11EdgeS000G029082P08AtanReduced := by
  have hBridge1 : q11EdgeS000G029082P08AtanMagnitude = N3.frac (5778414644550700766759) (259114404550000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (259114404550000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 259114404549999999999 rfl
  have hInt5 : (1 : Int) * 259114404550000000000 < (5778414644550700766759 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5519300240000700766758 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS000G029082P08AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (259114404550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (5778414644550700766759 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5778414644550700766759 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 259114404550000000000 * (5778414644550700766759 : Int) = (259114404550000000000 : Int) * 1 * (5778414644550700766759 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS000G029082P08AtanMagnitude) = N3.frac (259114404550000000000) (5778414644550700766759) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS000G029082P08AtanReduced = N3.frac (259114404550000000000) (5778414644550700766759) := rfl
  have hInt14 : (5778414644550700766759 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5778414644550700766759 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (259114404550000000000 : Int) * 5778414644550700766759 = (259114404550000000000 : Int) * 5778414644550700766759 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS000G029082P08AtanMagnitude) = q11EdgeS000G029082P08AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS000G029082P08AtanIndex_exact : atIdx q11EdgeS000G029082P08AtanReduced = q11EdgeS000G029082P08AtanIndex := by
  have hBridge1 : q11EdgeS000G029082P08AtanReduced = N3.frac (259114404550000000000) (5778414644550700766759) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (5778414644550700766759 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5778414644550700766758 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (259114404550000000000 : Int) * 8 < (1 : Int) * 5778414644550700766759 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3705499408150700766758 rfl
  have hBridge13 : q11EdgeS000G029082P08AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS000G029082P08AtanIndex]
theorem q11EdgeS000G029082P08AtanRatio_exact : (q11EdgeS000G029082P08AtanReduced - (q11EdgeS000G029082P08AtanIndex : Rat) / 4) / (1 + q11EdgeS000G029082P08AtanReduced * ((q11EdgeS000G029082P08AtanIndex : Rat) / 4)) = q11EdgeS000G029082P08AtanRatio := by
  have hBridge1 : q11EdgeS000G029082P08AtanReduced = N3.frac (259114404550000000000) (5778414644550700766759) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS000G029082P08AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS000G029082P08AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS000G029082P08AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS000G029082P08AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (5778414644550700766759 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5778414644550700766759 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((259114404550000000000 : Int) * 1 - (0 : Int) * 5778414644550700766759) * (5778414644550700766759 : Int) = (259114404550000000000 : Int) * 5778414644550700766759 * 1 := rfl
  have hBridge16 : (q11EdgeS000G029082P08AtanReduced - ((q11EdgeS000G029082P08AtanIndex : Rat) / (4 : Rat))) = N3.frac (259114404550000000000) (5778414644550700766759) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (5778414644550700766759 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (259114404550000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 5778414644550700766759 * 1 := rfl
  have hBridge22 : (q11EdgeS000G029082P08AtanReduced * ((q11EdgeS000G029082P08AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS000G029082P08AtanReduced * ((q11EdgeS000G029082P08AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (5778414644550700766759 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (5778414644550700766759 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (259114404550000000000 : Int) * 1 * (5778414644550700766759 : Int) = (259114404550000000000 : Int) * 5778414644550700766759 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS000G029082P08AtanReduced - ((q11EdgeS000G029082P08AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G029082P08AtanReduced * ((q11EdgeS000G029082P08AtanIndex : Rat) / (4 : Rat))))) = N3.frac (259114404550000000000) (5778414644550700766759) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS000G029082P08AtanRatio = N3.frac (259114404550000000000) (5778414644550700766759) := rfl
  have hInt35 : (5778414644550700766759 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (5778414644550700766759 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (259114404550000000000 : Int) * 5778414644550700766759 = (259114404550000000000 : Int) * 5778414644550700766759 := rfl
  have hBridge38 : ((q11EdgeS000G029082P08AtanReduced - ((q11EdgeS000G029082P08AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G029082P08AtanReduced * ((q11EdgeS000G029082P08AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS000G029082P08AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS000G029082P08AtanDown_exact : rdn q11EdgeS000G029082P08AtanRatio = q11EdgeS000G029082P08AtanDown := by
  have hBridge1 : q11EdgeS000G029082P08AtanRatio = N3.frac (259114404550000000000) (5778414644550700766759) := rfl
  have hInt2 : 0 < (5778414644550700766759 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (49304059720 : Int) * 5778414644550700766759 ≤ (259114404550000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5129157608664473152520 rfl
  have hInt4 : (259114404550000000000 : Int) * 1099511627776 < ((49304059720 : Int)+1) * 5778414644550700766759 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 649257035886227614238 rfl
  have hBridge5 : (rdn q11EdgeS000G029082P08AtanRatio) = N3.frac (49304059720) 1099511627776 := root129_rdn_cert (49304059720 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G029082P08AtanDown = N3.frac (6163007465) (137438953472) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (49304059720 : Int) * 137438953472 = (6163007465 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS000G029082P08AtanRatio) = q11EdgeS000G029082P08AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS000G029082P08AtanUp_exact : rup q11EdgeS000G029082P08AtanRatio = q11EdgeS000G029082P08AtanUp := by
  have hBridge1 : q11EdgeS000G029082P08AtanRatio = N3.frac (259114404550000000000) (5778414644550700766759) := rfl
  have hInt2 : 0 < (5778414644550700766759 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((49304059721 : Int)-1) * 5778414644550700766759 < (259114404550000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5129157608664473152519 rfl
  have hInt4 : (259114404550000000000 : Int) * 1099511627776 ≤ (49304059721 : Int) * 5778414644550700766759 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 649257035886227614239 rfl
  have hBridge5 : (rup q11EdgeS000G029082P08AtanRatio) = N3.frac (49304059721) 1099511627776 := root129_rup_cert (49304059721 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G029082P08AtanUp = N3.frac (49304059721) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (49304059721 : Int) * 1099511627776 = (49304059721 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS000G029082P08AtanRatio) = q11EdgeS000G029082P08AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS000G029082P08AtanH0 : Rat := ((1665485256937730140060572807207718177032317259266672713435564753112262027876611396861719161422928210852253714083857 : Rat) / (693 * 2 ^ 370))
def q11EdgeS000G029082P08AtanH1 : Rat := ((29374275826273672271464115148511137308537732102562371994884556636348497889031619043983524351 : Rat) / (693 * 2 ^ 296))
def q11EdgeS000G029082P08AtanH2 : Rat := ((4664112664821134850876903930649488354724405707725906638298733643247797 : Rat) / (3465 * 2 ^ 222))
def q11EdgeS000G029082P08AtanH3 : Rat := ((35269225925519660370398301189669006718791967519 : Rat) / (693 * 2 ^ 148))
def q11EdgeS000G029082P08AtanH4 : Rat := ((207442281297141577866599 : Rat) / (99 * 2 ^ 74))
def q11EdgeS000G029082P08AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G029082P08AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G029082P08AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G029082P08AtanP1 : Rat := ((37982661013645726225 : Rat) / (1 * 2 ^ 74))
def q11EdgeS000G029082P08AtanP2 : Rat := ((1442682537677522986792175294207652750625 : Rat) / (1 * 2 ^ 148))
def q11EdgeS000G029082P08AtanP3 : Rat := ((54796921778911533865770397666374853069673370859896947640625 : Rat) / (1 * 2 ^ 222))
def q11EdgeS000G029082P08AtanP4 : Rat := ((2081332904519657532381343288024225888334943159312107926095655782342128437890625 : Rat) / (1 * 2 ^ 296))
def q11EdgeS000G029082P08AtanP5 : Rat := ((79054562168916818886696396651284414510169908114196844005213931240544702442538038400367385244140625 : Rat) / (1 * 2 ^ 370))
def q11EdgeS000G029082P08AtanP6 : Rat := ((3002702636444149181166067759253039454320698587317884057479659151841100666485241921571099535344545874163772754150390625 : Rat) / (1 * 2 ^ 444))
theorem q11EdgeS000G029082P08AtanH6_exact : hsum (-q11EdgeS000G029082P08AtanDown ^ 2) 6 0 = q11EdgeS000G029082P08AtanH6 := by
  have hBridge1 : q11EdgeS000G029082P08AtanDown = N3.frac (6163007465) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (6163007465 : Int) * (6163007465 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (37982661013645726225 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS000G029082P08AtanDown * q11EdgeS000G029082P08AtanDown) = N3.frac (37982661013645726225) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G029082P08AtanDown ^ 2) = (q11EdgeS000G029082P08AtanDown * q11EdgeS000G029082P08AtanDown) := pow_two q11EdgeS000G029082P08AtanDown
  have hBridge8 : (q11EdgeS000G029082P08AtanDown ^ 2) = N3.frac (37982661013645726225) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G029082P08AtanDown ^ 2)) = N3.frac (-37982661013645726225) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (37982661013645726225) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G029082P08AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS000G029082P08AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS000G029082P08AtanH5_exact : hsum (-q11EdgeS000G029082P08AtanDown ^ 2) 5 1 = q11EdgeS000G029082P08AtanH5 := by
  have hBridge1 : q11EdgeS000G029082P08AtanDown = N3.frac (6163007465) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (6163007465 : Int) * (6163007465 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (37982661013645726225 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS000G029082P08AtanDown * q11EdgeS000G029082P08AtanDown) = N3.frac (37982661013645726225) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G029082P08AtanDown ^ 2) = (q11EdgeS000G029082P08AtanDown * q11EdgeS000G029082P08AtanDown) := pow_two q11EdgeS000G029082P08AtanDown
  have hBridge8 : (q11EdgeS000G029082P08AtanDown ^ 2) = N3.frac (37982661013645726225) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G029082P08AtanDown ^ 2)) = N3.frac (-37982661013645726225) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (37982661013645726225) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G029082P08AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G029082P08AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-37982661013645726225 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS000G029082P08AtanDown ^ 2)) * q11EdgeS000G029082P08AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G029082P08AtanDown ^ 2)) * q11EdgeS000G029082P08AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G029082P08AtanDown ^ 2)) * q11EdgeS000G029082P08AtanH6)) = q11EdgeS000G029082P08AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G029082P08AtanDown ^ 2) 5 0 q11EdgeS000G029082P08AtanH6 q11EdgeS000G029082P08AtanH5 q11EdgeS000G029082P08AtanH6_exact hBridge33
private theorem root158SharedFracBridge_a60212123e5c2385 : q11EdgeS000G029082P08AtanH4 = N3.frac (207442281297141577866599) (((99 * 2 ^ 74 : Nat) : Int)) := by simp only [q11EdgeS000G029082P08AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G029082P08AtanH4_exact : hsum (-q11EdgeS000G029082P08AtanDown ^ 2) 4 2 = q11EdgeS000G029082P08AtanH4 := by
  have hBridge1 : q11EdgeS000G029082P08AtanDown = N3.frac (6163007465) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (6163007465 : Int) * (6163007465 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (37982661013645726225 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS000G029082P08AtanDown * q11EdgeS000G029082P08AtanDown) = N3.frac (37982661013645726225) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G029082P08AtanDown ^ 2) = (q11EdgeS000G029082P08AtanDown * q11EdgeS000G029082P08AtanDown) := pow_two q11EdgeS000G029082P08AtanDown
  have hBridge8 : (q11EdgeS000G029082P08AtanDown ^ 2) = N3.frac (37982661013645726225) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G029082P08AtanDown ^ 2)) = N3.frac (-37982661013645726225) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (37982661013645726225) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G029082P08AtanH4 = N3.frac (207442281297141577866599) (((99 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_a60212123e5c2385
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G029082P08AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-37982661013645726225 : Int) * (1 : Int) * (((11 * 2 ^ 74 : Nat) : Int) : Int) = (-37982661013645726225 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS000G029082P08AtanDown ^ 2)) * q11EdgeS000G029082P08AtanH5) = N3.frac (-37982661013645726225) (((11 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 74 : Nat) : Int) + (-37982661013645726225 : Int) * 9) * (((99 * 2 ^ 74 : Nat) : Int) : Int) = (207442281297141577866599 : Int) * 9 * ((11 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G029082P08AtanDown ^ 2)) * q11EdgeS000G029082P08AtanH5)) = N3.frac (207442281297141577866599) (((99 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (207442281297141577866599 : Int) * ((99 * 2 ^ 74 : Nat) : Int) = (207442281297141577866599 : Int) * ((99 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G029082P08AtanDown ^ 2)) * q11EdgeS000G029082P08AtanH5)) = q11EdgeS000G029082P08AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G029082P08AtanDown ^ 2) 4 1 q11EdgeS000G029082P08AtanH5 q11EdgeS000G029082P08AtanH4 q11EdgeS000G029082P08AtanH5_exact hBridge33
private theorem root158SharedFracBridge_cc15ee557d283fc0 : q11EdgeS000G029082P08AtanH3 = N3.frac (35269225925519660370398301189669006718791967519) (((693 * 2 ^ 148 : Nat) : Int)) := by simp only [q11EdgeS000G029082P08AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G029082P08AtanH3_exact : hsum (-q11EdgeS000G029082P08AtanDown ^ 2) 3 3 = q11EdgeS000G029082P08AtanH3 := by
  have hBridge1 : q11EdgeS000G029082P08AtanDown = N3.frac (6163007465) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (6163007465 : Int) * (6163007465 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (37982661013645726225 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS000G029082P08AtanDown * q11EdgeS000G029082P08AtanDown) = N3.frac (37982661013645726225) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G029082P08AtanDown ^ 2) = (q11EdgeS000G029082P08AtanDown * q11EdgeS000G029082P08AtanDown) := pow_two q11EdgeS000G029082P08AtanDown
  have hBridge8 : (q11EdgeS000G029082P08AtanDown ^ 2) = N3.frac (37982661013645726225) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G029082P08AtanDown ^ 2)) = N3.frac (-37982661013645726225) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (37982661013645726225) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G029082P08AtanH3 = N3.frac (35269225925519660370398301189669006718791967519) (((693 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_cc15ee557d283fc0
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G029082P08AtanH4 = N3.frac (207442281297141577866599) (((99 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_a60212123e5c2385
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-37982661013645726225 : Int) * (207442281297141577866599 : Int) * (((99 * 2 ^ 148 : Nat) : Int) : Int) = (-7879209850406669399182364886571129525858775 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((99 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G029082P08AtanDown ^ 2)) * q11EdgeS000G029082P08AtanH4) = N3.frac (-7879209850406669399182364886571129525858775) (((99 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 148 : Nat) : Int) + (-7879209850406669399182364886571129525858775 : Int) * 7) * (((693 * 2 ^ 148 : Nat) : Int) : Int) = (35269225925519660370398301189669006718791967519 : Int) * 7 * ((99 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G029082P08AtanDown ^ 2)) * q11EdgeS000G029082P08AtanH4)) = N3.frac (35269225925519660370398301189669006718791967519) (((693 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (35269225925519660370398301189669006718791967519 : Int) * ((693 * 2 ^ 148 : Nat) : Int) = (35269225925519660370398301189669006718791967519 : Int) * ((693 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G029082P08AtanDown ^ 2)) * q11EdgeS000G029082P08AtanH4)) = q11EdgeS000G029082P08AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G029082P08AtanDown ^ 2) 3 2 q11EdgeS000G029082P08AtanH4 q11EdgeS000G029082P08AtanH3 q11EdgeS000G029082P08AtanH4_exact hBridge33
private theorem root158SharedFracBridge_a00124b5cd44422b : q11EdgeS000G029082P08AtanH2 = N3.frac (4664112664821134850876903930649488354724405707725906638298733643247797) (((3465 * 2 ^ 222 : Nat) : Int)) := by simp only [q11EdgeS000G029082P08AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G029082P08AtanH2_exact : hsum (-q11EdgeS000G029082P08AtanDown ^ 2) 2 4 = q11EdgeS000G029082P08AtanH2 := by
  have hBridge1 : q11EdgeS000G029082P08AtanDown = N3.frac (6163007465) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (6163007465 : Int) * (6163007465 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (37982661013645726225 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS000G029082P08AtanDown * q11EdgeS000G029082P08AtanDown) = N3.frac (37982661013645726225) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G029082P08AtanDown ^ 2) = (q11EdgeS000G029082P08AtanDown * q11EdgeS000G029082P08AtanDown) := pow_two q11EdgeS000G029082P08AtanDown
  have hBridge8 : (q11EdgeS000G029082P08AtanDown ^ 2) = N3.frac (37982661013645726225) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G029082P08AtanDown ^ 2)) = N3.frac (-37982661013645726225) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (37982661013645726225) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G029082P08AtanH2 = N3.frac (4664112664821134850876903930649488354724405707725906638298733643247797) (((3465 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_a00124b5cd44422b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G029082P08AtanH3 = N3.frac (35269225925519660370398301189669006718791967519) (((693 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_cc15ee557d283fc0
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-37982661013645726225 : Int) * (35269225925519660370398301189669006718791967519 : Int) * (((693 * 2 ^ 222 : Nat) : Int) : Int) = (-1339619052542698709831286635332531896645912695849508810493366485775 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((693 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G029082P08AtanDown ^ 2)) * q11EdgeS000G029082P08AtanH3) = N3.frac (-1339619052542698709831286635332531896645912695849508810493366485775) (((693 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 222 : Nat) : Int) + (-1339619052542698709831286635332531896645912695849508810493366485775 : Int) * 5) * (((3465 * 2 ^ 222 : Nat) : Int) : Int) = (4664112664821134850876903930649488354724405707725906638298733643247797 : Int) * 5 * ((693 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G029082P08AtanDown ^ 2)) * q11EdgeS000G029082P08AtanH3)) = N3.frac (4664112664821134850876903930649488354724405707725906638298733643247797) (((3465 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (4664112664821134850876903930649488354724405707725906638298733643247797 : Int) * ((3465 * 2 ^ 222 : Nat) : Int) = (4664112664821134850876903930649488354724405707725906638298733643247797 : Int) * ((3465 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G029082P08AtanDown ^ 2)) * q11EdgeS000G029082P08AtanH3)) = q11EdgeS000G029082P08AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G029082P08AtanDown ^ 2) 2 3 q11EdgeS000G029082P08AtanH3 q11EdgeS000G029082P08AtanH2 q11EdgeS000G029082P08AtanH3_exact hBridge33
private theorem root158SharedFracBridge_6b4b08c4d79a61b4 : q11EdgeS000G029082P08AtanH1 = N3.frac (29374275826273672271464115148511137308537732102562371994884556636348497889031619043983524351) (((693 * 2 ^ 296 : Nat) : Int)) := by simp only [q11EdgeS000G029082P08AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G029082P08AtanH1_exact : hsum (-q11EdgeS000G029082P08AtanDown ^ 2) 1 5 = q11EdgeS000G029082P08AtanH1 := by
  have hBridge1 : q11EdgeS000G029082P08AtanDown = N3.frac (6163007465) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (6163007465 : Int) * (6163007465 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (37982661013645726225 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS000G029082P08AtanDown * q11EdgeS000G029082P08AtanDown) = N3.frac (37982661013645726225) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G029082P08AtanDown ^ 2) = (q11EdgeS000G029082P08AtanDown * q11EdgeS000G029082P08AtanDown) := pow_two q11EdgeS000G029082P08AtanDown
  have hBridge8 : (q11EdgeS000G029082P08AtanDown ^ 2) = N3.frac (37982661013645726225) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G029082P08AtanDown ^ 2)) = N3.frac (-37982661013645726225) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (37982661013645726225) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G029082P08AtanH1 = N3.frac (29374275826273672271464115148511137308537732102562371994884556636348497889031619043983524351) (((693 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_6b4b08c4d79a61b4
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G029082P08AtanH2 = N3.frac (4664112664821134850876903930649488354724405707725906638298733643247797) (((3465 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_a00124b5cd44422b
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((693 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-37982661013645726225 : Int) * (4664112664821134850876903930649488354724405707725906638298733643247797 : Int) * (((693 * 2 ^ 296 : Nat) : Int) : Int) = (-35431082055470599036569477899259891642842830989582623674721101205382126301554651539275265 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((3465 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G029082P08AtanDown ^ 2)) * q11EdgeS000G029082P08AtanH2) = N3.frac (-35431082055470599036569477899259891642842830989582623674721101205382126301554651539275265) (((693 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 296 : Nat) : Int) + (-35431082055470599036569477899259891642842830989582623674721101205382126301554651539275265 : Int) * 3) * (((693 * 2 ^ 296 : Nat) : Int) : Int) = (29374275826273672271464115148511137308537732102562371994884556636348497889031619043983524351 : Int) * 3 * ((693 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G029082P08AtanDown ^ 2)) * q11EdgeS000G029082P08AtanH2)) = N3.frac (29374275826273672271464115148511137308537732102562371994884556636348497889031619043983524351) (((693 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (29374275826273672271464115148511137308537732102562371994884556636348497889031619043983524351 : Int) * ((693 * 2 ^ 296 : Nat) : Int) = (29374275826273672271464115148511137308537732102562371994884556636348497889031619043983524351 : Int) * ((693 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G029082P08AtanDown ^ 2)) * q11EdgeS000G029082P08AtanH2)) = q11EdgeS000G029082P08AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G029082P08AtanDown ^ 2) 1 4 q11EdgeS000G029082P08AtanH2 q11EdgeS000G029082P08AtanH1 q11EdgeS000G029082P08AtanH2_exact hBridge33
private theorem root158SharedFracBridge_da66b263c2e07ac6 : q11EdgeS000G029082P08AtanH0 = N3.frac (1665485256937730140060572807207718177032317259266672713435564753112262027876611396861719161422928210852253714083857) (((693 * 2 ^ 370 : Nat) : Int)) := by simp only [q11EdgeS000G029082P08AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G029082P08AtanH0_exact : hsum (-q11EdgeS000G029082P08AtanDown ^ 2) 0 6 = q11EdgeS000G029082P08AtanH0 := by
  have hBridge1 : q11EdgeS000G029082P08AtanDown = N3.frac (6163007465) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (6163007465 : Int) * (6163007465 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (37982661013645726225 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS000G029082P08AtanDown * q11EdgeS000G029082P08AtanDown) = N3.frac (37982661013645726225) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G029082P08AtanDown ^ 2) = (q11EdgeS000G029082P08AtanDown * q11EdgeS000G029082P08AtanDown) := pow_two q11EdgeS000G029082P08AtanDown
  have hBridge8 : (q11EdgeS000G029082P08AtanDown ^ 2) = N3.frac (37982661013645726225) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G029082P08AtanDown ^ 2)) = N3.frac (-37982661013645726225) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (37982661013645726225) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G029082P08AtanH0 = N3.frac (1665485256937730140060572807207718177032317259266672713435564753112262027876611396861719161422928210852253714083857) (((693 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_da66b263c2e07ac6
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G029082P08AtanH1 = N3.frac (29374275826273672271464115148511137308537732102562371994884556636348497889031619043983524351) (((693 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_6b4b08c4d79a61b4
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-37982661013645726225 : Int) * (29374275826273672271464115148511137308537732102562371994884556636348497889031619043983524351 : Int) * (((693 * 2 ^ 370 : Nat) : Int) : Int) = (-1115713161230681113095087653092636378343099280236133054191553598082527033518422090312486198851973417704366804975 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((693 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G029082P08AtanDown ^ 2)) * q11EdgeS000G029082P08AtanH1) = N3.frac (-1115713161230681113095087653092636378343099280236133054191553598082527033518422090312486198851973417704366804975) (((693 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 370 : Nat) : Int) + (-1115713161230681113095087653092636378343099280236133054191553598082527033518422090312486198851973417704366804975 : Int) * 1) * (((693 * 2 ^ 370 : Nat) : Int) : Int) = (1665485256937730140060572807207718177032317259266672713435564753112262027876611396861719161422928210852253714083857 : Int) * 1 * ((693 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G029082P08AtanDown ^ 2)) * q11EdgeS000G029082P08AtanH1)) = N3.frac (1665485256937730140060572807207718177032317259266672713435564753112262027876611396861719161422928210852253714083857) (((693 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (1665485256937730140060572807207718177032317259266672713435564753112262027876611396861719161422928210852253714083857 : Int) * ((693 * 2 ^ 370 : Nat) : Int) = (1665485256937730140060572807207718177032317259266672713435564753112262027876611396861719161422928210852253714083857 : Int) * ((693 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G029082P08AtanDown ^ 2)) * q11EdgeS000G029082P08AtanH1)) = q11EdgeS000G029082P08AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G029082P08AtanDown ^ 2) 0 5 q11EdgeS000G029082P08AtanH1 q11EdgeS000G029082P08AtanH0 q11EdgeS000G029082P08AtanH1_exact hBridge33
theorem q11EdgeS000G029082P08AtanP0_exact : (q11EdgeS000G029082P08AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS000G029082P08AtanP0 := by
  have hBridge1 : q11EdgeS000G029082P08AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G029082P08AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_d2a6bd42fd166807 : q11EdgeS000G029082P08AtanP1 = N3.frac (37982661013645726225) (((1 * 2 ^ 74 : Nat) : Int)) := by simp only [q11EdgeS000G029082P08AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G029082P08AtanP1_exact : (q11EdgeS000G029082P08AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS000G029082P08AtanP1 := by
  have hBridge1 : q11EdgeS000G029082P08AtanP1 = N3.frac (37982661013645726225) (((1 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_d2a6bd42fd166807
  have hBridge2 : q11EdgeS000G029082P08AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G029082P08AtanDown = N3.frac (6163007465) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (6163007465 : Int) * (6163007465 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (37982661013645726225 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS000G029082P08AtanDown * q11EdgeS000G029082P08AtanDown) = N3.frac (37982661013645726225) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G029082P08AtanDown ^ 2) = (q11EdgeS000G029082P08AtanDown * q11EdgeS000G029082P08AtanDown) := pow_two q11EdgeS000G029082P08AtanDown
  have hBridge10 : (q11EdgeS000G029082P08AtanDown ^ 2) = N3.frac (37982661013645726225) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (37982661013645726225 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (37982661013645726225 : Int) * 1 * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G029082P08AtanP0 * (q11EdgeS000G029082P08AtanDown ^ 2)) = N3.frac (37982661013645726225) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (37982661013645726225 : Int) * ((1 * 2 ^ 74 : Nat) : Int) = (37982661013645726225 : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G029082P08AtanP0 * (q11EdgeS000G029082P08AtanDown ^ 2)) = q11EdgeS000G029082P08AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G029082P08AtanDown ^ 2) 0 q11EdgeS000G029082P08AtanP0 q11EdgeS000G029082P08AtanP1 q11EdgeS000G029082P08AtanP0_exact hBridge19
private theorem root158SharedFracBridge_c186fc20e8bd38f3 : q11EdgeS000G029082P08AtanP2 = N3.frac (1442682537677522986792175294207652750625) (((1 * 2 ^ 148 : Nat) : Int)) := by simp only [q11EdgeS000G029082P08AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G029082P08AtanP2_exact : (q11EdgeS000G029082P08AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS000G029082P08AtanP2 := by
  have hBridge1 : q11EdgeS000G029082P08AtanP2 = N3.frac (1442682537677522986792175294207652750625) (((1 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_c186fc20e8bd38f3
  have hBridge2 : q11EdgeS000G029082P08AtanP1 = N3.frac (37982661013645726225) (((1 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_d2a6bd42fd166807
  have hBridge3 : q11EdgeS000G029082P08AtanDown = N3.frac (6163007465) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (6163007465 : Int) * (6163007465 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (37982661013645726225 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS000G029082P08AtanDown * q11EdgeS000G029082P08AtanDown) = N3.frac (37982661013645726225) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G029082P08AtanDown ^ 2) = (q11EdgeS000G029082P08AtanDown * q11EdgeS000G029082P08AtanDown) := pow_two q11EdgeS000G029082P08AtanDown
  have hBridge10 : (q11EdgeS000G029082P08AtanDown ^ 2) = N3.frac (37982661013645726225) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (37982661013645726225 : Int) * (37982661013645726225 : Int) * (((1 * 2 ^ 148 : Nat) : Int) : Int) = (1442682537677522986792175294207652750625 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G029082P08AtanP1 * (q11EdgeS000G029082P08AtanDown ^ 2)) = N3.frac (1442682537677522986792175294207652750625) (((1 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1442682537677522986792175294207652750625 : Int) * ((1 * 2 ^ 148 : Nat) : Int) = (1442682537677522986792175294207652750625 : Int) * ((1 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G029082P08AtanP1 * (q11EdgeS000G029082P08AtanDown ^ 2)) = q11EdgeS000G029082P08AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G029082P08AtanDown ^ 2) 1 q11EdgeS000G029082P08AtanP1 q11EdgeS000G029082P08AtanP2 q11EdgeS000G029082P08AtanP1_exact hBridge19
private theorem root158SharedFracBridge_1dc50f72213dfcaf : q11EdgeS000G029082P08AtanP3 = N3.frac (54796921778911533865770397666374853069673370859896947640625) (((1 * 2 ^ 222 : Nat) : Int)) := by simp only [q11EdgeS000G029082P08AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G029082P08AtanP3_exact : (q11EdgeS000G029082P08AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS000G029082P08AtanP3 := by
  have hBridge1 : q11EdgeS000G029082P08AtanP3 = N3.frac (54796921778911533865770397666374853069673370859896947640625) (((1 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_1dc50f72213dfcaf
  have hBridge2 : q11EdgeS000G029082P08AtanP2 = N3.frac (1442682537677522986792175294207652750625) (((1 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_c186fc20e8bd38f3
  have hBridge3 : q11EdgeS000G029082P08AtanDown = N3.frac (6163007465) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (6163007465 : Int) * (6163007465 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (37982661013645726225 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS000G029082P08AtanDown * q11EdgeS000G029082P08AtanDown) = N3.frac (37982661013645726225) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G029082P08AtanDown ^ 2) = (q11EdgeS000G029082P08AtanDown * q11EdgeS000G029082P08AtanDown) := pow_two q11EdgeS000G029082P08AtanDown
  have hBridge10 : (q11EdgeS000G029082P08AtanDown ^ 2) = N3.frac (37982661013645726225) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1442682537677522986792175294207652750625 : Int) * (37982661013645726225 : Int) * (((1 * 2 ^ 222 : Nat) : Int) : Int) = (54796921778911533865770397666374853069673370859896947640625 : Int) * ((1 * 2 ^ 148 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G029082P08AtanP2 * (q11EdgeS000G029082P08AtanDown ^ 2)) = N3.frac (54796921778911533865770397666374853069673370859896947640625) (((1 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (54796921778911533865770397666374853069673370859896947640625 : Int) * ((1 * 2 ^ 222 : Nat) : Int) = (54796921778911533865770397666374853069673370859896947640625 : Int) * ((1 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G029082P08AtanP2 * (q11EdgeS000G029082P08AtanDown ^ 2)) = q11EdgeS000G029082P08AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G029082P08AtanDown ^ 2) 2 q11EdgeS000G029082P08AtanP2 q11EdgeS000G029082P08AtanP3 q11EdgeS000G029082P08AtanP2_exact hBridge19
private theorem root158SharedFracBridge_bd12a03e9f4b1bb9 : q11EdgeS000G029082P08AtanP4 = N3.frac (2081332904519657532381343288024225888334943159312107926095655782342128437890625) (((1 * 2 ^ 296 : Nat) : Int)) := by simp only [q11EdgeS000G029082P08AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G029082P08AtanP4_exact : (q11EdgeS000G029082P08AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS000G029082P08AtanP4 := by
  have hBridge1 : q11EdgeS000G029082P08AtanP4 = N3.frac (2081332904519657532381343288024225888334943159312107926095655782342128437890625) (((1 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_bd12a03e9f4b1bb9
  have hBridge2 : q11EdgeS000G029082P08AtanP3 = N3.frac (54796921778911533865770397666374853069673370859896947640625) (((1 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_1dc50f72213dfcaf
  have hBridge3 : q11EdgeS000G029082P08AtanDown = N3.frac (6163007465) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (6163007465 : Int) * (6163007465 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (37982661013645726225 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS000G029082P08AtanDown * q11EdgeS000G029082P08AtanDown) = N3.frac (37982661013645726225) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G029082P08AtanDown ^ 2) = (q11EdgeS000G029082P08AtanDown * q11EdgeS000G029082P08AtanDown) := pow_two q11EdgeS000G029082P08AtanDown
  have hBridge10 : (q11EdgeS000G029082P08AtanDown ^ 2) = N3.frac (37982661013645726225) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (54796921778911533865770397666374853069673370859896947640625 : Int) * (37982661013645726225 : Int) * (((1 * 2 ^ 296 : Nat) : Int) : Int) = (2081332904519657532381343288024225888334943159312107926095655782342128437890625 : Int) * ((1 * 2 ^ 222 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G029082P08AtanP3 * (q11EdgeS000G029082P08AtanDown ^ 2)) = N3.frac (2081332904519657532381343288024225888334943159312107926095655782342128437890625) (((1 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2081332904519657532381343288024225888334943159312107926095655782342128437890625 : Int) * ((1 * 2 ^ 296 : Nat) : Int) = (2081332904519657532381343288024225888334943159312107926095655782342128437890625 : Int) * ((1 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G029082P08AtanP3 * (q11EdgeS000G029082P08AtanDown ^ 2)) = q11EdgeS000G029082P08AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G029082P08AtanDown ^ 2) 3 q11EdgeS000G029082P08AtanP3 q11EdgeS000G029082P08AtanP4 q11EdgeS000G029082P08AtanP3_exact hBridge19
private theorem root158SharedFracBridge_3c57a9f8caa09756 : q11EdgeS000G029082P08AtanP5 = N3.frac (79054562168916818886696396651284414510169908114196844005213931240544702442538038400367385244140625) (((1 * 2 ^ 370 : Nat) : Int)) := by simp only [q11EdgeS000G029082P08AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G029082P08AtanP5_exact : (q11EdgeS000G029082P08AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS000G029082P08AtanP5 := by
  have hBridge1 : q11EdgeS000G029082P08AtanP5 = N3.frac (79054562168916818886696396651284414510169908114196844005213931240544702442538038400367385244140625) (((1 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_3c57a9f8caa09756
  have hBridge2 : q11EdgeS000G029082P08AtanP4 = N3.frac (2081332904519657532381343288024225888334943159312107926095655782342128437890625) (((1 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_bd12a03e9f4b1bb9
  have hBridge3 : q11EdgeS000G029082P08AtanDown = N3.frac (6163007465) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (6163007465 : Int) * (6163007465 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (37982661013645726225 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS000G029082P08AtanDown * q11EdgeS000G029082P08AtanDown) = N3.frac (37982661013645726225) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G029082P08AtanDown ^ 2) = (q11EdgeS000G029082P08AtanDown * q11EdgeS000G029082P08AtanDown) := pow_two q11EdgeS000G029082P08AtanDown
  have hBridge10 : (q11EdgeS000G029082P08AtanDown ^ 2) = N3.frac (37982661013645726225) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2081332904519657532381343288024225888334943159312107926095655782342128437890625 : Int) * (37982661013645726225 : Int) * (((1 * 2 ^ 370 : Nat) : Int) : Int) = (79054562168916818886696396651284414510169908114196844005213931240544702442538038400367385244140625 : Int) * ((1 * 2 ^ 296 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G029082P08AtanP4 * (q11EdgeS000G029082P08AtanDown ^ 2)) = N3.frac (79054562168916818886696396651284414510169908114196844005213931240544702442538038400367385244140625) (((1 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (79054562168916818886696396651284414510169908114196844005213931240544702442538038400367385244140625 : Int) * ((1 * 2 ^ 370 : Nat) : Int) = (79054562168916818886696396651284414510169908114196844005213931240544702442538038400367385244140625 : Int) * ((1 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G029082P08AtanP4 * (q11EdgeS000G029082P08AtanDown ^ 2)) = q11EdgeS000G029082P08AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G029082P08AtanDown ^ 2) 4 q11EdgeS000G029082P08AtanP4 q11EdgeS000G029082P08AtanP5 q11EdgeS000G029082P08AtanP4_exact hBridge19
private theorem root158SharedFracBridge_b79a33212e91f323 : q11EdgeS000G029082P08AtanP6 = N3.frac (3002702636444149181166067759253039454320698587317884057479659151841100666485241921571099535344545874163772754150390625) (((1 * 2 ^ 444 : Nat) : Int)) := by simp only [q11EdgeS000G029082P08AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G029082P08AtanP6_exact : (q11EdgeS000G029082P08AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS000G029082P08AtanP6 := by
  have hBridge1 : q11EdgeS000G029082P08AtanP6 = N3.frac (3002702636444149181166067759253039454320698587317884057479659151841100666485241921571099535344545874163772754150390625) (((1 * 2 ^ 444 : Nat) : Int)) := root158SharedFracBridge_b79a33212e91f323
  have hBridge2 : q11EdgeS000G029082P08AtanP5 = N3.frac (79054562168916818886696396651284414510169908114196844005213931240544702442538038400367385244140625) (((1 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_3c57a9f8caa09756
  have hBridge3 : q11EdgeS000G029082P08AtanDown = N3.frac (6163007465) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (6163007465 : Int) * (6163007465 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (37982661013645726225 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS000G029082P08AtanDown * q11EdgeS000G029082P08AtanDown) = N3.frac (37982661013645726225) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G029082P08AtanDown ^ 2) = (q11EdgeS000G029082P08AtanDown * q11EdgeS000G029082P08AtanDown) := pow_two q11EdgeS000G029082P08AtanDown
  have hBridge10 : (q11EdgeS000G029082P08AtanDown ^ 2) = N3.frac (37982661013645726225) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (79054562168916818886696396651284414510169908114196844005213931240544702442538038400367385244140625 : Int) * (37982661013645726225 : Int) * (((1 * 2 ^ 444 : Nat) : Int) : Int) = (3002702636444149181166067759253039454320698587317884057479659151841100666485241921571099535344545874163772754150390625 : Int) * ((1 * 2 ^ 370 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G029082P08AtanP5 * (q11EdgeS000G029082P08AtanDown ^ 2)) = N3.frac (3002702636444149181166067759253039454320698587317884057479659151841100666485241921571099535344545874163772754150390625) (((1 * 2 ^ 444 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3002702636444149181166067759253039454320698587317884057479659151841100666485241921571099535344545874163772754150390625 : Int) * ((1 * 2 ^ 444 : Nat) : Int) = (3002702636444149181166067759253039454320698587317884057479659151841100666485241921571099535344545874163772754150390625 : Int) * ((1 * 2 ^ 444 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G029082P08AtanP5 * (q11EdgeS000G029082P08AtanDown ^ 2)) = q11EdgeS000G029082P08AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G029082P08AtanDown ^ 2) 5 q11EdgeS000G029082P08AtanP5 q11EdgeS000G029082P08AtanP6 q11EdgeS000G029082P08AtanP5_exact hBridge19
def q11EdgeS000G029082P08AtanSeries : QI := ⟨((2520556969787851318250738829451724575930581639768220692294817085981280237616311961534749769166236701023109245041513263619684513135650666976274292835 : Rat) / (9009 * 2 ^ 481)), ((2520556969839008297549446490125500483815705708800397544428654234295868310638587565875017389233512869198126574162551920870632557682197746498810929053 : Rat) / (9009 * 2 ^ 481))⟩
def q11EdgeS000G029082P08AtanShifted : QI := ⟨((2520556969787851318250738829451724575930581639768220692294817085981280237616311961534749769166236701023109245041513263619684513135650666976274292835 : Rat) / (9009 * 2 ^ 481)), ((2520556969839008297549446490125500483815705708800397544428654234295868310638587565875017389233512869198126574162551920870632557682197746498810929053 : Rat) / (9009 * 2 ^ 481))⟩
def q11EdgeS000G029082P08AtanPositive : QI := ⟨((8185679359361172806100572971320776289976510618218219003756922462735878453444696698621506726055179516662466315516425341653491382843163609995433755027241318073169139 : Rat) / (859165191650390625 * 2 ^ 481)), ((8185679359366051515853604319317654308165968717913829355759898723396743791198295584618603489667692949440982675412706455176281991513519845707407664819850254537788173 : Rat) / (859165191650390625 * 2 ^ 481))⟩
def q11EdgeS000G029082P08AtanValue : QI := ⟨((1677837773271 : Rat) / 1099511627776), ((1677837773273 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_2897df3106204838 : q11EdgeS000G029082P08AtanSeries.lo = N3.frac (2520556969787851318250738829451724575930581639768220692294817085981280237616311961534749769166236701023109245041513263619684513135650666976274292835) (((9009 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS000G029082P08AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_1a9086f1886b5ba5 : q11EdgeS000G029082P08AtanSeries.hi = N3.frac (2520556969839008297549446490125500483815705708800397544428654234295868310638587565875017389233512869198126574162551920870632557682197746498810929053) (((9009 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS000G029082P08AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G029082P08AtanSeries_exact : atser q11EdgeS000G029082P08AtanRatio = q11EdgeS000G029082P08AtanSeries := by
  refine q11Atser082_exact q11EdgeS000G029082P08AtanRatio q11EdgeS000G029082P08AtanDown q11EdgeS000G029082P08AtanUp q11EdgeS000G029082P08AtanH0 q11EdgeS000G029082P08AtanP6 q11EdgeS000G029082P08AtanSeries
    q11EdgeS000G029082P08AtanDown_exact q11EdgeS000G029082P08AtanUp_exact q11EdgeS000G029082P08AtanH0_exact q11EdgeS000G029082P08AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G029082P08AtanDown = N3.frac (6163007465) (137438953472) := rfl
  have hBridge5 : q11EdgeS000G029082P08AtanUp = N3.frac (49304059721) (1099511627776) := rfl
  have hBridge6 : q11EdgeS000G029082P08AtanH0 = N3.frac (1665485256937730140060572807207718177032317259266672713435564753112262027876611396861719161422928210852253714083857) (((693 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_da66b263c2e07ac6
  have hBridge7 : q11EdgeS000G029082P08AtanP6 = N3.frac (3002702636444149181166067759253039454320698587317884057479659151841100666485241921571099535344545874163772754150390625) (((1 * 2 ^ 444 : Nat) : Int)) := root158SharedFracBridge_b79a33212e91f323
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (137438953472 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 137438953471 rfl
  have hInt10 : (0 : Int) * 137438953472 ≤ (6163007465 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6163007465 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS000G029082P08AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((693 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt14 : (((693 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt15 : (6163007465 : Int) * (1665485256937730140060572807207718177032317259266672713435564753112262027876611396861719161422928210852253714083857 : Int) * (((693 * 2 ^ 407 : Nat) : Int) : Int) = (10264398071354673893348805762997172930666362815108844358615191369921752860839594137762852764583046585641533651972786326992505 : Int) * 137438953472 * ((693 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS000G029082P08AtanDown * q11EdgeS000G029082P08AtanH0) = N3.frac (10264398071354673893348805762997172930666362815108844358615191369921752860839594137762852764583046585641533651972786326992505) (((693 * 2 ^ 407 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (6163007465 : Int) * (3002702636444149181166067759253039454320698587317884057479659151841100666485241921571099535344545874163772754150390625 : Int) * (((1 * 2 ^ 481 : Nat) : Int) : Int) = (18505678763580472459100113004972304980917991897655073774251628438452271901365021274973630964586467569506282116392467154541015625 : Int) * 137438953472 * ((1 * 2 ^ 444 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS000G029082P08AtanDown * q11EdgeS000G029082P08AtanP6) = N3.frac (18505678763580472459100113004972304980917991897655073774251628438452271901365021274973630964586467569506282116392467154541015625) (((1 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (18505678763580472459100113004972304980917991897655073774251628438452271901365021274973630964586467569506282116392467154541015625 : Int) * 1 * (((13 * 2 ^ 481 : Nat) : Int) : Int) = (18505678763580472459100113004972304980917991897655073774251628438452271901365021274973630964586467569506282116392467154541015625 : Int) * ((1 * 2 ^ 481 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS000G029082P08AtanDown * q11EdgeS000G029082P08AtanP6) / (13 : Rat)) = N3.frac (18505678763580472459100113004972304980917991897655073774251628438452271901365021274973630964586467569506282116392467154541015625) (((13 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((693 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt30 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((9009 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt32 : ((10264398071354673893348805762997172930666362815108844358615191369921752860839594137762852764583046585641533651972786326992505 : Int) * ((13 * 2 ^ 481 : Nat) : Int) - (18505678763580472459100113004972304980917991897655073774251628438452271901365021274973630964586467569506282116392467154541015625 : Int) * ((693 * 2 ^ 407 : Nat) : Int)) * (((9009 * 2 ^ 481 : Nat) : Int) : Int) = (2520556969787851318250738829451724575930581639768220692294817085981280237616311961534749769166236701023109245041513263619684513135650666976274292835 : Int) * ((693 * 2 ^ 407 : Nat) : Int) * ((13 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS000G029082P08AtanDown * q11EdgeS000G029082P08AtanH0) - ((q11EdgeS000G029082P08AtanDown * q11EdgeS000G029082P08AtanP6) / (13 : Rat))) = N3.frac (2520556969787851318250738829451724575930581639768220692294817085981280237616311961534749769166236701023109245041513263619684513135650666976274292835) (((9009 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((693 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt35 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((9009 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt37 : ((10264398071354673893348805762997172930666362815108844358615191369921752860839594137762852764583046585641533651972786326992505 : Int) * ((13 * 2 ^ 481 : Nat) : Int) + (18505678763580472459100113004972304980917991897655073774251628438452271901365021274973630964586467569506282116392467154541015625 : Int) * ((693 * 2 ^ 407 : Nat) : Int)) * (((9009 * 2 ^ 481 : Nat) : Int) : Int) = (2520556969787851343899609595774259404243338264659835395847153856131212488729068977229598624458156188136561761958357314955391526455610143170121949085 : Int) * ((693 * 2 ^ 407 : Nat) : Int) * ((13 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS000G029082P08AtanDown * q11EdgeS000G029082P08AtanH0) + ((q11EdgeS000G029082P08AtanDown * q11EdgeS000G029082P08AtanP6) / (13 : Rat))) = N3.frac (2520556969787851343899609595774259404243338264659835395847153856131212488729068977229598624458156188136561761958357314955391526455610143170121949085) (((9009 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((49304059721 : Int) * 137438953472 - (6163007465 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 137438953472 := rfl
  have hBridge43 : (q11EdgeS000G029082P08AtanUp - q11EdgeS000G029082P08AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((9009 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((9009 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt47 : ((2520556969787851343899609595774259404243338264659835395847153856131212488729068977229598624458156188136561761958357314955391526455610143170121949085 : Int) * 1099511627776 + (1 : Int) * ((9009 * 2 ^ 481 : Nat) : Int)) * (((9009 * 2 ^ 481 : Nat) : Int) : Int) = (2520556969839008297549446490125500483815705708800397544428654234295868310638587565875017389233512869198126574162551920870632557682197746498810929053 : Int) * ((9009 * 2 ^ 481 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS000G029082P08AtanDown * q11EdgeS000G029082P08AtanH0) + ((q11EdgeS000G029082P08AtanDown * q11EdgeS000G029082P08AtanP6) / (13 : Rat))) + (q11EdgeS000G029082P08AtanUp - q11EdgeS000G029082P08AtanDown)) = N3.frac (2520556969839008297549446490125500483815705708800397544428654234295868310638587565875017389233512869198126574162551920870632557682197746498810929053) (((9009 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS000G029082P08AtanSeries.lo = N3.frac (2520556969787851318250738829451724575930581639768220692294817085981280237616311961534749769166236701023109245041513263619684513135650666976274292835) (((9009 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_2897df3106204838
  have hBridge52 : q11EdgeS000G029082P08AtanSeries.hi = N3.frac (2520556969839008297549446490125500483815705708800397544428654234295868310638587565875017389233512869198126574162551920870632557682197746498810929053) (((9009 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_1a9086f1886b5ba5
  have hInt53 : (((9009 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt54 : (((9009 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt55 : (2520556969787851318250738829451724575930581639768220692294817085981280237616311961534749769166236701023109245041513263619684513135650666976274292835 : Int) * ((9009 * 2 ^ 481 : Nat) : Int) = (2520556969787851318250738829451724575930581639768220692294817085981280237616311961534749769166236701023109245041513263619684513135650666976274292835 : Int) * ((9009 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS000G029082P08AtanDown * q11EdgeS000G029082P08AtanH0) - ((q11EdgeS000G029082P08AtanDown * q11EdgeS000G029082P08AtanP6) / (13 : Rat))) = q11EdgeS000G029082P08AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((9009 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt58 : (((9009 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt59 : (2520556969839008297549446490125500483815705708800397544428654234295868310638587565875017389233512869198126574162551920870632557682197746498810929053 : Int) * ((9009 * 2 ^ 481 : Nat) : Int) = (2520556969839008297549446490125500483815705708800397544428654234295868310638587565875017389233512869198126574162551920870632557682197746498810929053 : Int) * ((9009 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS000G029082P08AtanDown * q11EdgeS000G029082P08AtanH0) + ((q11EdgeS000G029082P08AtanDown * q11EdgeS000G029082P08AtanP6) / (13 : Rat))) + (q11EdgeS000G029082P08AtanUp - q11EdgeS000G029082P08AtanDown)) = q11EdgeS000G029082P08AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_6ee78bb16321d7d0 : q11EdgeS000G029082P08AtanShifted.lo = N3.frac (2520556969787851318250738829451724575930581639768220692294817085981280237616311961534749769166236701023109245041513263619684513135650666976274292835) (((9009 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS000G029082P08AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_8ceaa8fdcf698a55 : q11EdgeS000G029082P08AtanShifted.hi = N3.frac (2520556969839008297549446490125500483815705708800397544428654234295868310638587565875017389233512869198126574162551920870632557682197746498810929053) (((9009 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS000G029082P08AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G029082P08AtanShifted_exact : atanS q11EdgeS000G029082P08AtanReduced = q11EdgeS000G029082P08AtanShifted := by
  refine q11AtanS082_exact q11EdgeS000G029082P08AtanReduced q11EdgeS000G029082P08AtanRatio q11EdgeS000G029082P08AtanIndex q11EdgeS000G029082P08AtanSeries q11EdgeS000G029082P08AtanShifted
    q11EdgeS000G029082P08AtanIndex_exact q11EdgeS000G029082P08AtanRatio_exact q11EdgeS000G029082P08AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G029082P08AtanSeries.lo = N3.frac (2520556969787851318250738829451724575930581639768220692294817085981280237616311961534749769166236701023109245041513263619684513135650666976274292835) (((9009 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_2897df3106204838
  have hBridge5 : q11EdgeS000G029082P08AtanSeries.hi = N3.frac (2520556969839008297549446490125500483815705708800397544428654234295868310638587565875017389233512869198126574162551920870632557682197746498810929053) (((9009 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_1a9086f1886b5ba5
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((9009 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt8 : (((9009 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt9 : ((0 : Int) * ((9009 * 2 ^ 481 : Nat) : Int) + (2520556969787851318250738829451724575930581639768220692294817085981280237616311961534749769166236701023109245041513263619684513135650666976274292835 : Int) * 1) * (((9009 * 2 ^ 481 : Nat) : Int) : Int) = (2520556969787851318250738829451724575930581639768220692294817085981280237616311961534749769166236701023109245041513263619684513135650666976274292835 : Int) * 1 * ((9009 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS000G029082P08AtanSeries.lo) = N3.frac (2520556969787851318250738829451724575930581639768220692294817085981280237616311961534749769166236701023109245041513263619684513135650666976274292835) (((9009 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((9009 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt13 : (((9009 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt14 : ((0 : Int) * ((9009 * 2 ^ 481 : Nat) : Int) + (2520556969839008297549446490125500483815705708800397544428654234295868310638587565875017389233512869198126574162551920870632557682197746498810929053 : Int) * 1) * (((9009 * 2 ^ 481 : Nat) : Int) : Int) = (2520556969839008297549446490125500483815705708800397544428654234295868310638587565875017389233512869198126574162551920870632557682197746498810929053 : Int) * 1 * ((9009 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS000G029082P08AtanSeries.hi) = N3.frac (2520556969839008297549446490125500483815705708800397544428654234295868310638587565875017389233512869198126574162551920870632557682197746498810929053) (((9009 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS000G029082P08AtanShifted.lo = N3.frac (2520556969787851318250738829451724575930581639768220692294817085981280237616311961534749769166236701023109245041513263619684513135650666976274292835) (((9009 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_6ee78bb16321d7d0
  have hBridge17 : q11EdgeS000G029082P08AtanShifted.hi = N3.frac (2520556969839008297549446490125500483815705708800397544428654234295868310638587565875017389233512869198126574162551920870632557682197746498810929053) (((9009 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_8ceaa8fdcf698a55
  have hInt18 : (((9009 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt19 : (((9009 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt20 : (2520556969787851318250738829451724575930581639768220692294817085981280237616311961534749769166236701023109245041513263619684513135650666976274292835 : Int) * ((9009 * 2 ^ 481 : Nat) : Int) = (2520556969787851318250738829451724575930581639768220692294817085981280237616311961534749769166236701023109245041513263619684513135650666976274292835 : Int) * ((9009 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS000G029082P08AtanSeries.lo) = q11EdgeS000G029082P08AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((9009 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt23 : (((9009 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt24 : (2520556969839008297549446490125500483815705708800397544428654234295868310638587565875017389233512869198126574162551920870632557682197746498810929053 : Int) * ((9009 * 2 ^ 481 : Nat) : Int) = (2520556969839008297549446490125500483815705708800397544428654234295868310638587565875017389233512869198126574162551920870632557682197746498810929053 : Int) * ((9009 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS000G029082P08AtanSeries.hi) = q11EdgeS000G029082P08AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS000G029082P08AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_532bf6a1b4743db1 : q11EdgeS000G029082P08AtanPositive.lo = N3.frac (8185679359361172806100572971320776289976510618218219003756922462735878453444696698621506726055179516662466315516425341653491382843163609995433755027241318073169139) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS000G029082P08AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_fed04f4fb3ccec44 : q11EdgeS000G029082P08AtanPositive.hi = N3.frac (8185679359366051515853604319317654308165968717913829355759898723396743791198295584618603489667692949440982675412706455176281991513519845707407664819850254537788173) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS000G029082P08AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G029082P08AtanPositive_exact : atanP q11EdgeS000G029082P08AtanMagnitude = q11EdgeS000G029082P08AtanPositive := by
  refine q11AtanP082_exact q11EdgeS000G029082P08AtanMagnitude q11EdgeS000G029082P08AtanReduced q11EdgeS000G029082P08AtanShifted q11EdgeS000G029082P08AtanPositive
    q11EdgeS000G029082P08AtanReduced_exact q11EdgeS000G029082P08AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G029082P08AtanMagnitude = N3.frac (5778414644550700766759) (259114404550000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (259114404550000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 259114404549999999999 rfl
  have hInt7 : (1 : Int) * 259114404550000000000 < (5778414644550700766759 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5519300240000700766758 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS000G029082P08AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS000G029082P08AtanShifted.lo = N3.frac (2520556969787851318250738829451724575930581639768220692294817085981280237616311961534749769166236701023109245041513263619684513135650666976274292835) (((9009 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_6ee78bb16321d7d0
  have hBridge24 : q11EdgeS000G029082P08AtanShifted.hi = N3.frac (2520556969839008297549446490125500483815705708800397544428654234295868310638587565875017389233512869198126574162551920870632557682197746498810929053) (((9009 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_8ceaa8fdcf698a55
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((9009 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt32 : (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((9009 * 2 ^ 481 : Nat) : Int) - (2520556969839008297549446490125500483815705708800397544428654234295868310638587565875017389233512869198126574162551920870632557682197746498810929053 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) = (8185679359361172806100572971320776289976510618218219003756922462735878453444696698621506726055179516662466315516425341653491382843163609995433755027241318073169139 : Int) * 100000000000000000000 * ((9009 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G029082P08AtanShifted.hi) = N3.frac (8185679359361172806100572971320776289976510618218219003756922462735878453444696698621506726055179516662466315516425341653491382843163609995433755027241318073169139) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((9009 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt42 : (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((9009 * 2 ^ 481 : Nat) : Int) - (2520556969787851318250738829451724575930581639768220692294817085981280237616311961534749769166236701023109245041513263619684513135650666976274292835 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) = (8185679359366051515853604319317654308165968717913829355759898723396743791198295584618603489667692949440982675412706455176281991513519845707407664819850254537788173 : Int) * 200000000000000000000 * ((9009 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G029082P08AtanShifted.lo) = N3.frac (8185679359366051515853604319317654308165968717913829355759898723396743791198295584618603489667692949440982675412706455176281991513519845707407664819850254537788173) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS000G029082P08AtanPositive.lo = N3.frac (8185679359361172806100572971320776289976510618218219003756922462735878453444696698621506726055179516662466315516425341653491382843163609995433755027241318073169139) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_532bf6a1b4743db1
  have hBridge46 : q11EdgeS000G029082P08AtanPositive.hi = N3.frac (8185679359366051515853604319317654308165968717913829355759898723396743791198295584618603489667692949440982675412706455176281991513519845707407664819850254537788173) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_fed04f4fb3ccec44
  have hInt47 : (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (8185679359361172806100572971320776289976510618218219003756922462735878453444696698621506726055179516662466315516425341653491382843163609995433755027241318073169139 : Int) * ((859165191650390625 * 2 ^ 481 : Nat) : Int) = (8185679359361172806100572971320776289976510618218219003756922462735878453444696698621506726055179516662466315516425341653491382843163609995433755027241318073169139 : Int) * ((859165191650390625 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G029082P08AtanShifted.hi) = q11EdgeS000G029082P08AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (8185679359366051515853604319317654308165968717913829355759898723396743791198295584618603489667692949440982675412706455176281991513519845707407664819850254537788173 : Int) * ((859165191650390625 * 2 ^ 481 : Nat) : Int) = (8185679359366051515853604319317654308165968717913829355759898723396743791198295584618603489667692949440982675412706455176281991513519845707407664819850254537788173 : Int) * ((859165191650390625 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G029082P08AtanShifted.lo) = q11EdgeS000G029082P08AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS000G029082P08AtanValue_exact : atanI q11EdgeS000G029082P08AtanArgument = q11EdgeS000G029082P08AtanValue := by
  refine q11AtanI082_exact q11EdgeS000G029082P08AtanArgument q11EdgeS000G029082P08AtanMagnitude q11EdgeS000G029082P08AtanPositive q11EdgeS000G029082P08AtanValue
    q11EdgeS000G029082P08AtanMagnitude_exact q11EdgeS000G029082P08AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G029082P08AtanArgument = N3.frac (5778414644550700766759) (259114404550000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (259114404550000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 259114404549999999999 rfl
  have hInt7 : (0 : Int) * 259114404550000000000 ≤ (5778414644550700766759 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5778414644550700766759 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS000G029082P08AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G029082P08AtanPositive.lo = N3.frac (8185679359361172806100572971320776289976510618218219003756922462735878453444696698621506726055179516662466315516425341653491382843163609995433755027241318073169139) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_532bf6a1b4743db1
  have hBridge10 : q11EdgeS000G029082P08AtanPositive.hi = N3.frac (8185679359366051515853604319317654308165968717913829355759898723396743791198295584618603489667692949440982675412706455176281991513519845707407664819850254537788173) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_fed04f4fb3ccec44
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 481) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1677837773271 : Int) * ((859165191650390625 * 2 ^ 481 : Nat) : Int) ≤ (8185679359361172806100572971320776289976510618218219003756922462735878453444696698621506726055179516662466315516425341653491382843163609995433755027241318073169139 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 4710234080540930579200822400235525784556151694020654513191475172366707697507744420621786504805465489369768502230157281605514053054587552288832057393967892858404864 rfl
  have hInt13 : (8185679359361172806100572971320776289976510618218219003756922462735878453444696698621506726055179516662466315516425341653491382843163609995433755027241318073169139 : Int) * 1099511627776 < ((1677837773271 : Int)+1) * ((859165191650390625 * 2 ^ 481 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 653961302492206553923874225131950726157257857078879540246739139092828663238118248686654215275672962812787806987820674339518221743750033603724742606032107141595135 rfl
  have hBridge14 : (rdn q11EdgeS000G029082P08AtanPositive.lo) = N3.frac (1677837773271) 1099511627776 := root129_rdn_cert (1677837773271 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 481) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1677837773273 : Int)-1) * ((859165191650390625 * 2 ^ 481 : Nat) : Int) < (8185679359366051515853604319317654308165968717913829355759898723396743791198295584618603489667692949440982675412706455176281991513519845707407664819850254537788173 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 4710236799509937832478992520472060833510970395549890815666981875102709681609997121089476381696404388993505851341527138809685503720625816510713563411404597911093247 rfl
  have hInt17 : (8185679359366051515853604319317654308165968717913829355759898723396743791198295584618603489667692949440982675412706455176281991513519845707407664819850254537788173 : Int) * 1099511627776 ≤ (1677837773273 : Int) * ((859165191650390625 * 2 ^ 481 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 653958583523199300645704104895415677202439155549643237771232436356826679135865548218964338384734063189050457876450817135346771077711769381843236588595402088906752 rfl
  have hBridge18 : (rup q11EdgeS000G029082P08AtanPositive.hi) = N3.frac (1677837773273) 1099511627776 := root129_rup_cert (1677837773273 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS000G029082P08AtanValue.lo = N3.frac (1677837773271) (1099511627776) := rfl
  have hBridge20 : q11EdgeS000G029082P08AtanValue.hi = N3.frac (1677837773273) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1677837773271 : Int) * 1099511627776 = (1677837773271 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS000G029082P08AtanPositive.lo) = q11EdgeS000G029082P08AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1677837773273 : Int) * 1099511627776 = (1677837773273 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS000G029082P08AtanPositive.hi) = q11EdgeS000G029082P08AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS000G029082P08 : EV := ⟨⟨((-124842719987 : Rat) / 137438953472), ((-499370878951 : Rat) / 549755813888)⟩, ⟨((39907830823 : Rat) / 274877906944), ((319262650035 : Rat) / 2199023255552)⟩, ⟨((1677837773271 : Rat) / 1099511627776), ((1677837773273 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS000G029082P08AtU_exact : edge q11EdgeS000G029082P08U q11EdgeS000G029082Y = q11EdgeS000G029082P08 := by
  refine q11Edge082_exact q11EdgeS000G029082P08U q11EdgeS000G029082Y q11EdgeS000G029082P08LogArgument q11EdgeS000G029082P08AtanArgument q11EdgeS000G029082P08LogValue q11EdgeS000G029082P08AtanValue q11EdgeS000G029082P08
    q11EdgeS000G029082P08LogArgument_exact q11EdgeS000G029082P08AtanArgument_exact q11EdgeS000G029082P08LogValue_exact q11EdgeS000G029082P08AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G029082P08U = N3.frac (5778414644550700766759) (5002560602377731205000) := rfl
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
  have hInt18 : (0 : Int) * 5002560602377731205000 ≤ (5778414644550700766759 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5778414644550700766759 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS000G029082P08U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1000512120475546241 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1000512120475546240 rfl
  have hInt22 : (0 : Int) * 1000512120475546241 ≤ (51822880910000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 51822880910000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS000G029082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS000G029082P08LogValue.lo = N3.frac (39907830823) (137438953472) := rfl
  have hBridge25 : q11EdgeS000G029082P08LogValue.hi = N3.frac (319262650035) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (39907830823 : Int) * (274877906944 : Int) = (39907830823 : Int) * 2 * 137438953472 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G029082P08LogValue.lo) = N3.frac (39907830823) (274877906944) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (319262650035 : Int) * (2199023255552 : Int) = (319262650035 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G029082P08LogValue.hi) = N3.frac (319262650035) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS000G029082P08AtanValue.lo = N3.frac (1677837773271) (1099511627776) := rfl
  have hBridge37 : q11EdgeS000G029082P08AtanValue.hi = N3.frac (1677837773273) (1099511627776) := rfl
  have hInt38 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((39907830823 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (-234970076121 : Int) * 274877906944 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G029082P08LogValue.lo) - (1 : Rat)) = N3.frac (-234970076121) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5002560602377731205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (1375093387742106583305834987520000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (5778414644550700766759 : Int) * (-234970076121 : Int) * (1375093387742106583305834987520000 : Int) = (-1357754528888779317009255296461839 : Int) * 5002560602377731205000 * 274877906944 := rfl
  have hBridge47 : (q11EdgeS000G029082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G029082P08LogValue.lo) - (1 : Rat))) = N3.frac (-1357754528888779317009255296461839) (1375093387742106583305834987520000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1000512120475546241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (8594333673388166145661468672 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (51822880910000000 : Int) * (1677837773271 : Int) * (8594333673388166145661468672 : Int) = (679299899300957923098515625 : Int) * 1000512120475546241 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS000G029082Y * q11EdgeS000G029082P08AtanValue.lo) = N3.frac (679299899300957923098515625) (8594333673388166145661468672) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (1375093387742106583305834987520000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (8594333673388166145661468672 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (1375093387742106583305834987520000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-1357754528888779317009255296461839 : Int) * 8594333673388166145661468672 + (679299899300957923098515625 : Int) * 1375093387742106583305834987520000) * (1375093387742106583305834987520000 : Int) = (-1249066545000626049313492796461839 : Int) * 1375093387742106583305834987520000 * 8594333673388166145661468672 := rfl
  have hBridge57 : ((q11EdgeS000G029082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G029082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS000G029082Y * q11EdgeS000G029082P08AtanValue.lo)) = N3.frac (-1249066545000626049313492796461839) (1375093387742106583305834987520000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((319262650035 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1879760605517 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G029082P08LogValue.hi) - (1 : Rat)) = N3.frac (-1879760605517) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5002560602377731205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (11000747101936852666446679900160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (5778414644550700766759 : Int) * (-1879760605517 : Int) * (11000747101936852666446679900160000 : Int) = (-10862036211168925597729574025609403 : Int) * 5002560602377731205000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS000G029082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G029082P08LogValue.hi) - (1 : Rat))) = N3.frac (-10862036211168925597729574025609403) (11000747101936852666446679900160000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1000512120475546241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (8594333673388166145661468672 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (51822880910000000 : Int) * (1677837773273 : Int) * (8594333673388166145661468672 : Int) = (679299899301767655612734375 : Int) * 1000512120475546241 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS000G029082Y * q11EdgeS000G029082P08AtanValue.hi) = N3.frac (679299899301767655612734375) (8594333673388166145661468672) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (11000747101936852666446679900160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (8594333673388166145661468672 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (11000747101936852666446679900160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-10862036211168925597729574025609403 : Int) * 8594333673388166145661468672 + (679299899301767655612734375 : Int) * 11000747101936852666446679900160000) * (11000747101936852666446679900160000 : Int) = (-9992532340062662998545274025609403 : Int) * 11000747101936852666446679900160000 * 8594333673388166145661468672 := rfl
  have hBridge77 : ((q11EdgeS000G029082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G029082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS000G029082Y * q11EdgeS000G029082P08AtanValue.hi)) = N3.frac (-9992532340062662998545274025609403) (11000747101936852666446679900160000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (1375093387742106583305834987520000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-998741759896 : Int) * 1375093387742106583305834987520000 ≤ (-1249066545000626049313492796461839 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 721540373530657083689144141479936 rfl
  have hInt80 : (-1249066545000626049313492796461839 : Int) * 1099511627776 < ((-998741759896 : Int)+1) * 1375093387742106583305834987520000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 653553014211449499616690846040063 rfl
  have hBridge81 : (rdn ((q11EdgeS000G029082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G029082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS000G029082Y * q11EdgeS000G029082P08AtanValue.lo))) = N3.frac (-998741759896) 1099511627776 := root129_rdn_cert (-998741759896 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (11000747101936852666446679900160000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-998741757902 : Int)-1) * 11000747101936852666446679900160000 < (-9992532340062662998545274025609403 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8123996814230624173967928062902271 rfl
  have hInt84 : (-9992532340062662998545274025609403 : Int) * 1099511627776 ≤ (-998741757902 : Int) * 11000747101936852666446679900160000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2876750287706228492478751837257728 rfl
  have hBridge85 : (rup ((q11EdgeS000G029082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G029082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS000G029082Y * q11EdgeS000G029082P08AtanValue.hi))) = N3.frac (-998741757902) 1099511627776 := root129_rup_cert (-998741757902 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS000G029082P08.g.lo = N3.frac (-124842719987) (137438953472) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-998741759896 : Int) * 137438953472 = (-124842719987 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS000G029082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G029082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS000G029082Y * q11EdgeS000G029082P08AtanValue.lo))) = q11EdgeS000G029082P08.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS000G029082P08.g.hi = N3.frac (-499370878951) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-998741757902 : Int) * 549755813888 = (-499370878951 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS000G029082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G029082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS000G029082Y * q11EdgeS000G029082P08AtanValue.hi))) = q11EdgeS000G029082P08.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS000G029082P08.l.lo = N3.frac (39907830823) (274877906944) := rfl
  have hInt97 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (39907830823 : Int) * 274877906944 = (39907830823 : Int) * 274877906944 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G029082P08LogValue.lo) = q11EdgeS000G029082P08.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS000G029082P08.l.hi = N3.frac (319262650035) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (319262650035 : Int) * 2199023255552 = (319262650035 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G029082P08LogValue.hi) = q11EdgeS000G029082P08.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS000G029082P08.a.lo = N3.frac (1677837773271) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1677837773271 : Int) * 1099511627776 = (1677837773271 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS000G029082P08AtanValue.lo = q11EdgeS000G029082P08.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS000G029082P08.a.hi = N3.frac (1677837773273) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1677837773273 : Int) * 1099511627776 = (1677837773273 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS000G029082P08AtanValue.hi = q11EdgeS000G029082P08.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS000G029082P08_exact : edge (q11EdgeS000G029082X - pinnedEdge 8) q11EdgeS000G029082Y = q11EdgeS000G029082P08 := by
  rw [q11EdgeS000G029082P08U_exact]
  exact q11EdgeS000G029082P08AtU_exact

end Li2Lean.P0.Q11Data
end
