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
def q11EdgeS000G029082E0U : Rat := ((12031615397522864773009 : Rat) / 5002560602377731205000)
def q11EdgeS000G029082E0LogArgument : Rat := ((144826909348554584376943876409999753094914081 : Rat) / 25025612580461848892700651683230752025000000)
def q11EdgeS000G029082E0AtanArgument : Rat := ((12031615397522864773009 : Rat) / 259114404550000000000)
theorem q11EdgeS000G029082E0U_exact : q11EdgeS000G029082X = q11EdgeS000G029082E0U := by
  have hBridge1 : q11EdgeS000G029082X = N3.frac (12031615397522864773009) (5002560602377731205000) := rfl
  have hBridge2 : q11EdgeS000G029082E0U = N3.frac (12031615397522864773009) (5002560602377731205000) := rfl
  have hInt3 : (5002560602377731205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5002560602377731205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (12031615397522864773009 : Int) * 5002560602377731205000 = (12031615397522864773009 : Int) * 5002560602377731205000 := rfl
  have hBridge6 : q11EdgeS000G029082X = q11EdgeS000G029082E0U := by simpa only [hBridge1, hBridge2] using N3.eq hInt3 hInt4 hInt5
  exact hBridge6
theorem q11EdgeS000G029082E0LogArgument_exact : q11EdgeS000G029082E0U ^ 2 + q11EdgeS000G029082Y ^ 2 = q11EdgeS000G029082E0LogArgument := by
  have hBridge1 : q11EdgeS000G029082E0U = N3.frac (12031615397522864773009) (5002560602377731205000) := rfl
  have hInt2 : (5002560602377731205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5002560602377731205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (25025612580461848892700651683230752025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (12031615397522864773009 : Int) * (12031615397522864773009 : Int) * (25025612580461848892700651683230752025000000 : Int) = (144759769073909283316241376409999753094914081 : Int) * 5002560602377731205000 * 5002560602377731205000 := rfl
  have hBridge6 : (q11EdgeS000G029082E0U * q11EdgeS000G029082E0U) = N3.frac (144759769073909283316241376409999753094914081) (25025612580461848892700651683230752025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G029082E0U ^ 2) = (q11EdgeS000G029082E0U * q11EdgeS000G029082E0U) := pow_two q11EdgeS000G029082E0U
  have hBridge8 : (q11EdgeS000G029082E0U ^ 2) = N3.frac (144759769073909283316241376409999753094914081) (25025612580461848892700651683230752025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((144759769073909283316241376409999753094914081 : Int) * 1001024503218473955708026067329230081 + (2685610985812042428100000000000000 : Int) * 25025612580461848892700651683230752025000000) * (25025612580461848892700651683230752025000000 : Int) = (144826909348554584376943876409999753094914081 : Int) * 25025612580461848892700651683230752025000000 * 1001024503218473955708026067329230081 := rfl
  have hBridge21 : ((q11EdgeS000G029082E0U ^ 2) + (q11EdgeS000G029082Y ^ 2)) = N3.frac (144826909348554584376943876409999753094914081) (25025612580461848892700651683230752025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS000G029082E0LogArgument = N3.frac (144826909348554584376943876409999753094914081) (25025612580461848892700651683230752025000000) := rfl
  have hInt23 : (25025612580461848892700651683230752025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (25025612580461848892700651683230752025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (144826909348554584376943876409999753094914081 : Int) * 25025612580461848892700651683230752025000000 = (144826909348554584376943876409999753094914081 : Int) * 25025612580461848892700651683230752025000000 := rfl
  have hBridge26 : ((q11EdgeS000G029082E0U ^ 2) + (q11EdgeS000G029082Y ^ 2)) = q11EdgeS000G029082E0LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS000G029082E0AtanArgument_exact : q11EdgeS000G029082E0U / q11EdgeS000G029082Y = q11EdgeS000G029082E0AtanArgument := by
  have hBridge1 : q11EdgeS000G029082E0U = N3.frac (12031615397522864773009) (5002560602377731205000) := rfl
  have hBridge2 : q11EdgeS000G029082Y = N3.frac (51822880910000000) (1000512120475546241) := rfl
  have hInt3 : (5002560602377731205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1000512120475546241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (259114404550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (51822880910000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (12031615397522864773009 : Int) * 1000512120475546241 * (259114404550000000000 : Int) = (12031615397522864773009 : Int) * 5002560602377731205000 * (51822880910000000 : Int) := rfl
  have hBridge8 : (q11EdgeS000G029082E0U / q11EdgeS000G029082Y) = N3.frac (12031615397522864773009) (259114404550000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS000G029082E0AtanArgument = N3.frac (12031615397522864773009) (259114404550000000000) := rfl
  have hInt10 : (259114404550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (259114404550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (12031615397522864773009 : Int) * 259114404550000000000 = (12031615397522864773009 : Int) * 259114404550000000000 := rfl
  have hBridge13 : (q11EdgeS000G029082E0U / q11EdgeS000G029082Y) = q11EdgeS000G029082E0AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS000G029082E0LogK : Int := 3
def q11EdgeS000G029082E0LogDown : Rat := ((795379485375 : Rat) / 1099511627776)
def q11EdgeS000G029082E0LogUp : Rat := ((12427804459 : Rat) / 17179869184)
def q11EdgeS000G029082E0LogY : Rat := ((-304132142401 : Rat) / 1894891113151)
theorem q11EdgeS000G029082E0LogK_exact : logRed q11EdgeS000G029082E0LogArgument = q11EdgeS000G029082E0LogK := by
  have hBridge1 : q11EdgeS000G029082E0LogArgument = N3.frac (144826909348554584376943876409999753094914081) (25025612580461848892700651683230752025000000) := rfl
  have hInt2 : (25025612580461848892700651683230752025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (5631134628377222907641713085427719833180321 : Int) * 144826909348554584376943876409999753094914081 + (-32588206251950370547525566051199018135470739 : Int) * 25025612580461848892700651683230752025000000 = 1 := rfl
  have hBridge4 : q11EdgeS000G029082E0LogArgument.num = (144826909348554584376943876409999753094914081 : Int) ∧ q11EdgeS000G029082E0LogArgument.den = (25025612580461848892700651683230752025000000 : Nat) := N3.canonical hInt2 (5631134628377222907641713085427719833180321) (-32588206251950370547525566051199018135470739) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 146 ≤ 144826909348554584376943876409999753094914081 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (144826909348554584376943876409999753094914081 : Nat) < 2 ^ (146 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 144826909348554584376943876409999753094914081 = 146 := N3.log2 hInt5 hInt6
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
  have hInt21 : (144826909348554584376943876409999753094914081 : Int) * 1 * (100102450321847395570802606732923008100000000 : Int) = (144826909348554584376943876409999753094914081 : Int) * 25025612580461848892700651683230752025000000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS000G029082E0LogArgument / pow2z (2 : Int)) = N3.frac (144826909348554584376943876409999753094914081) (100102450321847395570802606732923008100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (100102450321847395570802606732923008100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 100102450321847395570802606732923008099999999 rfl
  have hInt41 : (4 : Int) * 100102450321847395570802606732923008100000000 < (144826909348554584376943876409999753094914081 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 34070926758274170847621202298307226884742242 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS000G029082E0LogArgument / pow2z (2 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (146 : Int) - 144 = 2 := rfl
  have he : (Nat.log2 q11EdgeS000G029082E0LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS000G029082E0LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 144826909348554584376943876409999753094914081 : Int) - (Nat.log2 25025612580461848892700651683230752025000000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS000G029082E0LogArgument (2) he hBridge42
theorem q11EdgeS000G029082E0LogDown_exact : rdn (q11EdgeS000G029082E0LogArgument / pow2z q11EdgeS000G029082E0LogK) = q11EdgeS000G029082E0LogDown := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G029082E0LogK = pow2z (3 : Int) := by simp only [q11EdgeS000G029082E0LogK]
  have hBridge8 : pow2z q11EdgeS000G029082E0LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G029082E0LogArgument = N3.frac (144826909348554584376943876409999753094914081) (25025612580461848892700651683230752025000000) := rfl
  have hInt10 : (25025612580461848892700651683230752025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (200204900643694791141605213465846016200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (144826909348554584376943876409999753094914081 : Int) * 1 * (200204900643694791141605213465846016200000000 : Int) = (144826909348554584376943876409999753094914081 : Int) * 25025612580461848892700651683230752025000000 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS000G029082E0LogArgument / pow2z q11EdgeS000G029082E0LogK) = N3.frac (144826909348554584376943876409999753094914081) (200204900643694791141605213465846016200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (200204900643694791141605213465846016200000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (795379485375 : Int) * 200204900643694791141605213465846016200000000 ≤ (144826909348554584376943876409999753094914081 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 61473604302636877872571184997161952173113856 rfl
  have hInt18 : (144826909348554584376943876409999753094914081 : Int) * 1099511627776 < ((795379485375 : Int)+1) * 200204900643694791141605213465846016200000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 138731296341057913269034028468684064026886143 rfl
  have hBridge19 : (rdn (q11EdgeS000G029082E0LogArgument / pow2z q11EdgeS000G029082E0LogK)) = N3.frac (795379485375) 1099511627776 := root129_rdn_cert (795379485375 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G029082E0LogDown = N3.frac (795379485375) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (795379485375 : Int) * 1099511627776 = (795379485375 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS000G029082E0LogArgument / pow2z q11EdgeS000G029082E0LogK)) = q11EdgeS000G029082E0LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G029082E0LogUp_exact : rup (q11EdgeS000G029082E0LogArgument / pow2z q11EdgeS000G029082E0LogK) = q11EdgeS000G029082E0LogUp := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G029082E0LogK = pow2z (3 : Int) := by simp only [q11EdgeS000G029082E0LogK]
  have hBridge8 : pow2z q11EdgeS000G029082E0LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G029082E0LogArgument = N3.frac (144826909348554584376943876409999753094914081) (25025612580461848892700651683230752025000000) := rfl
  have hInt10 : (25025612580461848892700651683230752025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (200204900643694791141605213465846016200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (144826909348554584376943876409999753094914081 : Int) * 1 * (200204900643694791141605213465846016200000000 : Int) = (144826909348554584376943876409999753094914081 : Int) * 25025612580461848892700651683230752025000000 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS000G029082E0LogArgument / pow2z q11EdgeS000G029082E0LogK) = N3.frac (144826909348554584376943876409999753094914081) (200204900643694791141605213465846016200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (200204900643694791141605213465846016200000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((795379485376 : Int)-1) * 200204900643694791141605213465846016200000000 < (144826909348554584376943876409999753094914081 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 61473604302636877872571184997161952173113855 rfl
  have hInt18 : (144826909348554584376943876409999753094914081 : Int) * 1099511627776 ≤ (795379485376 : Int) * 200204900643694791141605213465846016200000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 138731296341057913269034028468684064026886144 rfl
  have hBridge19 : (rup (q11EdgeS000G029082E0LogArgument / pow2z q11EdgeS000G029082E0LogK)) = N3.frac (795379485376) 1099511627776 := root129_rup_cert (795379485376 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G029082E0LogUp = N3.frac (12427804459) (17179869184) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (795379485376 : Int) * 17179869184 = (12427804459 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS000G029082E0LogArgument / pow2z q11EdgeS000G029082E0LogK)) = q11EdgeS000G029082E0LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G029082E0LogY_exact : logCoordinate q11EdgeS000G029082E0LogDown = q11EdgeS000G029082E0LogY := by
  have hBridge1 : q11EdgeS000G029082E0LogDown = N3.frac (795379485375) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((795379485375 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-304132142401 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS000G029082E0LogDown - (1 : Rat)) = N3.frac (-304132142401) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((795379485375 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1894891113151 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS000G029082E0LogDown + (1 : Rat)) = N3.frac (1894891113151) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1894891113151 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1894891113151 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-304132142401 : Int) * 1099511627776 * (1894891113151 : Int) = (-304132142401 : Int) * 1099511627776 * (1894891113151 : Int) := rfl
  have hBridge19 : ((q11EdgeS000G029082E0LogDown - (1 : Rat)) / (q11EdgeS000G029082E0LogDown + (1 : Rat))) = N3.frac (-304132142401) (1894891113151) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS000G029082E0LogDown = ((q11EdgeS000G029082E0LogDown - (1 : Rat)) / (q11EdgeS000G029082E0LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS000G029082E0LogDown = N3.frac (-304132142401) (1894891113151) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS000G029082E0LogY = N3.frac (-304132142401) (1894891113151) := rfl
  have hInt23 : (1894891113151 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1894891113151 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-304132142401 : Int) * 1894891113151 = (-304132142401 : Int) * 1894891113151 := rfl
  have hBridge26 : logCoordinate q11EdgeS000G029082E0LogDown = q11EdgeS000G029082E0LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS000G029082E0LogH0 : Rat := ((2086014666790620176221383464598106003170707533038453565575710547724611277852259986919956847217494741295015869950430729546694508 : Rat) / 2067977593470074896583340581334884250101708875167297545355190581290974666196916343204205032420500935333873113028971955898963465)
def q11EdgeS000G029082E0LogH1 : Rat := ((195003060795774397550231717672134492017109238853249549737635463850726446421104350841103834286277724643 : Rat) / 575940091273429811099614506907891283431269756888821643190752774721974880614415032075317153082619971465)
def q11EdgeS000G029082E0LogH2 : Rat := ((32682695513034313938541232595420832760368629761322268154498334084427171125088 : Rat) / 160401635773742099390470987363234233219638979658515835408834867576038870579465)
def q11EdgeS000G029082E0LogH3 : Rat := ((1302469325314290667084005831906934193021855797574639 : Rat) / 8934500358190007472064755600180663902537248834157493)
def q11EdgeS000G029082E0LogH4 : Rat := ((40329202878057794015040020 : Rat) / 355470620739164952629731299)
def q11EdgeS000G029082E0LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G029082E0LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G029082E0LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G029082E0LogP1 : Rat := ((92496360041422142044801 : Rat) / 3590612330698635885148801)
def q11EdgeS000G029082E0LogP2 : Rat := ((8555576620912394726809892700299670769491129601 : Rat) / 12892496909365090147279589610650308661669911737601)
def q11EdgeS000G029082E0LogP3 : Rat := ((791359695489886701179721258895757233968714948413988748216997439254401 : Rat) / 46291958376260346144436071389100788807976617506065176164165906948351766401)
def q11EdgeS000G029082E0LogP4 : Rat := ((73197891316302750386644474480295559191725998068649886280788068379295031131661874622978419201 : Rat) / 166216476557988401471750218443835868234132685970799897024748275533037483582803761060697591077235201)
def q11EdgeS000G029082E0LogP5 : Rat := ((6770538509465626520237004673908052794909434894717945459826692033796128541343859044292791690995400548063404700624001 : Rat) / 596818930294393909547861639634887229466582647955930027519535521296096584761014817663551235907792477729833510253671560144001)
def q11EdgeS000G029082E0LogP6 : Rat := ((626250167645846206100269691242274473207370361628383344325994623470594079526284135246060560596745863482062947411654935602863452022797868801 : Rat) / 2142945410309420423139241181589359158880752854987506554241075139011417375848359097259818427782770929442429074293454985440793927212121447896872492801)
theorem q11EdgeS000G029082E0LogH6_exact : hsum (q11EdgeS000G029082E0LogY ^ 2) 6 0 = q11EdgeS000G029082E0LogH6 := by
  have hBridge1 : q11EdgeS000G029082E0LogY = N3.frac (-304132142401) (1894891113151) := rfl
  have hInt2 : (1894891113151 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1894891113151 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3590612330698635885148801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-304132142401 : Int) * (-304132142401 : Int) * (3590612330698635885148801 : Int) = (92496360041422142044801 : Int) * 1894891113151 * 1894891113151 := rfl
  have hBridge6 : (q11EdgeS000G029082E0LogY * q11EdgeS000G029082E0LogY) = N3.frac (92496360041422142044801) (3590612330698635885148801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G029082E0LogY ^ 2) = (q11EdgeS000G029082E0LogY * q11EdgeS000G029082E0LogY) := pow_two q11EdgeS000G029082E0LogY
  have hBridge8 : (q11EdgeS000G029082E0LogY ^ 2) = N3.frac (92496360041422142044801) (3590612330698635885148801) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G029082E0LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS000G029082E0LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS000G029082E0LogH5_exact : hsum (q11EdgeS000G029082E0LogY ^ 2) 5 1 = q11EdgeS000G029082E0LogH5 := by
  have hBridge1 : q11EdgeS000G029082E0LogY = N3.frac (-304132142401) (1894891113151) := rfl
  have hInt2 : (1894891113151 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1894891113151 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3590612330698635885148801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-304132142401 : Int) * (-304132142401 : Int) * (3590612330698635885148801 : Int) = (92496360041422142044801 : Int) * 1894891113151 * 1894891113151 := rfl
  have hBridge6 : (q11EdgeS000G029082E0LogY * q11EdgeS000G029082E0LogY) = N3.frac (92496360041422142044801) (3590612330698635885148801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G029082E0LogY ^ 2) = (q11EdgeS000G029082E0LogY * q11EdgeS000G029082E0LogY) := pow_two q11EdgeS000G029082E0LogY
  have hBridge8 : (q11EdgeS000G029082E0LogY ^ 2) = N3.frac (92496360041422142044801) (3590612330698635885148801) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G029082E0LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G029082E0LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (3590612330698635885148801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (92496360041422142044801 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3590612330698635885148801 * 1 := rfl
  have hBridge23 : ((q11EdgeS000G029082E0LogY ^ 2) * q11EdgeS000G029082E0LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G029082E0LogY ^ 2) * q11EdgeS000G029082E0LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G029082E0LogY ^ 2) * q11EdgeS000G029082E0LogH6)) = q11EdgeS000G029082E0LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G029082E0LogY ^ 2) 5 0 q11EdgeS000G029082E0LogH6 q11EdgeS000G029082E0LogH5 q11EdgeS000G029082E0LogH6_exact hBridge32
theorem q11EdgeS000G029082E0LogH4_exact : hsum (q11EdgeS000G029082E0LogY ^ 2) 4 2 = q11EdgeS000G029082E0LogH4 := by
  have hBridge1 : q11EdgeS000G029082E0LogY = N3.frac (-304132142401) (1894891113151) := rfl
  have hInt2 : (1894891113151 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1894891113151 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3590612330698635885148801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-304132142401 : Int) * (-304132142401 : Int) * (3590612330698635885148801 : Int) = (92496360041422142044801 : Int) * 1894891113151 * 1894891113151 := rfl
  have hBridge6 : (q11EdgeS000G029082E0LogY * q11EdgeS000G029082E0LogY) = N3.frac (92496360041422142044801) (3590612330698635885148801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G029082E0LogY ^ 2) = (q11EdgeS000G029082E0LogY * q11EdgeS000G029082E0LogY) := pow_two q11EdgeS000G029082E0LogY
  have hBridge8 : (q11EdgeS000G029082E0LogY ^ 2) = N3.frac (92496360041422142044801) (3590612330698635885148801) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G029082E0LogH4 = N3.frac (40329202878057794015040020) (355470620739164952629731299) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G029082E0LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (3590612330698635885148801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (39496735637684994736636811 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (92496360041422142044801 : Int) * (1 : Int) * (39496735637684994736636811 : Int) = (92496360041422142044801 : Int) * 3590612330698635885148801 * 11 := rfl
  have hBridge23 : ((q11EdgeS000G029082E0LogY ^ 2) * q11EdgeS000G029082E0LogH5) = N3.frac (92496360041422142044801) (39496735637684994736636811) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (39496735637684994736636811 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (355470620739164952629731299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 39496735637684994736636811 + (92496360041422142044801 : Int) * 9) * (355470620739164952629731299 : Int) = (40329202878057794015040020 : Int) * 9 * 39496735637684994736636811 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G029082E0LogY ^ 2) * q11EdgeS000G029082E0LogH5)) = N3.frac (40329202878057794015040020) (355470620739164952629731299) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (355470620739164952629731299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (355470620739164952629731299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (40329202878057794015040020 : Int) * 355470620739164952629731299 = (40329202878057794015040020 : Int) * 355470620739164952629731299 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G029082E0LogY ^ 2) * q11EdgeS000G029082E0LogH5)) = q11EdgeS000G029082E0LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G029082E0LogY ^ 2) 4 1 q11EdgeS000G029082E0LogH5 q11EdgeS000G029082E0LogH4 q11EdgeS000G029082E0LogH5_exact hBridge32
theorem q11EdgeS000G029082E0LogH3_exact : hsum (q11EdgeS000G029082E0LogY ^ 2) 3 3 = q11EdgeS000G029082E0LogH3 := by
  have hBridge1 : q11EdgeS000G029082E0LogY = N3.frac (-304132142401) (1894891113151) := rfl
  have hInt2 : (1894891113151 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1894891113151 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3590612330698635885148801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-304132142401 : Int) * (-304132142401 : Int) * (3590612330698635885148801 : Int) = (92496360041422142044801 : Int) * 1894891113151 * 1894891113151 := rfl
  have hBridge6 : (q11EdgeS000G029082E0LogY * q11EdgeS000G029082E0LogY) = N3.frac (92496360041422142044801) (3590612330698635885148801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G029082E0LogY ^ 2) = (q11EdgeS000G029082E0LogY * q11EdgeS000G029082E0LogY) := pow_two q11EdgeS000G029082E0LogY
  have hBridge8 : (q11EdgeS000G029082E0LogY ^ 2) = N3.frac (92496360041422142044801) (3590612330698635885148801) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G029082E0LogH3 = N3.frac (1302469325314290667084005831906934193021855797574639) (8934500358190007472064755600180663902537248834157493) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G029082E0LogH4 = N3.frac (40329202878057794015040020) (355470620739164952629731299) := rfl
  have hInt19 : (3590612330698635885148801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (355470620739164952629731299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1276357194027143924580679371454380557505321262022499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (92496360041422142044801 : Int) * (40329202878057794015040020 : Int) * (1276357194027143924580679371454380557505321262022499 : Int) = (3730304469592391786189494350364805073790647936020 : Int) * 3590612330698635885148801 * 355470620739164952629731299 := rfl
  have hBridge23 : ((q11EdgeS000G029082E0LogY ^ 2) * q11EdgeS000G029082E0LogH4) = N3.frac (3730304469592391786189494350364805073790647936020) (1276357194027143924580679371454380557505321262022499) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1276357194027143924580679371454380557505321262022499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (8934500358190007472064755600180663902537248834157493 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1276357194027143924580679371454380557505321262022499 + (3730304469592391786189494350364805073790647936020 : Int) * 7) * (8934500358190007472064755600180663902537248834157493 : Int) = (1302469325314290667084005831906934193021855797574639 : Int) * 7 * 1276357194027143924580679371454380557505321262022499 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G029082E0LogY ^ 2) * q11EdgeS000G029082E0LogH4)) = N3.frac (1302469325314290667084005831906934193021855797574639) (8934500358190007472064755600180663902537248834157493) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (8934500358190007472064755600180663902537248834157493 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8934500358190007472064755600180663902537248834157493 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1302469325314290667084005831906934193021855797574639 : Int) * 8934500358190007472064755600180663902537248834157493 = (1302469325314290667084005831906934193021855797574639 : Int) * 8934500358190007472064755600180663902537248834157493 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G029082E0LogY ^ 2) * q11EdgeS000G029082E0LogH4)) = q11EdgeS000G029082E0LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G029082E0LogY ^ 2) 3 2 q11EdgeS000G029082E0LogH4 q11EdgeS000G029082E0LogH3 q11EdgeS000G029082E0LogH4_exact hBridge32
theorem q11EdgeS000G029082E0LogH2_exact : hsum (q11EdgeS000G029082E0LogY ^ 2) 2 4 = q11EdgeS000G029082E0LogH2 := by
  have hBridge1 : q11EdgeS000G029082E0LogY = N3.frac (-304132142401) (1894891113151) := rfl
  have hInt2 : (1894891113151 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1894891113151 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3590612330698635885148801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-304132142401 : Int) * (-304132142401 : Int) * (3590612330698635885148801 : Int) = (92496360041422142044801 : Int) * 1894891113151 * 1894891113151 := rfl
  have hBridge6 : (q11EdgeS000G029082E0LogY * q11EdgeS000G029082E0LogY) = N3.frac (92496360041422142044801) (3590612330698635885148801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G029082E0LogY ^ 2) = (q11EdgeS000G029082E0LogY * q11EdgeS000G029082E0LogY) := pow_two q11EdgeS000G029082E0LogY
  have hBridge8 : (q11EdgeS000G029082E0LogY ^ 2) = N3.frac (92496360041422142044801) (3590612330698635885148801) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G029082E0LogH2 = N3.frac (32682695513034313938541232595420832760368629761322268154498334084427171125088) (160401635773742099390470987363234233219638979658515835408834867576038870579465) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G029082E0LogH3 = N3.frac (1302469325314290667084005831906934193021855797574639) (8934500358190007472064755600180663902537248834157493) := rfl
  have hInt19 : (3590612330698635885148801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (8934500358190007472064755600180663902537248834157493 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (32080327154748419878094197472646846643927795931703167081766973515207774115893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (92496360041422142044801 : Int) * (1302469325314290667084005831906934193021855797574639 : Int) * (32080327154748419878094197472646846643927795931703167081766973515207774115893 : Int) = (120473671657178812089407024554797223288166765923820214546272113843879401839 : Int) * 3590612330698635885148801 * 8934500358190007472064755600180663902537248834157493 := rfl
  have hBridge23 : ((q11EdgeS000G029082E0LogY ^ 2) * q11EdgeS000G029082E0LogH3) = N3.frac (120473671657178812089407024554797223288166765923820214546272113843879401839) (32080327154748419878094197472646846643927795931703167081766973515207774115893) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (32080327154748419878094197472646846643927795931703167081766973515207774115893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (160401635773742099390470987363234233219638979658515835408834867576038870579465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 32080327154748419878094197472646846643927795931703167081766973515207774115893 + (120473671657178812089407024554797223288166765923820214546272113843879401839 : Int) * 5) * (160401635773742099390470987363234233219638979658515835408834867576038870579465 : Int) = (32682695513034313938541232595420832760368629761322268154498334084427171125088 : Int) * 5 * 32080327154748419878094197472646846643927795931703167081766973515207774115893 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G029082E0LogY ^ 2) * q11EdgeS000G029082E0LogH3)) = N3.frac (32682695513034313938541232595420832760368629761322268154498334084427171125088) (160401635773742099390470987363234233219638979658515835408834867576038870579465) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (160401635773742099390470987363234233219638979658515835408834867576038870579465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (160401635773742099390470987363234233219638979658515835408834867576038870579465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (32682695513034313938541232595420832760368629761322268154498334084427171125088 : Int) * 160401635773742099390470987363234233219638979658515835408834867576038870579465 = (32682695513034313938541232595420832760368629761322268154498334084427171125088 : Int) * 160401635773742099390470987363234233219638979658515835408834867576038870579465 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G029082E0LogY ^ 2) * q11EdgeS000G029082E0LogH3)) = q11EdgeS000G029082E0LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G029082E0LogY ^ 2) 2 3 q11EdgeS000G029082E0LogH3 q11EdgeS000G029082E0LogH2 q11EdgeS000G029082E0LogH3_exact hBridge32
theorem q11EdgeS000G029082E0LogH1_exact : hsum (q11EdgeS000G029082E0LogY ^ 2) 1 5 = q11EdgeS000G029082E0LogH1 := by
  have hBridge1 : q11EdgeS000G029082E0LogY = N3.frac (-304132142401) (1894891113151) := rfl
  have hInt2 : (1894891113151 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1894891113151 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3590612330698635885148801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-304132142401 : Int) * (-304132142401 : Int) * (3590612330698635885148801 : Int) = (92496360041422142044801 : Int) * 1894891113151 * 1894891113151 := rfl
  have hBridge6 : (q11EdgeS000G029082E0LogY * q11EdgeS000G029082E0LogY) = N3.frac (92496360041422142044801) (3590612330698635885148801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G029082E0LogY ^ 2) = (q11EdgeS000G029082E0LogY * q11EdgeS000G029082E0LogY) := pow_two q11EdgeS000G029082E0LogY
  have hBridge8 : (q11EdgeS000G029082E0LogY ^ 2) = N3.frac (92496360041422142044801) (3590612330698635885148801) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G029082E0LogH1 = N3.frac (195003060795774397550231717672134492017109238853249549737635463850726446421104350841103834286277724643) (575940091273429811099614506907891283431269756888821643190752774721974880614415032075317153082619971465) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G029082E0LogH2 = N3.frac (32682695513034313938541232595420832760368629761322268154498334084427171125088) (160401635773742099390470987363234233219638979658515835408834867576038870579465) := rfl
  have hInt19 : (3590612330698635885148801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (160401635773742099390470987363234233219638979658515835408834867576038870579465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (575940091273429811099614506907891283431269756888821643190752774721974880614415032075317153082619971465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (92496360041422142044801 : Int) * (32682695513034313938541232595420832760368629761322268154498334084427171125088 : Int) * (575940091273429811099614506907891283431269756888821643190752774721974880614415032075317153082619971465 : Int) = (3023030371297793850360215369504064206685986556975668674051205610068152882966006815998116592071067488 : Int) * 3590612330698635885148801 * 160401635773742099390470987363234233219638979658515835408834867576038870579465 := rfl
  have hBridge23 : ((q11EdgeS000G029082E0LogY ^ 2) * q11EdgeS000G029082E0LogH2) = N3.frac (3023030371297793850360215369504064206685986556975668674051205610068152882966006815998116592071067488) (575940091273429811099614506907891283431269756888821643190752774721974880614415032075317153082619971465) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (575940091273429811099614506907891283431269756888821643190752774721974880614415032075317153082619971465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (575940091273429811099614506907891283431269756888821643190752774721974880614415032075317153082619971465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 575940091273429811099614506907891283431269756888821643190752774721974880614415032075317153082619971465 + (3023030371297793850360215369504064206685986556975668674051205610068152882966006815998116592071067488 : Int) * 3) * (575940091273429811099614506907891283431269756888821643190752774721974880614415032075317153082619971465 : Int) = (195003060795774397550231717672134492017109238853249549737635463850726446421104350841103834286277724643 : Int) * 3 * 575940091273429811099614506907891283431269756888821643190752774721974880614415032075317153082619971465 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G029082E0LogY ^ 2) * q11EdgeS000G029082E0LogH2)) = N3.frac (195003060795774397550231717672134492017109238853249549737635463850726446421104350841103834286277724643) (575940091273429811099614506907891283431269756888821643190752774721974880614415032075317153082619971465) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (575940091273429811099614506907891283431269756888821643190752774721974880614415032075317153082619971465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (575940091273429811099614506907891283431269756888821643190752774721974880614415032075317153082619971465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (195003060795774397550231717672134492017109238853249549737635463850726446421104350841103834286277724643 : Int) * 575940091273429811099614506907891283431269756888821643190752774721974880614415032075317153082619971465 = (195003060795774397550231717672134492017109238853249549737635463850726446421104350841103834286277724643 : Int) * 575940091273429811099614506907891283431269756888821643190752774721974880614415032075317153082619971465 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G029082E0LogY ^ 2) * q11EdgeS000G029082E0LogH2)) = q11EdgeS000G029082E0LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G029082E0LogY ^ 2) 1 4 q11EdgeS000G029082E0LogH2 q11EdgeS000G029082E0LogH1 q11EdgeS000G029082E0LogH2_exact hBridge32
theorem q11EdgeS000G029082E0LogH0_exact : hsum (q11EdgeS000G029082E0LogY ^ 2) 0 6 = q11EdgeS000G029082E0LogH0 := by
  have hBridge1 : q11EdgeS000G029082E0LogY = N3.frac (-304132142401) (1894891113151) := rfl
  have hInt2 : (1894891113151 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1894891113151 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3590612330698635885148801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-304132142401 : Int) * (-304132142401 : Int) * (3590612330698635885148801 : Int) = (92496360041422142044801 : Int) * 1894891113151 * 1894891113151 := rfl
  have hBridge6 : (q11EdgeS000G029082E0LogY * q11EdgeS000G029082E0LogY) = N3.frac (92496360041422142044801) (3590612330698635885148801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G029082E0LogY ^ 2) = (q11EdgeS000G029082E0LogY * q11EdgeS000G029082E0LogY) := pow_two q11EdgeS000G029082E0LogY
  have hBridge8 : (q11EdgeS000G029082E0LogY ^ 2) = N3.frac (92496360041422142044801) (3590612330698635885148801) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G029082E0LogH0 = N3.frac (2086014666790620176221383464598106003170707533038453565575710547724611277852259986919956847217494741295015869950430729546694508) (2067977593470074896583340581334884250101708875167297545355190581290974666196916343204205032420500935333873113028971955898963465) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G029082E0LogH1 = N3.frac (195003060795774397550231717672134492017109238853249549737635463850726446421104350841103834286277724643) (575940091273429811099614506907891283431269756888821643190752774721974880614415032075317153082619971465) := rfl
  have hInt19 : (3590612330698635885148801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (575940091273429811099614506907891283431269756888821643190752774721974880614415032075317153082619971465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2067977593470074896583340581334884250101708875167297545355190581290974666196916343204205032420500935333873113028971955898963465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (92496360041422142044801 : Int) * (195003060795774397550231717672134492017109238853249549737635463850726446421104350841103834286277724643 : Int) * (2067977593470074896583340581334884250101708875167297545355190581290974666196916343204205032420500935333873113028971955898963465 : Int) = (18037073320545279638042883263221753068998657871156020220519966433636611655343643715751814796993805961142756921458773647731043 : Int) * 3590612330698635885148801 * 575940091273429811099614506907891283431269756888821643190752774721974880614415032075317153082619971465 := rfl
  have hBridge23 : ((q11EdgeS000G029082E0LogY ^ 2) * q11EdgeS000G029082E0LogH1) = N3.frac (18037073320545279638042883263221753068998657871156020220519966433636611655343643715751814796993805961142756921458773647731043) (2067977593470074896583340581334884250101708875167297545355190581290974666196916343204205032420500935333873113028971955898963465) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2067977593470074896583340581334884250101708875167297545355190581290974666196916343204205032420500935333873113028971955898963465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2067977593470074896583340581334884250101708875167297545355190581290974666196916343204205032420500935333873113028971955898963465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2067977593470074896583340581334884250101708875167297545355190581290974666196916343204205032420500935333873113028971955898963465 + (18037073320545279638042883263221753068998657871156020220519966433636611655343643715751814796993805961142756921458773647731043 : Int) * 1) * (2067977593470074896583340581334884250101708875167297545355190581290974666196916343204205032420500935333873113028971955898963465 : Int) = (2086014666790620176221383464598106003170707533038453565575710547724611277852259986919956847217494741295015869950430729546694508 : Int) * 1 * 2067977593470074896583340581334884250101708875167297545355190581290974666196916343204205032420500935333873113028971955898963465 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G029082E0LogY ^ 2) * q11EdgeS000G029082E0LogH1)) = N3.frac (2086014666790620176221383464598106003170707533038453565575710547724611277852259986919956847217494741295015869950430729546694508) (2067977593470074896583340581334884250101708875167297545355190581290974666196916343204205032420500935333873113028971955898963465) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2067977593470074896583340581334884250101708875167297545355190581290974666196916343204205032420500935333873113028971955898963465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2067977593470074896583340581334884250101708875167297545355190581290974666196916343204205032420500935333873113028971955898963465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2086014666790620176221383464598106003170707533038453565575710547724611277852259986919956847217494741295015869950430729546694508 : Int) * 2067977593470074896583340581334884250101708875167297545355190581290974666196916343204205032420500935333873113028971955898963465 = (2086014666790620176221383464598106003170707533038453565575710547724611277852259986919956847217494741295015869950430729546694508 : Int) * 2067977593470074896583340581334884250101708875167297545355190581290974666196916343204205032420500935333873113028971955898963465 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G029082E0LogY ^ 2) * q11EdgeS000G029082E0LogH1)) = q11EdgeS000G029082E0LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G029082E0LogY ^ 2) 0 5 q11EdgeS000G029082E0LogH1 q11EdgeS000G029082E0LogH0 q11EdgeS000G029082E0LogH1_exact hBridge32
theorem q11EdgeS000G029082E0LogP0_exact : (q11EdgeS000G029082E0LogY ^ 2) ^ (0 : Nat) = q11EdgeS000G029082E0LogP0 := by
  have hBridge1 : q11EdgeS000G029082E0LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G029082E0LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS000G029082E0LogP1_exact : (q11EdgeS000G029082E0LogY ^ 2) ^ (1 : Nat) = q11EdgeS000G029082E0LogP1 := by
  have hBridge1 : q11EdgeS000G029082E0LogP1 = N3.frac (92496360041422142044801) (3590612330698635885148801) := rfl
  have hBridge2 : q11EdgeS000G029082E0LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G029082E0LogY = N3.frac (-304132142401) (1894891113151) := rfl
  have hInt4 : (1894891113151 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1894891113151 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3590612330698635885148801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-304132142401 : Int) * (-304132142401 : Int) * (3590612330698635885148801 : Int) = (92496360041422142044801 : Int) * 1894891113151 * 1894891113151 := rfl
  have hBridge8 : (q11EdgeS000G029082E0LogY * q11EdgeS000G029082E0LogY) = N3.frac (92496360041422142044801) (3590612330698635885148801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G029082E0LogY ^ 2) = (q11EdgeS000G029082E0LogY * q11EdgeS000G029082E0LogY) := pow_two q11EdgeS000G029082E0LogY
  have hBridge10 : (q11EdgeS000G029082E0LogY ^ 2) = N3.frac (92496360041422142044801) (3590612330698635885148801) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3590612330698635885148801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3590612330698635885148801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (92496360041422142044801 : Int) * (3590612330698635885148801 : Int) = (92496360041422142044801 : Int) * 1 * 3590612330698635885148801 := rfl
  have hBridge15 : (q11EdgeS000G029082E0LogP0 * (q11EdgeS000G029082E0LogY ^ 2)) = N3.frac (92496360041422142044801) (3590612330698635885148801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3590612330698635885148801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3590612330698635885148801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (92496360041422142044801 : Int) * 3590612330698635885148801 = (92496360041422142044801 : Int) * 3590612330698635885148801 := rfl
  have hBridge19 : (q11EdgeS000G029082E0LogP0 * (q11EdgeS000G029082E0LogY ^ 2)) = q11EdgeS000G029082E0LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G029082E0LogY ^ 2) 0 q11EdgeS000G029082E0LogP0 q11EdgeS000G029082E0LogP1 q11EdgeS000G029082E0LogP0_exact hBridge19
theorem q11EdgeS000G029082E0LogP2_exact : (q11EdgeS000G029082E0LogY ^ 2) ^ (2 : Nat) = q11EdgeS000G029082E0LogP2 := by
  have hBridge1 : q11EdgeS000G029082E0LogP2 = N3.frac (8555576620912394726809892700299670769491129601) (12892496909365090147279589610650308661669911737601) := rfl
  have hBridge2 : q11EdgeS000G029082E0LogP1 = N3.frac (92496360041422142044801) (3590612330698635885148801) := rfl
  have hBridge3 : q11EdgeS000G029082E0LogY = N3.frac (-304132142401) (1894891113151) := rfl
  have hInt4 : (1894891113151 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1894891113151 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3590612330698635885148801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-304132142401 : Int) * (-304132142401 : Int) * (3590612330698635885148801 : Int) = (92496360041422142044801 : Int) * 1894891113151 * 1894891113151 := rfl
  have hBridge8 : (q11EdgeS000G029082E0LogY * q11EdgeS000G029082E0LogY) = N3.frac (92496360041422142044801) (3590612330698635885148801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G029082E0LogY ^ 2) = (q11EdgeS000G029082E0LogY * q11EdgeS000G029082E0LogY) := pow_two q11EdgeS000G029082E0LogY
  have hBridge10 : (q11EdgeS000G029082E0LogY ^ 2) = N3.frac (92496360041422142044801) (3590612330698635885148801) := hBridge9.trans hBridge8
  have hInt11 : (3590612330698635885148801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3590612330698635885148801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (12892496909365090147279589610650308661669911737601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (92496360041422142044801 : Int) * (92496360041422142044801 : Int) * (12892496909365090147279589610650308661669911737601 : Int) = (8555576620912394726809892700299670769491129601 : Int) * 3590612330698635885148801 * 3590612330698635885148801 := rfl
  have hBridge15 : (q11EdgeS000G029082E0LogP1 * (q11EdgeS000G029082E0LogY ^ 2)) = N3.frac (8555576620912394726809892700299670769491129601) (12892496909365090147279589610650308661669911737601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (12892496909365090147279589610650308661669911737601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (12892496909365090147279589610650308661669911737601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8555576620912394726809892700299670769491129601 : Int) * 12892496909365090147279589610650308661669911737601 = (8555576620912394726809892700299670769491129601 : Int) * 12892496909365090147279589610650308661669911737601 := rfl
  have hBridge19 : (q11EdgeS000G029082E0LogP1 * (q11EdgeS000G029082E0LogY ^ 2)) = q11EdgeS000G029082E0LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G029082E0LogY ^ 2) 1 q11EdgeS000G029082E0LogP1 q11EdgeS000G029082E0LogP2 q11EdgeS000G029082E0LogP1_exact hBridge19
theorem q11EdgeS000G029082E0LogP3_exact : (q11EdgeS000G029082E0LogY ^ 2) ^ (3 : Nat) = q11EdgeS000G029082E0LogP3 := by
  have hBridge1 : q11EdgeS000G029082E0LogP3 = N3.frac (791359695489886701179721258895757233968714948413988748216997439254401) (46291958376260346144436071389100788807976617506065176164165906948351766401) := rfl
  have hBridge2 : q11EdgeS000G029082E0LogP2 = N3.frac (8555576620912394726809892700299670769491129601) (12892496909365090147279589610650308661669911737601) := rfl
  have hBridge3 : q11EdgeS000G029082E0LogY = N3.frac (-304132142401) (1894891113151) := rfl
  have hInt4 : (1894891113151 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1894891113151 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3590612330698635885148801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-304132142401 : Int) * (-304132142401 : Int) * (3590612330698635885148801 : Int) = (92496360041422142044801 : Int) * 1894891113151 * 1894891113151 := rfl
  have hBridge8 : (q11EdgeS000G029082E0LogY * q11EdgeS000G029082E0LogY) = N3.frac (92496360041422142044801) (3590612330698635885148801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G029082E0LogY ^ 2) = (q11EdgeS000G029082E0LogY * q11EdgeS000G029082E0LogY) := pow_two q11EdgeS000G029082E0LogY
  have hBridge10 : (q11EdgeS000G029082E0LogY ^ 2) = N3.frac (92496360041422142044801) (3590612330698635885148801) := hBridge9.trans hBridge8
  have hInt11 : (12892496909365090147279589610650308661669911737601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3590612330698635885148801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (46291958376260346144436071389100788807976617506065176164165906948351766401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (8555576620912394726809892700299670769491129601 : Int) * (92496360041422142044801 : Int) * (46291958376260346144436071389100788807976617506065176164165906948351766401 : Int) = (791359695489886701179721258895757233968714948413988748216997439254401 : Int) * 12892496909365090147279589610650308661669911737601 * 3590612330698635885148801 := rfl
  have hBridge15 : (q11EdgeS000G029082E0LogP2 * (q11EdgeS000G029082E0LogY ^ 2)) = N3.frac (791359695489886701179721258895757233968714948413988748216997439254401) (46291958376260346144436071389100788807976617506065176164165906948351766401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (46291958376260346144436071389100788807976617506065176164165906948351766401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (46291958376260346144436071389100788807976617506065176164165906948351766401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (791359695489886701179721258895757233968714948413988748216997439254401 : Int) * 46291958376260346144436071389100788807976617506065176164165906948351766401 = (791359695489886701179721258895757233968714948413988748216997439254401 : Int) * 46291958376260346144436071389100788807976617506065176164165906948351766401 := rfl
  have hBridge19 : (q11EdgeS000G029082E0LogP2 * (q11EdgeS000G029082E0LogY ^ 2)) = q11EdgeS000G029082E0LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G029082E0LogY ^ 2) 2 q11EdgeS000G029082E0LogP2 q11EdgeS000G029082E0LogP3 q11EdgeS000G029082E0LogP2_exact hBridge19
theorem q11EdgeS000G029082E0LogP4_exact : (q11EdgeS000G029082E0LogY ^ 2) ^ (4 : Nat) = q11EdgeS000G029082E0LogP4 := by
  have hBridge1 : q11EdgeS000G029082E0LogP4 = N3.frac (73197891316302750386644474480295559191725998068649886280788068379295031131661874622978419201) (166216476557988401471750218443835868234132685970799897024748275533037483582803761060697591077235201) := rfl
  have hBridge2 : q11EdgeS000G029082E0LogP3 = N3.frac (791359695489886701179721258895757233968714948413988748216997439254401) (46291958376260346144436071389100788807976617506065176164165906948351766401) := rfl
  have hBridge3 : q11EdgeS000G029082E0LogY = N3.frac (-304132142401) (1894891113151) := rfl
  have hInt4 : (1894891113151 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1894891113151 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3590612330698635885148801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-304132142401 : Int) * (-304132142401 : Int) * (3590612330698635885148801 : Int) = (92496360041422142044801 : Int) * 1894891113151 * 1894891113151 := rfl
  have hBridge8 : (q11EdgeS000G029082E0LogY * q11EdgeS000G029082E0LogY) = N3.frac (92496360041422142044801) (3590612330698635885148801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G029082E0LogY ^ 2) = (q11EdgeS000G029082E0LogY * q11EdgeS000G029082E0LogY) := pow_two q11EdgeS000G029082E0LogY
  have hBridge10 : (q11EdgeS000G029082E0LogY ^ 2) = N3.frac (92496360041422142044801) (3590612330698635885148801) := hBridge9.trans hBridge8
  have hInt11 : (46291958376260346144436071389100788807976617506065176164165906948351766401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3590612330698635885148801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (166216476557988401471750218443835868234132685970799897024748275533037483582803761060697591077235201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (791359695489886701179721258895757233968714948413988748216997439254401 : Int) * (92496360041422142044801 : Int) * (166216476557988401471750218443835868234132685970799897024748275533037483582803761060697591077235201 : Int) = (73197891316302750386644474480295559191725998068649886280788068379295031131661874622978419201 : Int) * 46291958376260346144436071389100788807976617506065176164165906948351766401 * 3590612330698635885148801 := rfl
  have hBridge15 : (q11EdgeS000G029082E0LogP3 * (q11EdgeS000G029082E0LogY ^ 2)) = N3.frac (73197891316302750386644474480295559191725998068649886280788068379295031131661874622978419201) (166216476557988401471750218443835868234132685970799897024748275533037483582803761060697591077235201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (166216476557988401471750218443835868234132685970799897024748275533037483582803761060697591077235201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (166216476557988401471750218443835868234132685970799897024748275533037483582803761060697591077235201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (73197891316302750386644474480295559191725998068649886280788068379295031131661874622978419201 : Int) * 166216476557988401471750218443835868234132685970799897024748275533037483582803761060697591077235201 = (73197891316302750386644474480295559191725998068649886280788068379295031131661874622978419201 : Int) * 166216476557988401471750218443835868234132685970799897024748275533037483582803761060697591077235201 := rfl
  have hBridge19 : (q11EdgeS000G029082E0LogP3 * (q11EdgeS000G029082E0LogY ^ 2)) = q11EdgeS000G029082E0LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G029082E0LogY ^ 2) 3 q11EdgeS000G029082E0LogP3 q11EdgeS000G029082E0LogP4 q11EdgeS000G029082E0LogP3_exact hBridge19
theorem q11EdgeS000G029082E0LogP5_exact : (q11EdgeS000G029082E0LogY ^ 2) ^ (5 : Nat) = q11EdgeS000G029082E0LogP5 := by
  have hBridge1 : q11EdgeS000G029082E0LogP5 = N3.frac (6770538509465626520237004673908052794909434894717945459826692033796128541343859044292791690995400548063404700624001) (596818930294393909547861639634887229466582647955930027519535521296096584761014817663551235907792477729833510253671560144001) := rfl
  have hBridge2 : q11EdgeS000G029082E0LogP4 = N3.frac (73197891316302750386644474480295559191725998068649886280788068379295031131661874622978419201) (166216476557988401471750218443835868234132685970799897024748275533037483582803761060697591077235201) := rfl
  have hBridge3 : q11EdgeS000G029082E0LogY = N3.frac (-304132142401) (1894891113151) := rfl
  have hInt4 : (1894891113151 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1894891113151 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3590612330698635885148801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-304132142401 : Int) * (-304132142401 : Int) * (3590612330698635885148801 : Int) = (92496360041422142044801 : Int) * 1894891113151 * 1894891113151 := rfl
  have hBridge8 : (q11EdgeS000G029082E0LogY * q11EdgeS000G029082E0LogY) = N3.frac (92496360041422142044801) (3590612330698635885148801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G029082E0LogY ^ 2) = (q11EdgeS000G029082E0LogY * q11EdgeS000G029082E0LogY) := pow_two q11EdgeS000G029082E0LogY
  have hBridge10 : (q11EdgeS000G029082E0LogY ^ 2) = N3.frac (92496360041422142044801) (3590612330698635885148801) := hBridge9.trans hBridge8
  have hInt11 : (166216476557988401471750218443835868234132685970799897024748275533037483582803761060697591077235201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3590612330698635885148801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (596818930294393909547861639634887229466582647955930027519535521296096584761014817663551235907792477729833510253671560144001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (73197891316302750386644474480295559191725998068649886280788068379295031131661874622978419201 : Int) * (92496360041422142044801 : Int) * (596818930294393909547861639634887229466582647955930027519535521296096584761014817663551235907792477729833510253671560144001 : Int) = (6770538509465626520237004673908052794909434894717945459826692033796128541343859044292791690995400548063404700624001 : Int) * 166216476557988401471750218443835868234132685970799897024748275533037483582803761060697591077235201 * 3590612330698635885148801 := rfl
  have hBridge15 : (q11EdgeS000G029082E0LogP4 * (q11EdgeS000G029082E0LogY ^ 2)) = N3.frac (6770538509465626520237004673908052794909434894717945459826692033796128541343859044292791690995400548063404700624001) (596818930294393909547861639634887229466582647955930027519535521296096584761014817663551235907792477729833510253671560144001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (596818930294393909547861639634887229466582647955930027519535521296096584761014817663551235907792477729833510253671560144001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (596818930294393909547861639634887229466582647955930027519535521296096584761014817663551235907792477729833510253671560144001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (6770538509465626520237004673908052794909434894717945459826692033796128541343859044292791690995400548063404700624001 : Int) * 596818930294393909547861639634887229466582647955930027519535521296096584761014817663551235907792477729833510253671560144001 = (6770538509465626520237004673908052794909434894717945459826692033796128541343859044292791690995400548063404700624001 : Int) * 596818930294393909547861639634887229466582647955930027519535521296096584761014817663551235907792477729833510253671560144001 := rfl
  have hBridge19 : (q11EdgeS000G029082E0LogP4 * (q11EdgeS000G029082E0LogY ^ 2)) = q11EdgeS000G029082E0LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G029082E0LogY ^ 2) 4 q11EdgeS000G029082E0LogP4 q11EdgeS000G029082E0LogP5 q11EdgeS000G029082E0LogP4_exact hBridge19
theorem q11EdgeS000G029082E0LogP6_exact : (q11EdgeS000G029082E0LogY ^ 2) ^ (6 : Nat) = q11EdgeS000G029082E0LogP6 := by
  have hBridge1 : q11EdgeS000G029082E0LogP6 = N3.frac (626250167645846206100269691242274473207370361628383344325994623470594079526284135246060560596745863482062947411654935602863452022797868801) (2142945410309420423139241181589359158880752854987506554241075139011417375848359097259818427782770929442429074293454985440793927212121447896872492801) := rfl
  have hBridge2 : q11EdgeS000G029082E0LogP5 = N3.frac (6770538509465626520237004673908052794909434894717945459826692033796128541343859044292791690995400548063404700624001) (596818930294393909547861639634887229466582647955930027519535521296096584761014817663551235907792477729833510253671560144001) := rfl
  have hBridge3 : q11EdgeS000G029082E0LogY = N3.frac (-304132142401) (1894891113151) := rfl
  have hInt4 : (1894891113151 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1894891113151 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3590612330698635885148801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-304132142401 : Int) * (-304132142401 : Int) * (3590612330698635885148801 : Int) = (92496360041422142044801 : Int) * 1894891113151 * 1894891113151 := rfl
  have hBridge8 : (q11EdgeS000G029082E0LogY * q11EdgeS000G029082E0LogY) = N3.frac (92496360041422142044801) (3590612330698635885148801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G029082E0LogY ^ 2) = (q11EdgeS000G029082E0LogY * q11EdgeS000G029082E0LogY) := pow_two q11EdgeS000G029082E0LogY
  have hBridge10 : (q11EdgeS000G029082E0LogY ^ 2) = N3.frac (92496360041422142044801) (3590612330698635885148801) := hBridge9.trans hBridge8
  have hInt11 : (596818930294393909547861639634887229466582647955930027519535521296096584761014817663551235907792477729833510253671560144001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3590612330698635885148801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2142945410309420423139241181589359158880752854987506554241075139011417375848359097259818427782770929442429074293454985440793927212121447896872492801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (6770538509465626520237004673908052794909434894717945459826692033796128541343859044292791690995400548063404700624001 : Int) * (92496360041422142044801 : Int) * (2142945410309420423139241181589359158880752854987506554241075139011417375848359097259818427782770929442429074293454985440793927212121447896872492801 : Int) = (626250167645846206100269691242274473207370361628383344325994623470594079526284135246060560596745863482062947411654935602863452022797868801 : Int) * 596818930294393909547861639634887229466582647955930027519535521296096584761014817663551235907792477729833510253671560144001 * 3590612330698635885148801 := rfl
  have hBridge15 : (q11EdgeS000G029082E0LogP5 * (q11EdgeS000G029082E0LogY ^ 2)) = N3.frac (626250167645846206100269691242274473207370361628383344325994623470594079526284135246060560596745863482062947411654935602863452022797868801) (2142945410309420423139241181589359158880752854987506554241075139011417375848359097259818427782770929442429074293454985440793927212121447896872492801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2142945410309420423139241181589359158880752854987506554241075139011417375848359097259818427782770929442429074293454985440793927212121447896872492801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2142945410309420423139241181589359158880752854987506554241075139011417375848359097259818427782770929442429074293454985440793927212121447896872492801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (626250167645846206100269691242274473207370361628383344325994623470594079526284135246060560596745863482062947411654935602863452022797868801 : Int) * 2142945410309420423139241181589359158880752854987506554241075139011417375848359097259818427782770929442429074293454985440793927212121447896872492801 = (626250167645846206100269691242274473207370361628383344325994623470594079526284135246060560596745863482062947411654935602863452022797868801 : Int) * 2142945410309420423139241181589359158880752854987506554241075139011417375848359097259818427782770929442429074293454985440793927212121447896872492801 := rfl
  have hBridge19 : (q11EdgeS000G029082E0LogP5 * (q11EdgeS000G029082E0LogY ^ 2)) = q11EdgeS000G029082E0LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G029082E0LogY ^ 2) 5 q11EdgeS000G029082E0LogP5 q11EdgeS000G029082E0LogP6 q11EdgeS000G029082E0LogP5_exact hBridge19
def q11EdgeS000G029082E0LogPositive : QI := ⟨((1930346041131 : Rat) / 1099511627776), ((1930346041345 : Rat) / 1099511627776)⟩
theorem q11EdgeS000G029082E0LogPositive_exact : logPos q11EdgeS000G029082E0LogArgument q11EdgeS000G029082E0LogK = q11EdgeS000G029082E0LogPositive := by
  refine q11LogPos082_exact q11EdgeS000G029082E0LogArgument q11EdgeS000G029082E0LogK q11EdgeS000G029082E0LogDown q11EdgeS000G029082E0LogUp q11EdgeS000G029082E0LogY q11EdgeS000G029082E0LogH0 q11EdgeS000G029082E0LogP6 q11EdgeS000G029082E0LogPositive
    q11EdgeS000G029082E0LogDown_exact q11EdgeS000G029082E0LogUp_exact q11EdgeS000G029082E0LogY_exact q11EdgeS000G029082E0LogH0_exact q11EdgeS000G029082E0LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G029082E0LogDown = N3.frac (795379485375) (1099511627776) := rfl
  have hBridge5 : q11EdgeS000G029082E0LogUp = N3.frac (12427804459) (17179869184) := rfl
  have hBridge6 : q11EdgeS000G029082E0LogY = N3.frac (-304132142401) (1894891113151) := rfl
  have hBridge7 : q11EdgeS000G029082E0LogH0 = N3.frac (2086014666790620176221383464598106003170707533038453565575710547724611277852259986919956847217494741295015869950430729546694508) (2067977593470074896583340581334884250101708875167297545355190581290974666196916343204205032420500935333873113028971955898963465) := rfl
  have hBridge8 : q11EdgeS000G029082E0LogP6 = N3.frac (626250167645846206100269691242274473207370361628383344325994623470594079526284135246060560596745863482062947411654935602863452022797868801) (2142945410309420423139241181589359158880752854987506554241075139011417375848359097259818427782770929442429074293454985440793927212121447896872492801) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (795379485375 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 795379485374 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS000G029082E0LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1894891113151 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1894891113150 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-304132142401 : Int) * 1 < (0 : Int) * 1894891113151 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 304132142400 rfl
  have hBridge16 : q11EdgeS000G029082E0LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS000G029082E0LogY) = N3.frac (304132142401) (1894891113151) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-304132142401) (1894891113151))
  have hInt18 : (1894891113151 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2067977593470074896583340581334884250101708875167297545355190581290974666196916343204205032420500935333873113028971955898963465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3918592364061836369594147440807810270182965015433096547070526990258205739859615461337840427987319061267839490983658310826548561080930028215 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-304132142401 : Int) * (2086014666790620176221383464598106003170707533038453565575710547724611277852259986919956847217494741295015869950430729546694508 : Int) * (3918592364061836369594147440807810270182965015433096547070526990258205739859615461337840427987319061267839490983658310826548561080930028215 : Int) = (-634424109690939461085665509956377917191206580949974372014498191847339183688134111781614713246726111278004421711319295449781612285900633708 : Int) * 1894891113151 * 2067977593470074896583340581334884250101708875167297545355190581290974666196916343204205032420500935333873113028971955898963465 := rfl
  have hBridge22 : (q11EdgeS000G029082E0LogY * q11EdgeS000G029082E0LogH0) = N3.frac (-634424109690939461085665509956377917191206580949974372014498191847339183688134111781614713246726111278004421711319295449781612285900633708) (3918592364061836369594147440807810270182965015433096547070526990258205739859615461337840427987319061267839490983658310826548561080930028215) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (3918592364061836369594147440807810270182965015433096547070526990258205739859615461337840427987319061267839490983658310826548561080930028215 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3918592364061836369594147440807810270182965015433096547070526990258205739859615461337840427987319061267839490983658310826548561080930028215 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-634424109690939461085665509956377917191206580949974372014498191847339183688134111781614713246726111278004421711319295449781612285900633708 : Int) * (3918592364061836369594147440807810270182965015433096547070526990258205739859615461337840427987319061267839490983658310826548561080930028215 : Int) = (-1268848219381878922171331019912755834382413161899948744028996383694678367376268223563229426493452222556008843422638590899563224571801267416 : Int) * 1 * 3918592364061836369594147440807810270182965015433096547070526990258205739859615461337840427987319061267839490983658310826548561080930028215 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS000G029082E0LogY * q11EdgeS000G029082E0LogH0)) = N3.frac (-1268848219381878922171331019912755834382413161899948744028996383694678367376268223563229426493452222556008843422638590899563224571801267416) (3918592364061836369594147440807810270182965015433096547070526990258205739859615461337840427987319061267839490983658310826548561080930028215) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1894891113151 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (2142945410309420423139241181589359158880752854987506554241075139011417375848359097259818427782770929442429074293454985440793927212121447896872492801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4060648213963044096943970160451321303948286844656197576763779230168376737019560512783434814485437511310407308357291396195616503140177680505506565735199123925951 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (304132142401 : Int) * (626250167645846206100269691242274473207370361628383344325994623470594079526284135246060560596745863482062947411654935602863452022797868801 : Int) * (4060648213963044096943970160451321303948286844656197576763779230168376737019560512783434814485437511310407308357291396195616503140177680505506565735199123925951 : Int) = (190462805165116621289832816621399722676631222025510349519970012191319095430555365243042033589679402489734474031447213241844552173955992932625047131201 : Int) * 1894891113151 * 2142945410309420423139241181589359158880752854987506554241075139011417375848359097259818427782770929442429074293454985440793927212121447896872492801 := rfl
  have hBridge32 : ((-q11EdgeS000G029082E0LogY) * q11EdgeS000G029082E0LogP6) = N3.frac (190462805165116621289832816621399722676631222025510349519970012191319095430555365243042033589679402489734474031447213241844552173955992932625047131201) (4060648213963044096943970160451321303948286844656197576763779230168376737019560512783434814485437511310407308357291396195616503140177680505506565735199123925951) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1894891113151 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1894891113151 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (3590612330698635885148801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-304132142401 : Int) * (-304132142401 : Int) * (3590612330698635885148801 : Int) = (92496360041422142044801 : Int) * 1894891113151 * 1894891113151 := rfl
  have hBridge37 : (q11EdgeS000G029082E0LogY * q11EdgeS000G029082E0LogY) = N3.frac (92496360041422142044801) (3590612330698635885148801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS000G029082E0LogY ^ 2) = (q11EdgeS000G029082E0LogY * q11EdgeS000G029082E0LogY) := pow_two q11EdgeS000G029082E0LogY
  have hBridge39 : (q11EdgeS000G029082E0LogY ^ 2) = N3.frac (92496360041422142044801) (3590612330698635885148801) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (3590612330698635885148801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (3590612330698635885148801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 3590612330698635885148801 - (92496360041422142044801 : Int) * 1) * (3590612330698635885148801 : Int) = (3498115970657213743104000 : Int) * 1 * 3590612330698635885148801 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS000G029082E0LogY ^ 2)) = N3.frac (3498115970657213743104000) (3590612330698635885148801) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (4060648213963044096943970160451321303948286844656197576763779230168376737019560512783434814485437511310407308357291396195616503140177680505506565735199123925951 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3590612330698635885148801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (3956043443353569012204312078211071520854836365824707503200327183354661671369131642455668899072435690880185019367495078178936092020604808680134283886491336704000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3498115970657213743104000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (190462805165116621289832816621399722676631222025510349519970012191319095430555365243042033589679402489734474031447213241844552173955992932625047131201 : Int) * 3590612330698635885148801 * (3956043443353569012204312078211071520854836365824707503200327183354661671369131642455668899072435690880185019367495078178936092020604808680134283886491336704000 : Int) = (190462805165116621289832816621399722676631222025510349519970012191319095430555365243042033589679402489734474031447213241844552173955992932625047131201 : Int) * 4060648213963044096943970160451321303948286844656197576763779230168376737019560512783434814485437511310407308357291396195616503140177680505506565735199123925951 * (3498115970657213743104000 : Int) := rfl
  have hBridge50 : (((-q11EdgeS000G029082E0LogY) * q11EdgeS000G029082E0LogP6) / ((1 : Rat) - (q11EdgeS000G029082E0LogY ^ 2))) = N3.frac (190462805165116621289832816621399722676631222025510349519970012191319095430555365243042033589679402489734474031447213241844552173955992932625047131201) (3956043443353569012204312078211071520854836365824707503200327183354661671369131642455668899072435690880185019367495078178936092020604808680134283886491336704000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (3956043443353569012204312078211071520854836365824707503200327183354661671369131642455668899072435690880185019367495078178936092020604808680134283886491336704000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (1978021721676784506102156039105535760427418182912353751600163591677330835684565821227834449536217845440092509683747539089468046010302404340067141943245668352000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (190462805165116621289832816621399722676631222025510349519970012191319095430555365243042033589679402489734474031447213241844552173955992932625047131201 : Int) * (1978021721676784506102156039105535760427418182912353751600163591677330835684565821227834449536217845440092509683747539089468046010302404340067141943245668352000 : Int) = (190462805165116621289832816621399722676631222025510349519970012191319095430555365243042033589679402489734474031447213241844552173955992932625047131201 : Int) * 1 * 3956043443353569012204312078211071520854836365824707503200327183354661671369131642455668899072435690880185019367495078178936092020604808680134283886491336704000 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS000G029082E0LogY) * q11EdgeS000G029082E0LogP6) / ((1 : Rat) - (q11EdgeS000G029082E0LogY ^ 2)))) = N3.frac (190462805165116621289832816621399722676631222025510349519970012191319095430555365243042033589679402489734474031447213241844552173955992932625047131201) (1978021721676784506102156039105535760427418182912353751600163591677330835684565821227834449536217845440092509683747539089468046010302404340067141943245668352000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge61 : (q11EdgeS000G029082E0LogK : Rat) = (3 : Rat) := by simp only [q11EdgeS000G029082E0LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS000G029082E0LogK : Rat) = N3.frac (3) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (3 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS000G029082E0LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((12427804459 : Int) * 1099511627776 - (795379485375 : Int) * 17179869184) * (1099511627776 : Int) = (1 : Int) * 17179869184 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS000G029082E0LogUp - q11EdgeS000G029082E0LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (795379485375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (795379485375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (795379485375 : Int) = (1 : Int) * 1099511627776 * (795379485375 : Int) := rfl
  have hBridge77 : ((q11EdgeS000G029082E0LogUp - q11EdgeS000G029082E0LogDown) / q11EdgeS000G029082E0LogDown) = N3.frac (1) (795379485375) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (3918592364061836369594147440807810270182965015433096547070526990258205739859615461337840427987319061267839490983658310826548561080930028215 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (1978021721676784506102156039105535760427418182912353751600163591677330835684565821227834449536217845440092509683747539089468046010302404340067141943245668352000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (152307672569112406969866015011126253552911200084251238873212596559154474347711568234543252614288774098887123245648560509889039542793285134185169929629916463104000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-1268848219381878922171331019912755834382413161899948744028996383694678367376268223563229426493452222556008843422638590899563224571801267416 : Int) * 1978021721676784506102156039105535760427418182912353751600163591677330835684565821227834449536217845440092509683747539089468046010302404340067141943245668352000 - (190462805165116621289832816621399722676631222025510349519970012191319095430555365243042033589679402489734474031447213241844552173955992932625047131201 : Int) * 3918592364061836369594147440807810270182965015433096547070526990258205739859615461337840427987319061267839490983658310826548561080930028215) * (152307672569112406969866015011126253552911200084251238873212596559154474347711568234543252614288774098887123245648560509889039542793285134185169929629916463104000 : Int) = (-49317535798662510152655425667560912943830920759554900739850693216189271873986128512139385794578336852619199715831600551941179207139991879102254701213024516872077 : Int) * 3918592364061836369594147440807810270182965015433096547070526990258205739859615461337840427987319061267839490983658310826548561080930028215 * 1978021721676784506102156039105535760427418182912353751600163591677330835684565821227834449536217845440092509683747539089468046010302404340067141943245668352000 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS000G029082E0LogY * q11EdgeS000G029082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS000G029082E0LogY) * q11EdgeS000G029082E0LogP6) / ((1 : Rat) - (q11EdgeS000G029082E0LogY ^ 2))))) = N3.frac (-49317535798662510152655425667560912943830920759554900739850693216189271873986128512139385794578336852619199715831600551941179207139991879102254701213024516872077) (152307672569112406969866015011126253552911200084251238873212596559154474347711568234543252614288774098887123245648560509889039542793285134185169929629916463104000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (3 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (2079441541679835928251 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS000G029082E0LogK : Rat) * L2.lo) = N3.frac (2079441541679835928251) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (152307672569112406969866015011126253552911200084251238873212596559154474347711568234543252614288774098887123245648560509889039542793285134185169929629916463104000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (581007662083100917701210079235558523379940796219830470555162798153512856856199524820492754418521019359158032400697938956791074916051044975987128942985216000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-49317535798662510152655425667560912943830920759554900739850693216189271873986128512139385794578336852619199715831600551941179207139991879102254701213024516872077 : Int) * 1000000000000000000000 + (2079441541679835928251 : Int) * 152307672569112406969866015011126253552911200084251238873212596559154474347711568234543252614288774098887123245648560509889039542793285134185169929629916463104000) * (581007662083100917701210079235558523379940796219830470555162798153512856856199524820492754418521019359158032400697938956791074916051044975987128942985216000000000000000000000 : Int) = (1020039999611359597624793259789368974265971324374768057657138605419378001407329313129052530598343763742886800525064610126307525442117193097556550877426012514092639964515284091 : Int) * 152307672569112406969866015011126253552911200084251238873212596559154474347711568234543252614288774098887123245648560509889039542793285134185169929629916463104000 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS000G029082E0LogY * q11EdgeS000G029082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS000G029082E0LogY) * q11EdgeS000G029082E0LogP6) / ((1 : Rat) - (q11EdgeS000G029082E0LogY ^ 2))))) + ((q11EdgeS000G029082E0LogK : Rat) * L2.lo)) = N3.frac (1020039999611359597624793259789368974265971324374768057657138605419378001407329313129052530598343763742886800525064610126307525442117193097556550877426012514092639964515284091) (581007662083100917701210079235558523379940796219830470555162798153512856856199524820492754418521019359158032400697938956791074916051044975987128942985216000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (3918592364061836369594147440807810270182965015433096547070526990258205739859615461337840427987319061267839490983658310826548561080930028215 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1978021721676784506102156039105535760427418182912353751600163591677330835684565821227834449536217845440092509683747539089468046010302404340067141943245668352000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (50769224189704135656622005003708751184303733361417079624404198853051491449237189411514417538096258032962374415216186836629679847597761711395056643209972154368000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-1268848219381878922171331019912755834382413161899948744028996383694678367376268223563229426493452222556008843422638590899563224571801267416 : Int) * 1978021721676784506102156039105535760427418182912353751600163591677330835684565821227834449536217845440092509683747539089468046010302404340067141943245668352000 + (190462805165116621289832816621399722676631222025510349519970012191319095430555365243042033589679402489734474031447213241844552173955992932625047131201 : Int) * 3918592364061836369594147440807810270182965015433096547070526990258205739859615461337840427987319061267839490983658310826548561080930028215) * (50769224189704135656622005003708751184303733361417079624404198853051491449237189411514417538096258032962374415216186836629679847597761711395056643209972154368000 : Int) = (-16439178589777079385742488662975553061378454489117897515974033130037963332174329271944619849049954559936190577470830517032769455965310281437677263196255752889041 : Int) * 3918592364061836369594147440807810270182965015433096547070526990258205739859615461337840427987319061267839490983658310826548561080930028215 * 1978021721676784506102156039105535760427418182912353751600163591677330835684565821227834449536217845440092509683747539089468046010302404340067141943245668352000 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS000G029082E0LogY * q11EdgeS000G029082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS000G029082E0LogY) * q11EdgeS000G029082E0LogP6) / ((1 : Rat) - (q11EdgeS000G029082E0LogY ^ 2))))) = N3.frac (-16439178589777079385742488662975553061378454489117897515974033130037963332174329271944619849049954559936190577470830517032769455965310281437677263196255752889041) (50769224189704135656622005003708751184303733361417079624404198853051491449237189411514417538096258032962374415216186836629679847597761711395056643209972154368000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (50769224189704135656622005003708751184303733361417079624404198853051491449237189411514417538096258032962374415216186836629679847597761711395056643209972154368000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (795379485375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (152307672569112406969866015011126253552911200084251238873212596559154474347711568234543252614288774098887123245648560509889039542793285134185169929629916463104000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-16439178589777079385742488662975553061378454489117897515974033130037963332174329271944619849049954559936190577470830517032769455965310281437677263196255752889041 : Int) * 795379485375 + (1 : Int) * 50769224189704135656622005003708751184303733361417079624404198853051491449237189411514417538096258032962374415216186836629679847597761711395056643209972154368000) * (152307672569112406969866015011126253552911200084251238873212596559154474347711568234543252614288774098887123245648560509889039542793285134185169929629916463104000 : Int) = (-49317535769139747585280788935155449432796450574974001782523659170287504212730412620830563893744486518757866057366230463407191149018051334429031614593450269436019 : Int) * 50769224189704135656622005003708751184303733361417079624404198853051491449237189411514417538096258032962374415216186836629679847597761711395056643209972154368000 * 795379485375 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS000G029082E0LogY * q11EdgeS000G029082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS000G029082E0LogY) * q11EdgeS000G029082E0LogP6) / ((1 : Rat) - (q11EdgeS000G029082E0LogY ^ 2))))) + ((q11EdgeS000G029082E0LogUp - q11EdgeS000G029082E0LogDown) / q11EdgeS000G029082E0LogDown)) = N3.frac (-49317535769139747585280788935155449432796450574974001782523659170287504212730412620830563893744486518757866057366230463407191149018051334429031614593450269436019) (152307672569112406969866015011126253552911200084251238873212596559154474347711568234543252614288774098887123245648560509889039542793285134185169929629916463104000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (3 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (1039720770839917964127 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS000G029082E0LogK : Rat) * L2.hi) = N3.frac (1039720770839917964127) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (152307672569112406969866015011126253552911200084251238873212596559154474347711568234543252614288774098887123245648560509889039542793285134185169929629916463104000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (581007662083100917701210079235558523379940796219830470555162798153512856856199524820492754418521019359158032400697938956791074916051044975987128942985216000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-49317535769139747585280788935155449432796450574974001782523659170287504212730412620830563893744486518757866057366230463407191149018051334429031614593450269436019 : Int) * 500000000000000000000 + (1039720770839917964127 : Int) * 152307672569112406969866015011126253552911200084251238873212596559154474347711568234543252614288774098887123245648560509889039542793285134185169929629916463104000) * (581007662083100917701210079235558523379940796219830470555162798153512856856199524820492754418521019359158032400697938956791074916051044975987128942985216000000000000000000000 : Int) = (1020039999723979999265996414353703083503428860040716077516398278141830246653741032187990691776463366093369601643183798094869267949513457083010691369857478055316598970973145989 : Int) * 152307672569112406969866015011126253552911200084251238873212596559154474347711568234543252614288774098887123245648560509889039542793285134185169929629916463104000 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS000G029082E0LogY * q11EdgeS000G029082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS000G029082E0LogY) * q11EdgeS000G029082E0LogP6) / ((1 : Rat) - (q11EdgeS000G029082E0LogY ^ 2))))) + ((q11EdgeS000G029082E0LogUp - q11EdgeS000G029082E0LogDown) / q11EdgeS000G029082E0LogDown)) + ((q11EdgeS000G029082E0LogK : Rat) * L2.hi)) = N3.frac (1020039999723979999265996414353703083503428860040716077516398278141830246653741032187990691776463366093369601643183798094869267949513457083010691369857478055316598970973145989) (581007662083100917701210079235558523379940796219830470555162798153512856856199524820492754418521019359158032400697938956791074916051044975987128942985216000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (581007662083100917701210079235558523379940796219830470555162798153512856856199524820492754418521019359158032400697938956791074916051044975987128942985216000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1930346041131 : Int) * 581007662083100917701210079235558523379940796219830470555162798153512856856199524820492754418521019359158032400697938956791074916051044975987128942985216000000000000000000000 ≤ (1020039999611359597624793259789368974265971324374768057657138605419378001407329313129052530598343763742886800525064610126307525442117193097556550877426012514092639964515284091 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 424725344032902785967105384916764268929973704926917782268901427743628603922993962335141298498517912531706620954448727547636213138133509548495753714025411045310889726486511616 rfl
  have hInt115 : (1020039999611359597624793259789368974265971324374768057657138605419378001407329313129052530598343763742886800525064610126307525442117193097556550877426012514092639964515284091 : Int) * 1099511627776 < ((1930346041131 : Int)+1) * 581007662083100917701210079235558523379940796219830470555162798153512856856199524820492754418521019359158032400697938956791074916051044975987128942985216000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 156282318050198131734104694318794254449967091292912688286261370409884252933205562485351455920003106827451411446249211409154861777917535427491375228959804954689110273513488383 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS000G029082E0LogY * q11EdgeS000G029082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS000G029082E0LogY) * q11EdgeS000G029082E0LogP6) / ((1 : Rat) - (q11EdgeS000G029082E0LogY ^ 2))))) + ((q11EdgeS000G029082E0LogK : Rat) * L2.lo))) = N3.frac (1930346041131) 1099511627776 := root129_rdn_cert (1930346041131 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (581007662083100917701210079235558523379940796219830470555162798153512856856199524820492754418521019359158032400697938956791074916051044975987128942985216000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1930346041345 : Int)-1) * 581007662083100917701210079235558523379940796219830470555162798153512856856199524820492754418521019359158032400697938956791074916051044975987128942985216000000000000000000000 < (1020039999723979999265996414353703083503428860040716077516398278141830246653741032187990691776463366093369601643183798094869267949513457083010691369857478055316598970973145989 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 497534449638589701746479068938731940746667599761604735355719054353497539127995654648718462546721105906346930498423947617375190126948129095552174210582401606890321149075390463 rfl
  have hInt119 : (1020039999723979999265996414353703083503428860040716077516398278141830246653741032187990691776463366093369601643183798094869267949513457083010691369857478055316598970973145989 : Int) * 1099511627776 ≤ (1930346041345 : Int) * 581007662083100917701210079235558523379940796219830470555162798153512856856199524820492754418521019359158032400697938956791074916051044975987128942985216000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 83473212444511215954731010296826582633273196458225735199443743800015317728203870171774291871799913452811101902273991339415884789102915880434954732402814393109678850924609536 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS000G029082E0LogY * q11EdgeS000G029082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS000G029082E0LogY) * q11EdgeS000G029082E0LogP6) / ((1 : Rat) - (q11EdgeS000G029082E0LogY ^ 2))))) + ((q11EdgeS000G029082E0LogUp - q11EdgeS000G029082E0LogDown) / q11EdgeS000G029082E0LogDown)) + ((q11EdgeS000G029082E0LogK : Rat) * L2.hi))) = N3.frac (1930346041345) 1099511627776 := root129_rup_cert (1930346041345 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS000G029082E0LogPositive.lo = N3.frac (1930346041131) (1099511627776) := rfl
  have hBridge122 : q11EdgeS000G029082E0LogPositive.hi = N3.frac (1930346041345) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1930346041131 : Int) * 1099511627776 = (1930346041131 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS000G029082E0LogY * q11EdgeS000G029082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS000G029082E0LogY) * q11EdgeS000G029082E0LogP6) / ((1 : Rat) - (q11EdgeS000G029082E0LogY ^ 2))))) + ((q11EdgeS000G029082E0LogK : Rat) * L2.lo))) = q11EdgeS000G029082E0LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1930346041345 : Int) * 1099511627776 = (1930346041345 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS000G029082E0LogY * q11EdgeS000G029082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS000G029082E0LogY) * q11EdgeS000G029082E0LogP6) / ((1 : Rat) - (q11EdgeS000G029082E0LogY ^ 2))))) + ((q11EdgeS000G029082E0LogUp - q11EdgeS000G029082E0LogDown) / q11EdgeS000G029082E0LogDown)) + ((q11EdgeS000G029082E0LogK : Rat) * L2.hi))) = q11EdgeS000G029082E0LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS000G029082E0LogValue : QI := ⟨((1930346041131 : Rat) / 1099511627776), ((1930346041345 : Rat) / 1099511627776)⟩
theorem q11EdgeS000G029082E0LogValue_exact : logI q11EdgeS000G029082E0LogArgument = q11EdgeS000G029082E0LogValue := by
  refine q11LogI082_exact q11EdgeS000G029082E0LogArgument q11EdgeS000G029082E0LogK q11EdgeS000G029082E0LogPositive q11EdgeS000G029082E0LogValue q11EdgeS000G029082E0LogK_exact q11EdgeS000G029082E0LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G029082E0LogArgument = N3.frac (144826909348554584376943876409999753094914081) (25025612580461848892700651683230752025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (25025612580461848892700651683230752025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25025612580461848892700651683230752024999999 rfl
  have hInt7 : (0 : Int) * 25025612580461848892700651683230752025000000 < (144826909348554584376943876409999753094914081 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 144826909348554584376943876409999753094914080 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS000G029082E0LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G029082E0LogPositive.lo = N3.frac (1930346041131) (1099511627776) := rfl
  have hBridge10 : q11EdgeS000G029082E0LogPositive.hi = N3.frac (1930346041345) (1099511627776) := rfl
  have hBridge11 : q11EdgeS000G029082E0LogValue.lo = N3.frac (1930346041131) (1099511627776) := rfl
  have hBridge12 : q11EdgeS000G029082E0LogValue.hi = N3.frac (1930346041345) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1930346041131 : Int) * 1099511627776 = (1930346041131 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS000G029082E0LogPositive.lo = q11EdgeS000G029082E0LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1930346041345 : Int) * 1099511627776 = (1930346041345 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS000G029082E0LogPositive.hi = q11EdgeS000G029082E0LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS000G029082E0AtanMagnitude : Rat := ((12031615397522864773009 : Rat) / 259114404550000000000)
def q11EdgeS000G029082E0AtanReduced : Rat := ((259114404550000000000 : Rat) / 12031615397522864773009)
def q11EdgeS000G029082E0AtanRatio : Rat := ((259114404550000000000 : Rat) / 12031615397522864773009)
def q11EdgeS000G029082E0AtanDown : Rat := ((23679222723 : Rat) / 1099511627776)
def q11EdgeS000G029082E0AtanUp : Rat := ((5919805681 : Rat) / 274877906944)
def q11EdgeS000G029082E0AtanIndex : Nat := 0
theorem q11EdgeS000G029082E0AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS000G029082E0AtanArgument = q11EdgeS000G029082E0AtanMagnitude := by
  have hBridge1 : q11EdgeS000G029082E0AtanArgument = N3.frac (12031615397522864773009) (259114404550000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (259114404550000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 259114404549999999999 rfl
  have hInt5 : (0 : Int) * 259114404550000000000 ≤ (12031615397522864773009 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 12031615397522864773009 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS000G029082E0AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS000G029082E0AtanMagnitude = N3.frac (12031615397522864773009) (259114404550000000000) := rfl
  have hInt8 : (259114404550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (259114404550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (12031615397522864773009 : Int) * 259114404550000000000 = (12031615397522864773009 : Int) * 259114404550000000000 := rfl
  have hBridge11 : q11EdgeS000G029082E0AtanArgument = q11EdgeS000G029082E0AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS000G029082E0AtanReduced_exact : q11AtanPArg082 q11EdgeS000G029082E0AtanMagnitude = q11EdgeS000G029082E0AtanReduced := by
  have hBridge1 : q11EdgeS000G029082E0AtanMagnitude = N3.frac (12031615397522864773009) (259114404550000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (259114404550000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 259114404549999999999 rfl
  have hInt5 : (1 : Int) * 259114404550000000000 < (12031615397522864773009 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11772500992972864773008 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS000G029082E0AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (259114404550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (12031615397522864773009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (12031615397522864773009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 259114404550000000000 * (12031615397522864773009 : Int) = (259114404550000000000 : Int) * 1 * (12031615397522864773009 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS000G029082E0AtanMagnitude) = N3.frac (259114404550000000000) (12031615397522864773009) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS000G029082E0AtanReduced = N3.frac (259114404550000000000) (12031615397522864773009) := rfl
  have hInt14 : (12031615397522864773009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (12031615397522864773009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (259114404550000000000 : Int) * 12031615397522864773009 = (259114404550000000000 : Int) * 12031615397522864773009 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS000G029082E0AtanMagnitude) = q11EdgeS000G029082E0AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS000G029082E0AtanIndex_exact : atIdx q11EdgeS000G029082E0AtanReduced = q11EdgeS000G029082E0AtanIndex := by
  have hBridge1 : q11EdgeS000G029082E0AtanReduced = N3.frac (259114404550000000000) (12031615397522864773009) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (12031615397522864773009 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12031615397522864773008 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (259114404550000000000 : Int) * 8 < (1 : Int) * 12031615397522864773009 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9958700161122864773008 rfl
  have hBridge13 : q11EdgeS000G029082E0AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS000G029082E0AtanIndex]
theorem q11EdgeS000G029082E0AtanRatio_exact : (q11EdgeS000G029082E0AtanReduced - (q11EdgeS000G029082E0AtanIndex : Rat) / 4) / (1 + q11EdgeS000G029082E0AtanReduced * ((q11EdgeS000G029082E0AtanIndex : Rat) / 4)) = q11EdgeS000G029082E0AtanRatio := by
  have hBridge1 : q11EdgeS000G029082E0AtanReduced = N3.frac (259114404550000000000) (12031615397522864773009) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS000G029082E0AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS000G029082E0AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS000G029082E0AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS000G029082E0AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (12031615397522864773009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (12031615397522864773009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((259114404550000000000 : Int) * 1 - (0 : Int) * 12031615397522864773009) * (12031615397522864773009 : Int) = (259114404550000000000 : Int) * 12031615397522864773009 * 1 := rfl
  have hBridge16 : (q11EdgeS000G029082E0AtanReduced - ((q11EdgeS000G029082E0AtanIndex : Rat) / (4 : Rat))) = N3.frac (259114404550000000000) (12031615397522864773009) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (12031615397522864773009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (259114404550000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 12031615397522864773009 * 1 := rfl
  have hBridge22 : (q11EdgeS000G029082E0AtanReduced * ((q11EdgeS000G029082E0AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS000G029082E0AtanReduced * ((q11EdgeS000G029082E0AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (12031615397522864773009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (12031615397522864773009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (259114404550000000000 : Int) * 1 * (12031615397522864773009 : Int) = (259114404550000000000 : Int) * 12031615397522864773009 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS000G029082E0AtanReduced - ((q11EdgeS000G029082E0AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G029082E0AtanReduced * ((q11EdgeS000G029082E0AtanIndex : Rat) / (4 : Rat))))) = N3.frac (259114404550000000000) (12031615397522864773009) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS000G029082E0AtanRatio = N3.frac (259114404550000000000) (12031615397522864773009) := rfl
  have hInt35 : (12031615397522864773009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (12031615397522864773009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (259114404550000000000 : Int) * 12031615397522864773009 = (259114404550000000000 : Int) * 12031615397522864773009 := rfl
  have hBridge38 : ((q11EdgeS000G029082E0AtanReduced - ((q11EdgeS000G029082E0AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G029082E0AtanReduced * ((q11EdgeS000G029082E0AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS000G029082E0AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS000G029082E0AtanDown_exact : rdn q11EdgeS000G029082E0AtanRatio = q11EdgeS000G029082E0AtanDown := by
  have hBridge1 : q11EdgeS000G029082E0AtanRatio = N3.frac (259114404550000000000) (12031615397522864773009) := rfl
  have hInt2 : 0 < (12031615397522864773009 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (23679222723 : Int) * 12031615397522864773009 ≤ (259114404550000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 11559383335709050116493 rfl
  have hInt4 : (259114404550000000000 : Int) * 1099511627776 < ((23679222723 : Int)+1) * 12031615397522864773009 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 472232061813814656515 rfl
  have hBridge5 : (rdn q11EdgeS000G029082E0AtanRatio) = N3.frac (23679222723) 1099511627776 := root129_rdn_cert (23679222723 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G029082E0AtanDown = N3.frac (23679222723) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (23679222723 : Int) * 1099511627776 = (23679222723 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS000G029082E0AtanRatio) = q11EdgeS000G029082E0AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS000G029082E0AtanUp_exact : rup q11EdgeS000G029082E0AtanRatio = q11EdgeS000G029082E0AtanUp := by
  have hBridge1 : q11EdgeS000G029082E0AtanRatio = N3.frac (259114404550000000000) (12031615397522864773009) := rfl
  have hInt2 : 0 < (12031615397522864773009 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((23679222724 : Int)-1) * 12031615397522864773009 < (259114404550000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11559383335709050116492 rfl
  have hInt4 : (259114404550000000000 : Int) * 1099511627776 ≤ (23679222724 : Int) * 12031615397522864773009 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 472232061813814656516 rfl
  have hBridge5 : (rup q11EdgeS000G029082E0AtanRatio) = N3.frac (23679222724) 1099511627776 := root129_rup_cert (23679222724 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G029082E0AtanUp = N3.frac (5919805681) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (23679222724 : Int) * 274877906944 = (5919805681 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS000G029082E0AtanRatio) = q11EdgeS000G029082E0AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS000G029082E0AtanH0 : Rat := ((994012546138151468424280966972052961658215452802483928420225788325431896760580541963683162021694936017789781787861922985317 : Rat) / (385 * 2 ^ 400))
def q11EdgeS000G029082E0AtanH1 : Rat := ((822126237300363511226588767765198376570881315740642359933454410533289089156750385410287295935323401 : Rat) / (1155 * 2 ^ 320))
def q11EdgeS000G029082E0AtanH2 : Rat := ((136002169273051834339301918624396881659268250567432194309786458502526323157 : Rat) / (385 * 2 ^ 240))
def q11EdgeS000G029082E0AtanH3 : Rat := ((16070720815521179822102288798473135532675720525111 : Rat) / (77 * 2 ^ 160))
def q11EdgeS000G029082E0AtanH4 : Rat := ((13293137665462031965955375 : Rat) / (99 * 2 ^ 80))
def q11EdgeS000G029082E0AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G029082E0AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G029082E0AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G029082E0AtanP1 : Rat := ((560705588765439534729 : Rat) / (1 * 2 ^ 80))
def q11EdgeS000G029082E0AtanP2 : Rat := ((314390757272798193383238412630147997103441 : Rat) / (1 * 2 ^ 160))
def q11EdgeS000G029082E0AtanP3 : Rat := ((176280654659056702396275025569151536193808182789577118724902489 : Rat) / (1 * 2 ^ 240))
def q11EdgeS000G029082E0AtanP4 : Rat := ((98841548258563510126396285629699921717026429369725457631119155404862286926054040481 : Rat) / (1 * 2 ^ 320))
def q11EdgeS000G029082E0AtanP5 : Rat := ((55421008510805457691693837036062697723770570554260815013784588136977135474555077816672612201687171364649 : Rat) / (1 * 2 ^ 400))
def q11EdgeS000G029082E0AtanP6 : Rat := ((31074869207025609477353194315845737080873619079477809076259581489349202153814735443737812610321253454648756716777022558395121 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS000G029082E0AtanH6_exact : hsum (-q11EdgeS000G029082E0AtanDown ^ 2) 6 0 = q11EdgeS000G029082E0AtanH6 := by
  have hBridge1 : q11EdgeS000G029082E0AtanDown = N3.frac (23679222723) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (23679222723 : Int) * (23679222723 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (560705588765439534729 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G029082E0AtanDown * q11EdgeS000G029082E0AtanDown) = N3.frac (560705588765439534729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G029082E0AtanDown ^ 2) = (q11EdgeS000G029082E0AtanDown * q11EdgeS000G029082E0AtanDown) := pow_two q11EdgeS000G029082E0AtanDown
  have hBridge8 : (q11EdgeS000G029082E0AtanDown ^ 2) = N3.frac (560705588765439534729) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G029082E0AtanDown ^ 2)) = N3.frac (-560705588765439534729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (560705588765439534729) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G029082E0AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS000G029082E0AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS000G029082E0AtanH5_exact : hsum (-q11EdgeS000G029082E0AtanDown ^ 2) 5 1 = q11EdgeS000G029082E0AtanH5 := by
  have hBridge1 : q11EdgeS000G029082E0AtanDown = N3.frac (23679222723) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (23679222723 : Int) * (23679222723 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (560705588765439534729 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G029082E0AtanDown * q11EdgeS000G029082E0AtanDown) = N3.frac (560705588765439534729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G029082E0AtanDown ^ 2) = (q11EdgeS000G029082E0AtanDown * q11EdgeS000G029082E0AtanDown) := pow_two q11EdgeS000G029082E0AtanDown
  have hBridge8 : (q11EdgeS000G029082E0AtanDown ^ 2) = N3.frac (560705588765439534729) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G029082E0AtanDown ^ 2)) = N3.frac (-560705588765439534729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (560705588765439534729) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G029082E0AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G029082E0AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-560705588765439534729 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS000G029082E0AtanDown ^ 2)) * q11EdgeS000G029082E0AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G029082E0AtanDown ^ 2)) * q11EdgeS000G029082E0AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G029082E0AtanDown ^ 2)) * q11EdgeS000G029082E0AtanH6)) = q11EdgeS000G029082E0AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G029082E0AtanDown ^ 2) 5 0 q11EdgeS000G029082E0AtanH6 q11EdgeS000G029082E0AtanH5 q11EdgeS000G029082E0AtanH6_exact hBridge33
private theorem root158SharedFracBridge_aac972c570a8a45c : q11EdgeS000G029082E0AtanH4 = N3.frac (13293137665462031965955375) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS000G029082E0AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G029082E0AtanH4_exact : hsum (-q11EdgeS000G029082E0AtanDown ^ 2) 4 2 = q11EdgeS000G029082E0AtanH4 := by
  have hBridge1 : q11EdgeS000G029082E0AtanDown = N3.frac (23679222723) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (23679222723 : Int) * (23679222723 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (560705588765439534729 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G029082E0AtanDown * q11EdgeS000G029082E0AtanDown) = N3.frac (560705588765439534729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G029082E0AtanDown ^ 2) = (q11EdgeS000G029082E0AtanDown * q11EdgeS000G029082E0AtanDown) := pow_two q11EdgeS000G029082E0AtanDown
  have hBridge8 : (q11EdgeS000G029082E0AtanDown ^ 2) = N3.frac (560705588765439534729) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G029082E0AtanDown ^ 2)) = N3.frac (-560705588765439534729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (560705588765439534729) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G029082E0AtanH4 = N3.frac (13293137665462031965955375) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_aac972c570a8a45c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G029082E0AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-560705588765439534729 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-560705588765439534729 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS000G029082E0AtanDown ^ 2)) * q11EdgeS000G029082E0AtanH5) = N3.frac (-560705588765439534729) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-560705588765439534729 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13293137665462031965955375 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G029082E0AtanDown ^ 2)) * q11EdgeS000G029082E0AtanH5)) = N3.frac (13293137665462031965955375) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13293137665462031965955375 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13293137665462031965955375 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G029082E0AtanDown ^ 2)) * q11EdgeS000G029082E0AtanH5)) = q11EdgeS000G029082E0AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G029082E0AtanDown ^ 2) 4 1 q11EdgeS000G029082E0AtanH5 q11EdgeS000G029082E0AtanH4 q11EdgeS000G029082E0AtanH5_exact hBridge33
private theorem root158SharedFracBridge_6b4a95d448bb682f : q11EdgeS000G029082E0AtanH3 = N3.frac (16070720815521179822102288798473135532675720525111) (((77 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS000G029082E0AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G029082E0AtanH3_exact : hsum (-q11EdgeS000G029082E0AtanDown ^ 2) 3 3 = q11EdgeS000G029082E0AtanH3 := by
  have hBridge1 : q11EdgeS000G029082E0AtanDown = N3.frac (23679222723) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (23679222723 : Int) * (23679222723 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (560705588765439534729 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G029082E0AtanDown * q11EdgeS000G029082E0AtanDown) = N3.frac (560705588765439534729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G029082E0AtanDown ^ 2) = (q11EdgeS000G029082E0AtanDown * q11EdgeS000G029082E0AtanDown) := pow_two q11EdgeS000G029082E0AtanDown
  have hBridge8 : (q11EdgeS000G029082E0AtanDown ^ 2) = N3.frac (560705588765439534729) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G029082E0AtanDown ^ 2)) = N3.frac (-560705588765439534729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (560705588765439534729) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G029082E0AtanH3 = N3.frac (16070720815521179822102288798473135532675720525111) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_6b4a95d448bb682f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G029082E0AtanH4 = N3.frac (13293137665462031965955375) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_aac972c570a8a45c
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-560705588765439534729 : Int) * (13293137665462031965955375 : Int) * (((11 * 2 ^ 160 : Nat) : Int) : Int) = (-828170731250325448320623057996811934219635375 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G029082E0AtanDown ^ 2)) * q11EdgeS000G029082E0AtanH4) = N3.frac (-828170731250325448320623057996811934219635375) (((11 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 160 : Nat) : Int) + (-828170731250325448320623057996811934219635375 : Int) * 7) * (((77 * 2 ^ 160 : Nat) : Int) : Int) = (16070720815521179822102288798473135532675720525111 : Int) * 7 * ((11 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G029082E0AtanDown ^ 2)) * q11EdgeS000G029082E0AtanH4)) = N3.frac (16070720815521179822102288798473135532675720525111) (((77 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (16070720815521179822102288798473135532675720525111 : Int) * ((77 * 2 ^ 160 : Nat) : Int) = (16070720815521179822102288798473135532675720525111 : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G029082E0AtanDown ^ 2)) * q11EdgeS000G029082E0AtanH4)) = q11EdgeS000G029082E0AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G029082E0AtanDown ^ 2) 3 2 q11EdgeS000G029082E0AtanH4 q11EdgeS000G029082E0AtanH3 q11EdgeS000G029082E0AtanH4_exact hBridge33
private theorem root158SharedFracBridge_daf887a6b6e9c518 : q11EdgeS000G029082E0AtanH2 = N3.frac (136002169273051834339301918624396881659268250567432194309786458502526323157) (((385 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS000G029082E0AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G029082E0AtanH2_exact : hsum (-q11EdgeS000G029082E0AtanDown ^ 2) 2 4 = q11EdgeS000G029082E0AtanH2 := by
  have hBridge1 : q11EdgeS000G029082E0AtanDown = N3.frac (23679222723) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (23679222723 : Int) * (23679222723 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (560705588765439534729 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G029082E0AtanDown * q11EdgeS000G029082E0AtanDown) = N3.frac (560705588765439534729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G029082E0AtanDown ^ 2) = (q11EdgeS000G029082E0AtanDown * q11EdgeS000G029082E0AtanDown) := pow_two q11EdgeS000G029082E0AtanDown
  have hBridge8 : (q11EdgeS000G029082E0AtanDown ^ 2) = N3.frac (560705588765439534729) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G029082E0AtanDown ^ 2)) = N3.frac (-560705588765439534729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (560705588765439534729) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G029082E0AtanH2 = N3.frac (136002169273051834339301918624396881659268250567432194309786458502526323157) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_daf887a6b6e9c518
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G029082E0AtanH3 = N3.frac (16070720815521179822102288798473135532675720525111) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_6b4a95d448bb682f
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-560705588765439534729 : Int) * (16070720815521179822102288798473135532675720525111 : Int) * (((77 * 2 ^ 240 : Nat) : Int) : Int) = (-9010942976751807722397786561568811889601898398093093115443799401079919 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G029082E0AtanDown ^ 2)) * q11EdgeS000G029082E0AtanH3) = N3.frac (-9010942976751807722397786561568811889601898398093093115443799401079919) (((77 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 240 : Nat) : Int) + (-9010942976751807722397786561568811889601898398093093115443799401079919 : Int) * 5) * (((385 * 2 ^ 240 : Nat) : Int) : Int) = (136002169273051834339301918624396881659268250567432194309786458502526323157 : Int) * 5 * ((77 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G029082E0AtanDown ^ 2)) * q11EdgeS000G029082E0AtanH3)) = N3.frac (136002169273051834339301918624396881659268250567432194309786458502526323157) (((385 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (136002169273051834339301918624396881659268250567432194309786458502526323157 : Int) * ((385 * 2 ^ 240 : Nat) : Int) = (136002169273051834339301918624396881659268250567432194309786458502526323157 : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G029082E0AtanDown ^ 2)) * q11EdgeS000G029082E0AtanH3)) = q11EdgeS000G029082E0AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G029082E0AtanDown ^ 2) 2 3 q11EdgeS000G029082E0AtanH3 q11EdgeS000G029082E0AtanH2 q11EdgeS000G029082E0AtanH3_exact hBridge33
private theorem root158SharedFracBridge_f2d3837d53a0075b : q11EdgeS000G029082E0AtanH1 = N3.frac (822126237300363511226588767765198376570881315740642359933454410533289089156750385410287295935323401) (((1155 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS000G029082E0AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G029082E0AtanH1_exact : hsum (-q11EdgeS000G029082E0AtanDown ^ 2) 1 5 = q11EdgeS000G029082E0AtanH1 := by
  have hBridge1 : q11EdgeS000G029082E0AtanDown = N3.frac (23679222723) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (23679222723 : Int) * (23679222723 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (560705588765439534729 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G029082E0AtanDown * q11EdgeS000G029082E0AtanDown) = N3.frac (560705588765439534729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G029082E0AtanDown ^ 2) = (q11EdgeS000G029082E0AtanDown * q11EdgeS000G029082E0AtanDown) := pow_two q11EdgeS000G029082E0AtanDown
  have hBridge8 : (q11EdgeS000G029082E0AtanDown ^ 2) = N3.frac (560705588765439534729) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G029082E0AtanDown ^ 2)) = N3.frac (-560705588765439534729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (560705588765439534729) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G029082E0AtanH1 = N3.frac (822126237300363511226588767765198376570881315740642359933454410533289089156750385410287295935323401) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_f2d3837d53a0075b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G029082E0AtanH2 = N3.frac (136002169273051834339301918624396881659268250567432194309786458502526323157) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_daf887a6b6e9c518
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-560705588765439534729 : Int) * (136002169273051834339301918624396881659268250567432194309786458502526323157 : Int) * (((385 * 2 ^ 320 : Nat) : Int) : Int) = (-76257176395623498498196370026395850386641788889652165385536159421835089598742116184369178419453 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G029082E0AtanDown ^ 2)) * q11EdgeS000G029082E0AtanH2) = N3.frac (-76257176395623498498196370026395850386641788889652165385536159421835089598742116184369178419453) (((385 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 320 : Nat) : Int) + (-76257176395623498498196370026395850386641788889652165385536159421835089598742116184369178419453 : Int) * 3) * (((1155 * 2 ^ 320 : Nat) : Int) : Int) = (822126237300363511226588767765198376570881315740642359933454410533289089156750385410287295935323401 : Int) * 3 * ((385 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G029082E0AtanDown ^ 2)) * q11EdgeS000G029082E0AtanH2)) = N3.frac (822126237300363511226588767765198376570881315740642359933454410533289089156750385410287295935323401) (((1155 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (822126237300363511226588767765198376570881315740642359933454410533289089156750385410287295935323401 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) = (822126237300363511226588767765198376570881315740642359933454410533289089156750385410287295935323401 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G029082E0AtanDown ^ 2)) * q11EdgeS000G029082E0AtanH2)) = q11EdgeS000G029082E0AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G029082E0AtanDown ^ 2) 1 4 q11EdgeS000G029082E0AtanH2 q11EdgeS000G029082E0AtanH1 q11EdgeS000G029082E0AtanH2_exact hBridge33
private theorem root158SharedFracBridge_04e2d6c32d756371 : q11EdgeS000G029082E0AtanH0 = N3.frac (994012546138151468424280966972052961658215452802483928420225788325431896760580541963683162021694936017789781787861922985317) (((385 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS000G029082E0AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G029082E0AtanH0_exact : hsum (-q11EdgeS000G029082E0AtanDown ^ 2) 0 6 = q11EdgeS000G029082E0AtanH0 := by
  have hBridge1 : q11EdgeS000G029082E0AtanDown = N3.frac (23679222723) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (23679222723 : Int) * (23679222723 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (560705588765439534729 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G029082E0AtanDown * q11EdgeS000G029082E0AtanDown) = N3.frac (560705588765439534729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G029082E0AtanDown ^ 2) = (q11EdgeS000G029082E0AtanDown * q11EdgeS000G029082E0AtanDown) := pow_two q11EdgeS000G029082E0AtanDown
  have hBridge8 : (q11EdgeS000G029082E0AtanDown ^ 2) = N3.frac (560705588765439534729) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G029082E0AtanDown ^ 2)) = N3.frac (-560705588765439534729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (560705588765439534729) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G029082E0AtanH0 = N3.frac (994012546138151468424280966972052961658215452802483928420225788325431896760580541963683162021694936017789781787861922985317) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_04e2d6c32d756371
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G029082E0AtanH1 = N3.frac (822126237300363511226588767765198376570881315740642359933454410533289089156750385410287295935323401) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_f2d3837d53a0075b
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-560705588765439534729 : Int) * (822126237300363511226588767765198376570881315740642359933454410533289089156750385410287295935323401 : Int) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (-153656925308338593247914249106609958721277436767124019578063942717437715903317968730298991158129085032939421645861964443 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G029082E0AtanDown ^ 2)) * q11EdgeS000G029082E0AtanH1) = N3.frac (-153656925308338593247914249106609958721277436767124019578063942717437715903317968730298991158129085032939421645861964443) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 400 : Nat) : Int) + (-153656925308338593247914249106609958721277436767124019578063942717437715903317968730298991158129085032939421645861964443 : Int) * 1) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (994012546138151468424280966972052961658215452802483928420225788325431896760580541963683162021694936017789781787861922985317 : Int) * 1 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G029082E0AtanDown ^ 2)) * q11EdgeS000G029082E0AtanH1)) = N3.frac (994012546138151468424280966972052961658215452802483928420225788325431896760580541963683162021694936017789781787861922985317) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (994012546138151468424280966972052961658215452802483928420225788325431896760580541963683162021694936017789781787861922985317 : Int) * ((385 * 2 ^ 400 : Nat) : Int) = (994012546138151468424280966972052961658215452802483928420225788325431896760580541963683162021694936017789781787861922985317 : Int) * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G029082E0AtanDown ^ 2)) * q11EdgeS000G029082E0AtanH1)) = q11EdgeS000G029082E0AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G029082E0AtanDown ^ 2) 0 5 q11EdgeS000G029082E0AtanH1 q11EdgeS000G029082E0AtanH0 q11EdgeS000G029082E0AtanH1_exact hBridge33
theorem q11EdgeS000G029082E0AtanP0_exact : (q11EdgeS000G029082E0AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS000G029082E0AtanP0 := by
  have hBridge1 : q11EdgeS000G029082E0AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G029082E0AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_12204841f07859e7 : q11EdgeS000G029082E0AtanP1 = N3.frac (560705588765439534729) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS000G029082E0AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G029082E0AtanP1_exact : (q11EdgeS000G029082E0AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS000G029082E0AtanP1 := by
  have hBridge1 : q11EdgeS000G029082E0AtanP1 = N3.frac (560705588765439534729) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_12204841f07859e7
  have hBridge2 : q11EdgeS000G029082E0AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G029082E0AtanDown = N3.frac (23679222723) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (23679222723 : Int) * (23679222723 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (560705588765439534729 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G029082E0AtanDown * q11EdgeS000G029082E0AtanDown) = N3.frac (560705588765439534729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G029082E0AtanDown ^ 2) = (q11EdgeS000G029082E0AtanDown * q11EdgeS000G029082E0AtanDown) := pow_two q11EdgeS000G029082E0AtanDown
  have hBridge10 : (q11EdgeS000G029082E0AtanDown ^ 2) = N3.frac (560705588765439534729) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (560705588765439534729 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (560705588765439534729 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G029082E0AtanP0 * (q11EdgeS000G029082E0AtanDown ^ 2)) = N3.frac (560705588765439534729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (560705588765439534729 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (560705588765439534729 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G029082E0AtanP0 * (q11EdgeS000G029082E0AtanDown ^ 2)) = q11EdgeS000G029082E0AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G029082E0AtanDown ^ 2) 0 q11EdgeS000G029082E0AtanP0 q11EdgeS000G029082E0AtanP1 q11EdgeS000G029082E0AtanP0_exact hBridge19
private theorem root158SharedFracBridge_5b678bd57a6ea675 : q11EdgeS000G029082E0AtanP2 = N3.frac (314390757272798193383238412630147997103441) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS000G029082E0AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G029082E0AtanP2_exact : (q11EdgeS000G029082E0AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS000G029082E0AtanP2 := by
  have hBridge1 : q11EdgeS000G029082E0AtanP2 = N3.frac (314390757272798193383238412630147997103441) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_5b678bd57a6ea675
  have hBridge2 : q11EdgeS000G029082E0AtanP1 = N3.frac (560705588765439534729) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_12204841f07859e7
  have hBridge3 : q11EdgeS000G029082E0AtanDown = N3.frac (23679222723) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (23679222723 : Int) * (23679222723 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (560705588765439534729 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G029082E0AtanDown * q11EdgeS000G029082E0AtanDown) = N3.frac (560705588765439534729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G029082E0AtanDown ^ 2) = (q11EdgeS000G029082E0AtanDown * q11EdgeS000G029082E0AtanDown) := pow_two q11EdgeS000G029082E0AtanDown
  have hBridge10 : (q11EdgeS000G029082E0AtanDown ^ 2) = N3.frac (560705588765439534729) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (560705588765439534729 : Int) * (560705588765439534729 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (314390757272798193383238412630147997103441 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G029082E0AtanP1 * (q11EdgeS000G029082E0AtanDown ^ 2)) = N3.frac (314390757272798193383238412630147997103441) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (314390757272798193383238412630147997103441 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (314390757272798193383238412630147997103441 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G029082E0AtanP1 * (q11EdgeS000G029082E0AtanDown ^ 2)) = q11EdgeS000G029082E0AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G029082E0AtanDown ^ 2) 1 q11EdgeS000G029082E0AtanP1 q11EdgeS000G029082E0AtanP2 q11EdgeS000G029082E0AtanP1_exact hBridge19
private theorem root158SharedFracBridge_efe9892261f7ba5a : q11EdgeS000G029082E0AtanP3 = N3.frac (176280654659056702396275025569151536193808182789577118724902489) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS000G029082E0AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G029082E0AtanP3_exact : (q11EdgeS000G029082E0AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS000G029082E0AtanP3 := by
  have hBridge1 : q11EdgeS000G029082E0AtanP3 = N3.frac (176280654659056702396275025569151536193808182789577118724902489) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_efe9892261f7ba5a
  have hBridge2 : q11EdgeS000G029082E0AtanP2 = N3.frac (314390757272798193383238412630147997103441) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_5b678bd57a6ea675
  have hBridge3 : q11EdgeS000G029082E0AtanDown = N3.frac (23679222723) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (23679222723 : Int) * (23679222723 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (560705588765439534729 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G029082E0AtanDown * q11EdgeS000G029082E0AtanDown) = N3.frac (560705588765439534729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G029082E0AtanDown ^ 2) = (q11EdgeS000G029082E0AtanDown * q11EdgeS000G029082E0AtanDown) := pow_two q11EdgeS000G029082E0AtanDown
  have hBridge10 : (q11EdgeS000G029082E0AtanDown ^ 2) = N3.frac (560705588765439534729) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (314390757272798193383238412630147997103441 : Int) * (560705588765439534729 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (176280654659056702396275025569151536193808182789577118724902489 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G029082E0AtanP2 * (q11EdgeS000G029082E0AtanDown ^ 2)) = N3.frac (176280654659056702396275025569151536193808182789577118724902489) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (176280654659056702396275025569151536193808182789577118724902489 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (176280654659056702396275025569151536193808182789577118724902489 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G029082E0AtanP2 * (q11EdgeS000G029082E0AtanDown ^ 2)) = q11EdgeS000G029082E0AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G029082E0AtanDown ^ 2) 2 q11EdgeS000G029082E0AtanP2 q11EdgeS000G029082E0AtanP3 q11EdgeS000G029082E0AtanP2_exact hBridge19
private theorem root158SharedFracBridge_495f83baf9608a08 : q11EdgeS000G029082E0AtanP4 = N3.frac (98841548258563510126396285629699921717026429369725457631119155404862286926054040481) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS000G029082E0AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G029082E0AtanP4_exact : (q11EdgeS000G029082E0AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS000G029082E0AtanP4 := by
  have hBridge1 : q11EdgeS000G029082E0AtanP4 = N3.frac (98841548258563510126396285629699921717026429369725457631119155404862286926054040481) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_495f83baf9608a08
  have hBridge2 : q11EdgeS000G029082E0AtanP3 = N3.frac (176280654659056702396275025569151536193808182789577118724902489) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_efe9892261f7ba5a
  have hBridge3 : q11EdgeS000G029082E0AtanDown = N3.frac (23679222723) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (23679222723 : Int) * (23679222723 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (560705588765439534729 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G029082E0AtanDown * q11EdgeS000G029082E0AtanDown) = N3.frac (560705588765439534729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G029082E0AtanDown ^ 2) = (q11EdgeS000G029082E0AtanDown * q11EdgeS000G029082E0AtanDown) := pow_two q11EdgeS000G029082E0AtanDown
  have hBridge10 : (q11EdgeS000G029082E0AtanDown ^ 2) = N3.frac (560705588765439534729) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (176280654659056702396275025569151536193808182789577118724902489 : Int) * (560705588765439534729 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (98841548258563510126396285629699921717026429369725457631119155404862286926054040481 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G029082E0AtanP3 * (q11EdgeS000G029082E0AtanDown ^ 2)) = N3.frac (98841548258563510126396285629699921717026429369725457631119155404862286926054040481) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (98841548258563510126396285629699921717026429369725457631119155404862286926054040481 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (98841548258563510126396285629699921717026429369725457631119155404862286926054040481 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G029082E0AtanP3 * (q11EdgeS000G029082E0AtanDown ^ 2)) = q11EdgeS000G029082E0AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G029082E0AtanDown ^ 2) 3 q11EdgeS000G029082E0AtanP3 q11EdgeS000G029082E0AtanP4 q11EdgeS000G029082E0AtanP3_exact hBridge19
private theorem root158SharedFracBridge_30692731c94e39e2 : q11EdgeS000G029082E0AtanP5 = N3.frac (55421008510805457691693837036062697723770570554260815013784588136977135474555077816672612201687171364649) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS000G029082E0AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G029082E0AtanP5_exact : (q11EdgeS000G029082E0AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS000G029082E0AtanP5 := by
  have hBridge1 : q11EdgeS000G029082E0AtanP5 = N3.frac (55421008510805457691693837036062697723770570554260815013784588136977135474555077816672612201687171364649) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_30692731c94e39e2
  have hBridge2 : q11EdgeS000G029082E0AtanP4 = N3.frac (98841548258563510126396285629699921717026429369725457631119155404862286926054040481) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_495f83baf9608a08
  have hBridge3 : q11EdgeS000G029082E0AtanDown = N3.frac (23679222723) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (23679222723 : Int) * (23679222723 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (560705588765439534729 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G029082E0AtanDown * q11EdgeS000G029082E0AtanDown) = N3.frac (560705588765439534729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G029082E0AtanDown ^ 2) = (q11EdgeS000G029082E0AtanDown * q11EdgeS000G029082E0AtanDown) := pow_two q11EdgeS000G029082E0AtanDown
  have hBridge10 : (q11EdgeS000G029082E0AtanDown ^ 2) = N3.frac (560705588765439534729) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (98841548258563510126396285629699921717026429369725457631119155404862286926054040481 : Int) * (560705588765439534729 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (55421008510805457691693837036062697723770570554260815013784588136977135474555077816672612201687171364649 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G029082E0AtanP4 * (q11EdgeS000G029082E0AtanDown ^ 2)) = N3.frac (55421008510805457691693837036062697723770570554260815013784588136977135474555077816672612201687171364649) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (55421008510805457691693837036062697723770570554260815013784588136977135474555077816672612201687171364649 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (55421008510805457691693837036062697723770570554260815013784588136977135474555077816672612201687171364649 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G029082E0AtanP4 * (q11EdgeS000G029082E0AtanDown ^ 2)) = q11EdgeS000G029082E0AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G029082E0AtanDown ^ 2) 4 q11EdgeS000G029082E0AtanP4 q11EdgeS000G029082E0AtanP5 q11EdgeS000G029082E0AtanP4_exact hBridge19
private theorem root158SharedFracBridge_bba845101aa5b61c : q11EdgeS000G029082E0AtanP6 = N3.frac (31074869207025609477353194315845737080873619079477809076259581489349202153814735443737812610321253454648756716777022558395121) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS000G029082E0AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G029082E0AtanP6_exact : (q11EdgeS000G029082E0AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS000G029082E0AtanP6 := by
  have hBridge1 : q11EdgeS000G029082E0AtanP6 = N3.frac (31074869207025609477353194315845737080873619079477809076259581489349202153814735443737812610321253454648756716777022558395121) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_bba845101aa5b61c
  have hBridge2 : q11EdgeS000G029082E0AtanP5 = N3.frac (55421008510805457691693837036062697723770570554260815013784588136977135474555077816672612201687171364649) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_30692731c94e39e2
  have hBridge3 : q11EdgeS000G029082E0AtanDown = N3.frac (23679222723) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (23679222723 : Int) * (23679222723 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (560705588765439534729 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G029082E0AtanDown * q11EdgeS000G029082E0AtanDown) = N3.frac (560705588765439534729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G029082E0AtanDown ^ 2) = (q11EdgeS000G029082E0AtanDown * q11EdgeS000G029082E0AtanDown) := pow_two q11EdgeS000G029082E0AtanDown
  have hBridge10 : (q11EdgeS000G029082E0AtanDown ^ 2) = N3.frac (560705588765439534729) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (55421008510805457691693837036062697723770570554260815013784588136977135474555077816672612201687171364649 : Int) * (560705588765439534729 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (31074869207025609477353194315845737080873619079477809076259581489349202153814735443737812610321253454648756716777022558395121 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G029082E0AtanP5 * (q11EdgeS000G029082E0AtanDown ^ 2)) = N3.frac (31074869207025609477353194315845737080873619079477809076259581489349202153814735443737812610321253454648756716777022558395121) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (31074869207025609477353194315845737080873619079477809076259581489349202153814735443737812610321253454648756716777022558395121 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (31074869207025609477353194315845737080873619079477809076259581489349202153814735443737812610321253454648756716777022558395121 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G029082E0AtanP5 * (q11EdgeS000G029082E0AtanDown ^ 2)) = q11EdgeS000G029082E0AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G029082E0AtanDown ^ 2) 5 q11EdgeS000G029082E0AtanP5 q11EdgeS000G029082E0AtanP6 q11EdgeS000G029082E0AtanP5_exact hBridge19
def q11EdgeS000G029082E0AtanSeries : QI := ⟨((28455024346877687935155487675829720485043402709379222742480616636577183168761244281213256519449445874445400079866185529653416752265102525589056981019220074081 : Rat) / (385 * 2 ^ 520)), ((28455024348079561127070728387739463528394377948847057241919326056041841160165679521568387991949175141584977121325858046306891689720183543754394945828954218911 : Rat) / (385 * 2 ^ 520))⟩
def q11EdgeS000G029082E0AtanShifted : QI := ⟨((28455024346877687935155487675829720485043402709379222742480616636577183168761244281213256519449445874445400079866185529653416752265102525589056981019220074081 : Rat) / (385 * 2 ^ 520)), ((28455024348079561127070728387739463528394377948847057241919326056041841160165679521568387991949175141584977121325858046306891689720183543754394945828954218911 : Rat) / (385 * 2 ^ 520))⟩
def q11EdgeS000G029082E0AtanPositive : QI := ⟨((39049354043601375422773781849455281329507131202078229549820864304301884094454185403813046595108083953720401547387950061215310833694878430181768733521892481272347186476641821 : Rat) / (7343292236328125 * 2 ^ 520)), ((39049354043624299334793942685861711667298975660821967256406949450173095898804973640809148294680074409677958094468873571305549836631611320196914376341477545483231328441176547 : Rat) / (7343292236328125 * 2 ^ 520))⟩
def q11EdgeS000G029082E0AtanValue : QI := ⟨((851716631641 : Rat) / 549755813888), ((425858315821 : Rat) / 274877906944)⟩
private theorem root158SharedFracBridge_6b230a001539d24c : q11EdgeS000G029082E0AtanSeries.lo = N3.frac (28455024346877687935155487675829720485043402709379222742480616636577183168761244281213256519449445874445400079866185529653416752265102525589056981019220074081) (((385 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G029082E0AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_4343850d8ec0d148 : q11EdgeS000G029082E0AtanSeries.hi = N3.frac (28455024348079561127070728387739463528394377948847057241919326056041841160165679521568387991949175141584977121325858046306891689720183543754394945828954218911) (((385 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G029082E0AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G029082E0AtanSeries_exact : atser q11EdgeS000G029082E0AtanRatio = q11EdgeS000G029082E0AtanSeries := by
  refine q11Atser082_exact q11EdgeS000G029082E0AtanRatio q11EdgeS000G029082E0AtanDown q11EdgeS000G029082E0AtanUp q11EdgeS000G029082E0AtanH0 q11EdgeS000G029082E0AtanP6 q11EdgeS000G029082E0AtanSeries
    q11EdgeS000G029082E0AtanDown_exact q11EdgeS000G029082E0AtanUp_exact q11EdgeS000G029082E0AtanH0_exact q11EdgeS000G029082E0AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G029082E0AtanDown = N3.frac (23679222723) (1099511627776) := rfl
  have hBridge5 : q11EdgeS000G029082E0AtanUp = N3.frac (5919805681) (274877906944) := rfl
  have hBridge6 : q11EdgeS000G029082E0AtanH0 = N3.frac (994012546138151468424280966972052961658215452802483928420225788325431896760580541963683162021694936017789781787861922985317) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_04e2d6c32d756371
  have hBridge7 : q11EdgeS000G029082E0AtanP6 = N3.frac (31074869207025609477353194315845737080873619079477809076259581489349202153814735443737812610321253454648756716777022558395121) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_bba845101aa5b61c
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (23679222723 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 23679222723 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS000G029082E0AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (23679222723 : Int) * (994012546138151468424280966972052961658215452802483928420225788325431896760580541963683162021694936017789781787861922985317 : Int) * (((385 * 2 ^ 440 : Nat) : Int) : Int) = (23537444469461602148328050878061048995656663109630311468690515979706155088562128859938101370916609347926478933148351612340394301758191 : Int) * 1099511627776 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS000G029082E0AtanDown * q11EdgeS000G029082E0AtanH0) = N3.frac (23537444469461602148328050878061048995656663109630311468690515979706155088562128859938101370916609347926478933148351612340394301758191) (((385 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (23679222723 : Int) * (31074869207025609477353194315845737080873619079477809076259581489349202153814735443737812610321253454648756716777022558395121 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (735828749041253803179065912740408816448106289598017279652821521849067810122530424651589900416634969133161090031605347889033343595534483 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS000G029082E0AtanDown * q11EdgeS000G029082E0AtanP6) = N3.frac (735828749041253803179065912740408816448106289598017279652821521849067810122530424651589900416634969133161090031605347889033343595534483) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (735828749041253803179065912740408816448106289598017279652821521849067810122530424651589900416634969133161090031605347889033343595534483 : Int) * 1 * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (56602211464711831013774300980031447419085099199847483050217040142235985394040801896276146185894997625627776156277334453002564891964191 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS000G029082E0AtanDown * q11EdgeS000G029082E0AtanP6) / (13 : Rat)) = N3.frac (56602211464711831013774300980031447419085099199847483050217040142235985394040801896276146185894997625627776156277334453002564891964191) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt30 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt31 : (((385 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : ((23537444469461602148328050878061048995656663109630311468690515979706155088562128859938101370916609347926478933148351612340394301758191 : Int) * ((1 * 2 ^ 520 : Nat) : Int) - (56602211464711831013774300980031447419085099199847483050217040142235985394040801896276146185894997625627776156277334453002564891964191 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((385 * 2 ^ 520 : Nat) : Int) : Int) = (28455024346877687935155487675829720485043402709379222742480616636577183168761244281213256519449445874445400079866185529653416752265102525589056981019220074081 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((1 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS000G029082E0AtanDown * q11EdgeS000G029082E0AtanH0) - ((q11EdgeS000G029082E0AtanDown * q11EdgeS000G029082E0AtanP6) / (13 : Rat))) = N3.frac (28455024346877687935155487675829720485043402709379222742480616636577183168761244281213256519449445874445400079866185529653416752265102525589056981019220074081) (((385 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt35 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt36 : (((385 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt37 : ((23537444469461602148328050878061048995656663109630311468690515979706155088562128859938101370916609347926478933148351612340394301758191 : Int) * ((1 * 2 ^ 520 : Nat) : Int) + (56602211464711831013774300980031447419085099199847483050217040142235985394040801896276146185894997625627776156277334453002564891964191 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((385 * 2 ^ 520 : Nat) : Int) : Int) = (28455024346877687935199071378657548594924008921133846956993312162961065730709911402122778228202857291905532712429324677825150139905436073117868955986032501151 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((1 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS000G029082E0AtanDown * q11EdgeS000G029082E0AtanH0) + ((q11EdgeS000G029082E0AtanDown * q11EdgeS000G029082E0AtanP6) / (13 : Rat))) = N3.frac (28455024346877687935199071378657548594924008921133846956993312162961065730709911402122778228202857291905532712429324677825150139905436073117868955986032501151) (((385 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((5919805681 : Int) * 1099511627776 - (23679222723 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS000G029082E0AtanUp - q11EdgeS000G029082E0AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((385 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((385 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt47 : ((28455024346877687935199071378657548594924008921133846956993312162961065730709911402122778228202857291905532712429324677825150139905436073117868955986032501151 : Int) * 1099511627776 + (1 : Int) * ((385 * 2 ^ 520 : Nat) : Int)) * (((385 * 2 ^ 520 : Nat) : Int) : Int) = (28455024348079561127070728387739463528394377948847057241919326056041841160165679521568387991949175141584977121325858046306891689720183543754394945828954218911 : Int) * ((385 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS000G029082E0AtanDown * q11EdgeS000G029082E0AtanH0) + ((q11EdgeS000G029082E0AtanDown * q11EdgeS000G029082E0AtanP6) / (13 : Rat))) + (q11EdgeS000G029082E0AtanUp - q11EdgeS000G029082E0AtanDown)) = N3.frac (28455024348079561127070728387739463528394377948847057241919326056041841160165679521568387991949175141584977121325858046306891689720183543754394945828954218911) (((385 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS000G029082E0AtanSeries.lo = N3.frac (28455024346877687935155487675829720485043402709379222742480616636577183168761244281213256519449445874445400079866185529653416752265102525589056981019220074081) (((385 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_6b230a001539d24c
  have hBridge52 : q11EdgeS000G029082E0AtanSeries.hi = N3.frac (28455024348079561127070728387739463528394377948847057241919326056041841160165679521568387991949175141584977121325858046306891689720183543754394945828954218911) (((385 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_4343850d8ec0d148
  have hInt53 : (((385 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt54 : (((385 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt55 : (28455024346877687935155487675829720485043402709379222742480616636577183168761244281213256519449445874445400079866185529653416752265102525589056981019220074081 : Int) * ((385 * 2 ^ 520 : Nat) : Int) = (28455024346877687935155487675829720485043402709379222742480616636577183168761244281213256519449445874445400079866185529653416752265102525589056981019220074081 : Int) * ((385 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS000G029082E0AtanDown * q11EdgeS000G029082E0AtanH0) - ((q11EdgeS000G029082E0AtanDown * q11EdgeS000G029082E0AtanP6) / (13 : Rat))) = q11EdgeS000G029082E0AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((385 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt58 : (((385 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt59 : (28455024348079561127070728387739463528394377948847057241919326056041841160165679521568387991949175141584977121325858046306891689720183543754394945828954218911 : Int) * ((385 * 2 ^ 520 : Nat) : Int) = (28455024348079561127070728387739463528394377948847057241919326056041841160165679521568387991949175141584977121325858046306891689720183543754394945828954218911 : Int) * ((385 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS000G029082E0AtanDown * q11EdgeS000G029082E0AtanH0) + ((q11EdgeS000G029082E0AtanDown * q11EdgeS000G029082E0AtanP6) / (13 : Rat))) + (q11EdgeS000G029082E0AtanUp - q11EdgeS000G029082E0AtanDown)) = q11EdgeS000G029082E0AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_774f56353fb054ff : q11EdgeS000G029082E0AtanShifted.lo = N3.frac (28455024346877687935155487675829720485043402709379222742480616636577183168761244281213256519449445874445400079866185529653416752265102525589056981019220074081) (((385 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G029082E0AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_b3efcafa9df84834 : q11EdgeS000G029082E0AtanShifted.hi = N3.frac (28455024348079561127070728387739463528394377948847057241919326056041841160165679521568387991949175141584977121325858046306891689720183543754394945828954218911) (((385 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G029082E0AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G029082E0AtanShifted_exact : atanS q11EdgeS000G029082E0AtanReduced = q11EdgeS000G029082E0AtanShifted := by
  refine q11AtanS082_exact q11EdgeS000G029082E0AtanReduced q11EdgeS000G029082E0AtanRatio q11EdgeS000G029082E0AtanIndex q11EdgeS000G029082E0AtanSeries q11EdgeS000G029082E0AtanShifted
    q11EdgeS000G029082E0AtanIndex_exact q11EdgeS000G029082E0AtanRatio_exact q11EdgeS000G029082E0AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G029082E0AtanSeries.lo = N3.frac (28455024346877687935155487675829720485043402709379222742480616636577183168761244281213256519449445874445400079866185529653416752265102525589056981019220074081) (((385 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_6b230a001539d24c
  have hBridge5 : q11EdgeS000G029082E0AtanSeries.hi = N3.frac (28455024348079561127070728387739463528394377948847057241919326056041841160165679521568387991949175141584977121325858046306891689720183543754394945828954218911) (((385 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_4343850d8ec0d148
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((385 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt8 : (((385 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt9 : ((0 : Int) * ((385 * 2 ^ 520 : Nat) : Int) + (28455024346877687935155487675829720485043402709379222742480616636577183168761244281213256519449445874445400079866185529653416752265102525589056981019220074081 : Int) * 1) * (((385 * 2 ^ 520 : Nat) : Int) : Int) = (28455024346877687935155487675829720485043402709379222742480616636577183168761244281213256519449445874445400079866185529653416752265102525589056981019220074081 : Int) * 1 * ((385 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS000G029082E0AtanSeries.lo) = N3.frac (28455024346877687935155487675829720485043402709379222742480616636577183168761244281213256519449445874445400079866185529653416752265102525589056981019220074081) (((385 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((385 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt13 : (((385 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : ((0 : Int) * ((385 * 2 ^ 520 : Nat) : Int) + (28455024348079561127070728387739463528394377948847057241919326056041841160165679521568387991949175141584977121325858046306891689720183543754394945828954218911 : Int) * 1) * (((385 * 2 ^ 520 : Nat) : Int) : Int) = (28455024348079561127070728387739463528394377948847057241919326056041841160165679521568387991949175141584977121325858046306891689720183543754394945828954218911 : Int) * 1 * ((385 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS000G029082E0AtanSeries.hi) = N3.frac (28455024348079561127070728387739463528394377948847057241919326056041841160165679521568387991949175141584977121325858046306891689720183543754394945828954218911) (((385 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS000G029082E0AtanShifted.lo = N3.frac (28455024346877687935155487675829720485043402709379222742480616636577183168761244281213256519449445874445400079866185529653416752265102525589056981019220074081) (((385 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_774f56353fb054ff
  have hBridge17 : q11EdgeS000G029082E0AtanShifted.hi = N3.frac (28455024348079561127070728387739463528394377948847057241919326056041841160165679521568387991949175141584977121325858046306891689720183543754394945828954218911) (((385 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b3efcafa9df84834
  have hInt18 : (((385 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt19 : (((385 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt20 : (28455024346877687935155487675829720485043402709379222742480616636577183168761244281213256519449445874445400079866185529653416752265102525589056981019220074081 : Int) * ((385 * 2 ^ 520 : Nat) : Int) = (28455024346877687935155487675829720485043402709379222742480616636577183168761244281213256519449445874445400079866185529653416752265102525589056981019220074081 : Int) * ((385 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS000G029082E0AtanSeries.lo) = q11EdgeS000G029082E0AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((385 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (((385 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt24 : (28455024348079561127070728387739463528394377948847057241919326056041841160165679521568387991949175141584977121325858046306891689720183543754394945828954218911 : Int) * ((385 * 2 ^ 520 : Nat) : Int) = (28455024348079561127070728387739463528394377948847057241919326056041841160165679521568387991949175141584977121325858046306891689720183543754394945828954218911 : Int) * ((385 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS000G029082E0AtanSeries.hi) = q11EdgeS000G029082E0AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS000G029082E0AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_69499df67a4fb271 : q11EdgeS000G029082E0AtanPositive.lo = N3.frac (39049354043601375422773781849455281329507131202078229549820864304301884094454185403813046595108083953720401547387950061215310833694878430181768733521892481272347186476641821) (((7343292236328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G029082E0AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_8d14212d205ae926 : q11EdgeS000G029082E0AtanPositive.hi = N3.frac (39049354043624299334793942685861711667298975660821967256406949450173095898804973640809148294680074409677958094468873571305549836631611320196914376341477545483231328441176547) (((7343292236328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G029082E0AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G029082E0AtanPositive_exact : atanP q11EdgeS000G029082E0AtanMagnitude = q11EdgeS000G029082E0AtanPositive := by
  refine q11AtanP082_exact q11EdgeS000G029082E0AtanMagnitude q11EdgeS000G029082E0AtanReduced q11EdgeS000G029082E0AtanShifted q11EdgeS000G029082E0AtanPositive
    q11EdgeS000G029082E0AtanReduced_exact q11EdgeS000G029082E0AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G029082E0AtanMagnitude = N3.frac (12031615397522864773009) (259114404550000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (259114404550000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 259114404549999999999 rfl
  have hInt7 : (1 : Int) * 259114404550000000000 < (12031615397522864773009 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11772500992972864773008 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS000G029082E0AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS000G029082E0AtanShifted.lo = N3.frac (28455024346877687935155487675829720485043402709379222742480616636577183168761244281213256519449445874445400079866185529653416752265102525589056981019220074081) (((385 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_774f56353fb054ff
  have hBridge24 : q11EdgeS000G029082E0AtanShifted.hi = N3.frac (28455024348079561127070728387739463528394377948847057241919326056041841160165679521568387991949175141584977121325858046306891689720183543754394945828954218911) (((385 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b3efcafa9df84834
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((385 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (((7343292236328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7343292236328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 7343292236328124)
  have hInt33 : ((157079632679489661923 : Int) * ((385 * 2 ^ 520 : Nat) : Int) - (28455024348079561127070728387739463528394377948847057241919326056041841160165679521568387991949175141584977121325858046306891689720183543754394945828954218911 : Int) * 100000000000000000000) * (((7343292236328125 * 2 ^ 520 : Nat) : Int) : Int) = (39049354043601375422773781849455281329507131202078229549820864304301884094454185403813046595108083953720401547387950061215310833694878430181768733521892481272347186476641821 : Int) * 100000000000000000000 * ((385 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G029082E0AtanShifted.hi) = N3.frac (39049354043601375422773781849455281329507131202078229549820864304301884094454185403813046595108083953720401547387950061215310833694878430181768733521892481272347186476641821) (((7343292236328125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((385 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt42 : (((7343292236328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7343292236328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 7343292236328124)
  have hInt43 : ((314159265358979323847 : Int) * ((385 * 2 ^ 520 : Nat) : Int) - (28455024346877687935155487675829720485043402709379222742480616636577183168761244281213256519449445874445400079866185529653416752265102525589056981019220074081 : Int) * 200000000000000000000) * (((7343292236328125 * 2 ^ 520 : Nat) : Int) : Int) = (39049354043624299334793942685861711667298975660821967256406949450173095898804973640809148294680074409677958094468873571305549836631611320196914376341477545483231328441176547 : Int) * 200000000000000000000 * ((385 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G029082E0AtanShifted.lo) = N3.frac (39049354043624299334793942685861711667298975660821967256406949450173095898804973640809148294680074409677958094468873571305549836631611320196914376341477545483231328441176547) (((7343292236328125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS000G029082E0AtanPositive.lo = N3.frac (39049354043601375422773781849455281329507131202078229549820864304301884094454185403813046595108083953720401547387950061215310833694878430181768733521892481272347186476641821) (((7343292236328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_69499df67a4fb271
  have hBridge46 : q11EdgeS000G029082E0AtanPositive.hi = N3.frac (39049354043624299334793942685861711667298975660821967256406949450173095898804973640809148294680074409677958094468873571305549836631611320196914376341477545483231328441176547) (((7343292236328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_8d14212d205ae926
  have hInt47 : (((7343292236328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7343292236328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 7343292236328124)
  have hInt48 : (((7343292236328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7343292236328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 7343292236328124)
  have hInt49 : (39049354043601375422773781849455281329507131202078229549820864304301884094454185403813046595108083953720401547387950061215310833694878430181768733521892481272347186476641821 : Int) * ((7343292236328125 * 2 ^ 520 : Nat) : Int) = (39049354043601375422773781849455281329507131202078229549820864304301884094454185403813046595108083953720401547387950061215310833694878430181768733521892481272347186476641821 : Int) * ((7343292236328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G029082E0AtanShifted.hi) = q11EdgeS000G029082E0AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((7343292236328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7343292236328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 7343292236328124)
  have hInt52 : (((7343292236328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7343292236328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 7343292236328124)
  have hInt53 : (39049354043624299334793942685861711667298975660821967256406949450173095898804973640809148294680074409677958094468873571305549836631611320196914376341477545483231328441176547 : Int) * ((7343292236328125 * 2 ^ 520 : Nat) : Int) = (39049354043624299334793942685861711667298975660821967256406949450173095898804973640809148294680074409677958094468873571305549836631611320196914376341477545483231328441176547 : Int) * ((7343292236328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G029082E0AtanShifted.lo) = q11EdgeS000G029082E0AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS000G029082E0AtanValue_exact : atanI q11EdgeS000G029082E0AtanArgument = q11EdgeS000G029082E0AtanValue := by
  refine q11AtanI082_exact q11EdgeS000G029082E0AtanArgument q11EdgeS000G029082E0AtanMagnitude q11EdgeS000G029082E0AtanPositive q11EdgeS000G029082E0AtanValue
    q11EdgeS000G029082E0AtanMagnitude_exact q11EdgeS000G029082E0AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G029082E0AtanArgument = N3.frac (12031615397522864773009) (259114404550000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (259114404550000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 259114404549999999999 rfl
  have hInt7 : (0 : Int) * 259114404550000000000 ≤ (12031615397522864773009 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 12031615397522864773009 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS000G029082E0AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G029082E0AtanPositive.lo = N3.frac (39049354043601375422773781849455281329507131202078229549820864304301884094454185403813046595108083953720401547387950061215310833694878430181768733521892481272347186476641821) (((7343292236328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_69499df67a4fb271
  have hBridge10 : q11EdgeS000G029082E0AtanPositive.hi = N3.frac (39049354043624299334793942685861711667298975660821967256406949450173095898804973640809148294680074409677958094468873571305549836631611320196914376341477545483231328441176547) (((7343292236328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_8d14212d205ae926
  have hInt11 : 0 < ((7343292236328125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 7343292236328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 7343292236328124)
  have hInt12 : (1703433263282 : Int) * ((7343292236328125 * 2 ^ 520 : Nat) : Int) ≤ (39049354043601375422773781849455281329507131202078229549820864304301884094454185403813046595108083953720401547387950061215310833694878430181768733521892481272347186476641821 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1631069625128852814821658998460974538984712539341853201028566507778371909785957895589538760958674524157134954442882547483445210761675205757029241305404179146262809826820096 rfl
  have hInt13 : (39049354043601375422773781849455281329507131202078229549820864304301884094454185403813046595108083953720401547387950061215310833694878430181768733521892481272347186476641821 : Int) * 1099511627776 < ((1703433263282 : Int)+1) * ((7343292236328125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 23574038055671439584279901667111538933083431215189745677992777026561858322530036177011640949950787485904692513339329999287527664641642320753600421132791020853737190173179903 rfl
  have hBridge14 : (rdn q11EdgeS000G029082E0AtanPositive.lo) = N3.frac (1703433263282) 1099511627776 := root129_rdn_cert (1703433263282 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((7343292236328125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 7343292236328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 7343292236328124)
  have hInt16 : ((1703433263284 : Int)-1) * ((7343292236328125 * 2 ^ 520 : Nat) : Int) < (39049354043624299334793942685861711667298975660821967256406949450173095898804973640809148294680074409677958094468873571305549836631611320196914376341477545483231328441176547 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1631069764609414182279961351948891357649290599665808930197719632839355045727008085827707776278648362607497263326916768562896579227920709522259822273912846716909856564969471 rfl
  have hInt17 : (39049354043624299334793942685861711667298975660821967256406949450173095898804973640809148294680074409677958094468873571305549836631611320196914376341477545483231328441176547 : Int) * 1099511627776 ≤ (1703433263284 : Int) * ((7343292236328125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 23574037916190878216821599313623622114418853154865789948823623901500875186588985986773471934630813647454330204455295778208076296175396816988369840164282353283090143435030528 rfl
  have hBridge18 : (rup q11EdgeS000G029082E0AtanPositive.hi) = N3.frac (1703433263284) 1099511627776 := root129_rup_cert (1703433263284 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS000G029082E0AtanValue.lo = N3.frac (851716631641) (549755813888) := rfl
  have hBridge20 : q11EdgeS000G029082E0AtanValue.hi = N3.frac (425858315821) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1703433263282 : Int) * 549755813888 = (851716631641 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS000G029082E0AtanPositive.lo) = q11EdgeS000G029082E0AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1703433263284 : Int) * 274877906944 = (425858315821 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS000G029082E0AtanPositive.hi) = q11EdgeS000G029082E0AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS000G029082E0 : EV := ⟨⟨((-234864992687 : Rat) / 1099511627776), ((-58716248107 : Rat) / 274877906944)⟩, ⟨((1930346041131 : Rat) / 2199023255552), ((1930346041345 : Rat) / 2199023255552)⟩, ⟨((851716631641 : Rat) / 549755813888), ((425858315821 : Rat) / 274877906944)⟩⟩
theorem q11EdgeS000G029082E0AtU_exact : edge q11EdgeS000G029082E0U q11EdgeS000G029082Y = q11EdgeS000G029082E0 := by
  refine q11Edge082_exact q11EdgeS000G029082E0U q11EdgeS000G029082Y q11EdgeS000G029082E0LogArgument q11EdgeS000G029082E0AtanArgument q11EdgeS000G029082E0LogValue q11EdgeS000G029082E0AtanValue q11EdgeS000G029082E0
    q11EdgeS000G029082E0LogArgument_exact q11EdgeS000G029082E0AtanArgument_exact q11EdgeS000G029082E0LogValue_exact q11EdgeS000G029082E0AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G029082E0U = N3.frac (12031615397522864773009) (5002560602377731205000) := rfl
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
  have hInt18 : (0 : Int) * 5002560602377731205000 ≤ (12031615397522864773009 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 12031615397522864773009 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS000G029082E0U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1000512120475546241 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1000512120475546240 rfl
  have hInt22 : (0 : Int) * 1000512120475546241 ≤ (51822880910000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 51822880910000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS000G029082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS000G029082E0LogValue.lo = N3.frac (1930346041131) (1099511627776) := rfl
  have hBridge25 : q11EdgeS000G029082E0LogValue.hi = N3.frac (1930346041345) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1930346041131 : Int) * (2199023255552 : Int) = (1930346041131 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G029082E0LogValue.lo) = N3.frac (1930346041131) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1930346041345 : Int) * (2199023255552 : Int) = (1930346041345 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G029082E0LogValue.hi) = N3.frac (1930346041345) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS000G029082E0AtanValue.lo = N3.frac (851716631641) (549755813888) := rfl
  have hBridge37 : q11EdgeS000G029082E0AtanValue.hi = N3.frac (425858315821) (274877906944) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1930346041131 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-268677214421 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G029082E0LogValue.lo) - (1 : Rat)) = N3.frac (-268677214421) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5002560602377731205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (11000747101936852666446679900160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (12031615397522864773009 : Int) * (-268677214421 : Int) * (11000747101936852666446679900160000 : Int) = (-3232620909991255890867926586362789 : Int) * 5002560602377731205000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS000G029082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G029082E0LogValue.lo) - (1 : Rat))) = N3.frac (-3232620909991255890867926586362789) (11000747101936852666446679900160000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1000512120475546241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (4297166836694083072830734336 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (51822880910000000 : Int) * (851716631641 : Int) * (4297166836694083072830734336 : Int) = (344831324770295944322734375 : Int) * 1000512120475546241 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS000G029082Y * q11EdgeS000G029082E0AtanValue.lo) = N3.frac (344831324770295944322734375) (4297166836694083072830734336) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (11000747101936852666446679900160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (4297166836694083072830734336 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (11000747101936852666446679900160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-3232620909991255890867926586362789 : Int) * 4297166836694083072830734336 + (344831324770295944322734375 : Int) * 11000747101936852666446679900160000) * (11000747101936852666446679900160000 : Int) = (-2349852718579298273401726586362789 : Int) * 11000747101936852666446679900160000 * 4297166836694083072830734336 := rfl
  have hBridge57 : ((q11EdgeS000G029082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G029082E0LogValue.lo) - (1 : Rat))) + (q11EdgeS000G029082Y * q11EdgeS000G029082E0AtanValue.lo)) = N3.frac (-2349852718579298273401726586362789) (11000747101936852666446679900160000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1930346041345 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-268677214207 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G029082E0LogValue.hi) - (1 : Rat)) = N3.frac (-268677214207) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5002560602377731205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (11000747101936852666446679900160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (12031615397522864773009 : Int) * (-268677214207 : Int) * (11000747101936852666446679900160000 : Int) = (-3232620907416490195798033524938863 : Int) * 5002560602377731205000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS000G029082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G029082E0LogValue.hi) - (1 : Rat))) = N3.frac (-3232620907416490195798033524938863) (11000747101936852666446679900160000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1000512120475546241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (2148583418347041536415367168 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (51822880910000000 : Int) * (425858315821 : Int) * (2148583418347041536415367168 : Int) = (172415662385350405289921875 : Int) * 1000512120475546241 * 274877906944 := rfl
  have hBridge72 : (q11EdgeS000G029082Y * q11EdgeS000G029082E0AtanValue.hi) = N3.frac (172415662385350405289921875) (2148583418347041536415367168) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (11000747101936852666446679900160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (2148583418347041536415367168 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (11000747101936852666446679900160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-3232620907416490195798033524938863 : Int) * 2148583418347041536415367168 + (172415662385350405289921875 : Int) * 11000747101936852666446679900160000) * (11000747101936852666446679900160000 : Int) = (-2349852716003496120713633524938863 : Int) * 11000747101936852666446679900160000 * 2148583418347041536415367168 := rfl
  have hBridge77 : ((q11EdgeS000G029082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G029082E0LogValue.hi) - (1 : Rat))) + (q11EdgeS000G029082Y * q11EdgeS000G029082E0AtanValue.hi)) = N3.frac (-2349852716003496120713633524938863) (11000747101936852666446679900160000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (11000747101936852666446679900160000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-234864992687 : Int) * 11000747101936852666446679900160000 ≤ (-2349852718579298273401726586362789 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8952262317037241285862313464692736 rfl
  have hInt80 : (-2349852718579298273401726586362789 : Int) * 1099511627776 < ((-234864992687 : Int)+1) * 11000747101936852666446679900160000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2048484784899611380584366435467263 rfl
  have hBridge81 : (rdn ((q11EdgeS000G029082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G029082E0LogValue.lo) - (1 : Rat))) + (q11EdgeS000G029082Y * q11EdgeS000G029082E0AtanValue.lo))) = N3.frac (-234864992687) 1099511627776 := root129_rdn_cert (-234864992687 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (11000747101936852666446679900160000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-234864992428 : Int)-1) * 11000747101936852666446679900160000 < (-2349852716003496120713633524938863 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2883927748339349322210927875981311 rfl
  have hInt84 : (-2349852716003496120713633524938863 : Int) * 1099511627776 ≤ (-234864992428 : Int) * 11000747101936852666446679900160000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8116819353597503344235752024178688 rfl
  have hBridge85 : (rup ((q11EdgeS000G029082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G029082E0LogValue.hi) - (1 : Rat))) + (q11EdgeS000G029082Y * q11EdgeS000G029082E0AtanValue.hi))) = N3.frac (-234864992428) 1099511627776 := root129_rup_cert (-234864992428 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS000G029082E0.g.lo = N3.frac (-234864992687) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-234864992687 : Int) * 1099511627776 = (-234864992687 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS000G029082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G029082E0LogValue.lo) - (1 : Rat))) + (q11EdgeS000G029082Y * q11EdgeS000G029082E0AtanValue.lo))) = q11EdgeS000G029082E0.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS000G029082E0.g.hi = N3.frac (-58716248107) (274877906944) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-234864992428 : Int) * 274877906944 = (-58716248107 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS000G029082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G029082E0LogValue.hi) - (1 : Rat))) + (q11EdgeS000G029082Y * q11EdgeS000G029082E0AtanValue.hi))) = q11EdgeS000G029082E0.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS000G029082E0.l.lo = N3.frac (1930346041131) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1930346041131 : Int) * 2199023255552 = (1930346041131 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G029082E0LogValue.lo) = q11EdgeS000G029082E0.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS000G029082E0.l.hi = N3.frac (1930346041345) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1930346041345 : Int) * 2199023255552 = (1930346041345 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G029082E0LogValue.hi) = q11EdgeS000G029082E0.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS000G029082E0.a.lo = N3.frac (851716631641) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (851716631641 : Int) * 549755813888 = (851716631641 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS000G029082E0AtanValue.lo = q11EdgeS000G029082E0.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS000G029082E0.a.hi = N3.frac (425858315821) (274877906944) := rfl
  have hInt112 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (425858315821 : Int) * 274877906944 = (425858315821 : Int) * 274877906944 := rfl
  have hBridge115 : q11EdgeS000G029082E0AtanValue.hi = q11EdgeS000G029082E0.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS000G029082E0_exact : edge (q11EdgeS000G029082X) q11EdgeS000G029082Y = q11EdgeS000G029082E0 := by
  rw [q11EdgeS000G029082E0U_exact]
  exact q11EdgeS000G029082E0AtU_exact

end Li2Lean.P0.Q11Data
end
