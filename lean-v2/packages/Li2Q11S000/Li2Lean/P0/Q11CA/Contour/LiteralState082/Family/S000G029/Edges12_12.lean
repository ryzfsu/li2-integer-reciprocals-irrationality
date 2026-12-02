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
def q11EdgeS000G029082F03U : Rat := ((29540577505844923990509 : Rat) / 5002560602377731205000)
def q11EdgeS000G029082F03LogArgument : Rat := ((872712859653476411341346394349827652722079081 : Rat) / 25025612580461848892700651683230752025000000)
def q11EdgeS000G029082F03AtanArgument : Rat := ((29540577505844923990509 : Rat) / 259114404550000000000)
theorem q11EdgeS000G029082F03U_exact : q11EdgeS000G029082X + frequencyEdge 3 = q11EdgeS000G029082F03U := by
  have hBridge1 : q11EdgeS000G029082X = N3.frac (12031615397522864773009) (5002560602377731205000) := rfl
  have hBridge2 : frequencyEdge 3 = N3.frac (7) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5002560602377731205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5002560602377731205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12031615397522864773009 : Int) * 2 + (7 : Int) * 5002560602377731205000) * (5002560602377731205000 : Int) = (29540577505844923990509 : Int) * 5002560602377731205000 * 2 := rfl
  have hBridge7 : (q11EdgeS000G029082X + frequencyEdge 3) = N3.frac (29540577505844923990509) (5002560602377731205000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS000G029082F03U = N3.frac (29540577505844923990509) (5002560602377731205000) := rfl
  have hInt9 : (5002560602377731205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5002560602377731205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (29540577505844923990509 : Int) * 5002560602377731205000 = (29540577505844923990509 : Int) * 5002560602377731205000 := rfl
  have hBridge12 : (q11EdgeS000G029082X + frequencyEdge 3) = q11EdgeS000G029082F03U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS000G029082F03LogArgument_exact : q11EdgeS000G029082F03U ^ 2 + q11EdgeS000G029082Y ^ 2 = q11EdgeS000G029082F03LogArgument := by
  have hBridge1 : q11EdgeS000G029082F03U = N3.frac (29540577505844923990509) (5002560602377731205000) := rfl
  have hInt2 : (5002560602377731205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5002560602377731205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (25025612580461848892700651683230752025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (29540577505844923990509 : Int) * (29540577505844923990509 : Int) * (25025612580461848892700651683230752025000000 : Int) = (872645719378831110280643894349827652722079081 : Int) * 5002560602377731205000 * 5002560602377731205000 := rfl
  have hBridge6 : (q11EdgeS000G029082F03U * q11EdgeS000G029082F03U) = N3.frac (872645719378831110280643894349827652722079081) (25025612580461848892700651683230752025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G029082F03U ^ 2) = (q11EdgeS000G029082F03U * q11EdgeS000G029082F03U) := pow_two q11EdgeS000G029082F03U
  have hBridge8 : (q11EdgeS000G029082F03U ^ 2) = N3.frac (872645719378831110280643894349827652722079081) (25025612580461848892700651683230752025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((872645719378831110280643894349827652722079081 : Int) * 1001024503218473955708026067329230081 + (2685610985812042428100000000000000 : Int) * 25025612580461848892700651683230752025000000) * (25025612580461848892700651683230752025000000 : Int) = (872712859653476411341346394349827652722079081 : Int) * 25025612580461848892700651683230752025000000 * 1001024503218473955708026067329230081 := rfl
  have hBridge21 : ((q11EdgeS000G029082F03U ^ 2) + (q11EdgeS000G029082Y ^ 2)) = N3.frac (872712859653476411341346394349827652722079081) (25025612580461848892700651683230752025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS000G029082F03LogArgument = N3.frac (872712859653476411341346394349827652722079081) (25025612580461848892700651683230752025000000) := rfl
  have hInt23 : (25025612580461848892700651683230752025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (25025612580461848892700651683230752025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (872712859653476411341346394349827652722079081 : Int) * 25025612580461848892700651683230752025000000 = (872712859653476411341346394349827652722079081 : Int) * 25025612580461848892700651683230752025000000 := rfl
  have hBridge26 : ((q11EdgeS000G029082F03U ^ 2) + (q11EdgeS000G029082Y ^ 2)) = q11EdgeS000G029082F03LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS000G029082F03AtanArgument_exact : q11EdgeS000G029082F03U / q11EdgeS000G029082Y = q11EdgeS000G029082F03AtanArgument := by
  have hBridge1 : q11EdgeS000G029082F03U = N3.frac (29540577505844923990509) (5002560602377731205000) := rfl
  have hBridge2 : q11EdgeS000G029082Y = N3.frac (51822880910000000) (1000512120475546241) := rfl
  have hInt3 : (5002560602377731205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1000512120475546241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (259114404550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (51822880910000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (29540577505844923990509 : Int) * 1000512120475546241 * (259114404550000000000 : Int) = (29540577505844923990509 : Int) * 5002560602377731205000 * (51822880910000000 : Int) := rfl
  have hBridge8 : (q11EdgeS000G029082F03U / q11EdgeS000G029082Y) = N3.frac (29540577505844923990509) (259114404550000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS000G029082F03AtanArgument = N3.frac (29540577505844923990509) (259114404550000000000) := rfl
  have hInt10 : (259114404550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (259114404550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (29540577505844923990509 : Int) * 259114404550000000000 = (29540577505844923990509 : Int) * 259114404550000000000 := rfl
  have hBridge13 : (q11EdgeS000G029082F03U / q11EdgeS000G029082Y) = q11EdgeS000G029082F03AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS000G029082F03LogK : Int := 5
def q11EdgeS000G029082F03LogDown : Rat := ((1198219841039 : Rat) / 1099511627776)
def q11EdgeS000G029082F03LogUp : Rat := ((74888740065 : Rat) / 68719476736)
def q11EdgeS000G029082F03LogY : Rat := ((98708213263 : Rat) / 2297731468815)
theorem q11EdgeS000G029082F03LogK_exact : logRed q11EdgeS000G029082F03LogArgument = q11EdgeS000G029082F03LogK := by
  have hBridge1 : q11EdgeS000G029082F03LogArgument = N3.frac (872712859653476411341346394349827652722079081) (25025612580461848892700651683230752025000000) := rfl
  have hInt2 : (25025612580461848892700651683230752025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-1175035363833257489663701592739008825584679 : Int) * 872712859653476411341346394349827652722079081 + (40976758082057712630738788604804074623932732 : Int) * 25025612580461848892700651683230752025000000 = 1 := rfl
  have hBridge4 : q11EdgeS000G029082F03LogArgument.num = (872712859653476411341346394349827652722079081 : Int) ∧ q11EdgeS000G029082F03LogArgument.den = (25025612580461848892700651683230752025000000 : Nat) := N3.canonical hInt2 (-1175035363833257489663701592739008825584679) (40976758082057712630738788604804074623932732) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 149 ≤ 872712859653476411341346394349827652722079081 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (872712859653476411341346394349827652722079081 : Nat) < 2 ^ (149 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 872712859653476411341346394349827652722079081 = 149 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 25025612580461848892700651683230752025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (25025612580461848892700651683230752025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 25025612580461848892700651683230752025000000 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt12 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt13 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge14 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (5 : Int) = (32 : Rat) := hBridge14
  have hBridge16 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge15.trans hBridge11
  have hInt17 : (25025612580461848892700651683230752025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (800819602574779164566420853863384064800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (872712859653476411341346394349827652722079081 : Int) * 1 * (800819602574779164566420853863384064800000000 : Int) = (872712859653476411341346394349827652722079081 : Int) * 25025612580461848892700651683230752025000000 * (32 : Int) := rfl
  have hBridge22 : (q11EdgeS000G029082F03LogArgument / pow2z (5 : Int)) = N3.frac (872712859653476411341346394349827652722079081) (800819602574779164566420853863384064800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (800819602574779164566420853863384064800000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 800819602574779164566420853863384064799999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (872712859653476411341346394349827652722079081 : Int) * 3 ≤ (4 : Int) * 800819602574779164566420853863384064800000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 585139831338687424241644232404053301033762757 rfl
  have hBridge42 : (q11EdgeS000G029082F03LogArgument / pow2z (5 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (800819602574779164566420853863384064800000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 800819602574779164566420853863384064799999999 rfl
  have hInt45 : (2 : Int) * 800819602574779164566420853863384064800000000 ≤ (872712859653476411341346394349827652722079081 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1016499373810870904891197475322714828566237243 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS000G029082F03LogArgument / pow2z (5 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (149 : Int) - 144 = 5 := rfl
  have he : (Nat.log2 q11EdgeS000G029082F03LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS000G029082F03LogArgument.den : Int) = 5 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 872712859653476411341346394349827652722079081 : Int) - (Nat.log2 25025612580461848892700651683230752025000000 : Int)) = 5
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS000G029082F03LogArgument (5) he hBridge42 hBridge46
theorem q11EdgeS000G029082F03LogDown_exact : rdn (q11EdgeS000G029082F03LogArgument / pow2z q11EdgeS000G029082F03LogK) = q11EdgeS000G029082F03LogDown := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G029082F03LogK = pow2z (5 : Int) := by simp only [q11EdgeS000G029082F03LogK]
  have hBridge8 : pow2z q11EdgeS000G029082F03LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G029082F03LogArgument = N3.frac (872712859653476411341346394349827652722079081) (25025612580461848892700651683230752025000000) := rfl
  have hInt10 : (25025612580461848892700651683230752025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (800819602574779164566420853863384064800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (872712859653476411341346394349827652722079081 : Int) * 1 * (800819602574779164566420853863384064800000000 : Int) = (872712859653476411341346394349827652722079081 : Int) * 25025612580461848892700651683230752025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS000G029082F03LogArgument / pow2z q11EdgeS000G029082F03LogK) = N3.frac (872712859653476411341346394349827652722079081) (800819602574779164566420853863384064800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (800819602574779164566420853863384064800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1198219841039 : Int) * 800819602574779164566420853863384064800000000 ≤ (872712859653476411341346394349827652722079081 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 574638653836704749688708482248732358108153856 rfl
  have hInt18 : (872712859653476411341346394349827652722079081 : Int) * 1099511627776 < ((1198219841039 : Int)+1) * 800819602574779164566420853863384064800000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 226180948738074414877712371614651706691846143 rfl
  have hBridge19 : (rdn (q11EdgeS000G029082F03LogArgument / pow2z q11EdgeS000G029082F03LogK)) = N3.frac (1198219841039) 1099511627776 := root129_rdn_cert (1198219841039 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G029082F03LogDown = N3.frac (1198219841039) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1198219841039 : Int) * 1099511627776 = (1198219841039 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS000G029082F03LogArgument / pow2z q11EdgeS000G029082F03LogK)) = q11EdgeS000G029082F03LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G029082F03LogUp_exact : rup (q11EdgeS000G029082F03LogArgument / pow2z q11EdgeS000G029082F03LogK) = q11EdgeS000G029082F03LogUp := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G029082F03LogK = pow2z (5 : Int) := by simp only [q11EdgeS000G029082F03LogK]
  have hBridge8 : pow2z q11EdgeS000G029082F03LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G029082F03LogArgument = N3.frac (872712859653476411341346394349827652722079081) (25025612580461848892700651683230752025000000) := rfl
  have hInt10 : (25025612580461848892700651683230752025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (800819602574779164566420853863384064800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (872712859653476411341346394349827652722079081 : Int) * 1 * (800819602574779164566420853863384064800000000 : Int) = (872712859653476411341346394349827652722079081 : Int) * 25025612580461848892700651683230752025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS000G029082F03LogArgument / pow2z q11EdgeS000G029082F03LogK) = N3.frac (872712859653476411341346394349827652722079081) (800819602574779164566420853863384064800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (800819602574779164566420853863384064800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1198219841040 : Int)-1) * 800819602574779164566420853863384064800000000 < (872712859653476411341346394349827652722079081 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 574638653836704749688708482248732358108153855 rfl
  have hInt18 : (872712859653476411341346394349827652722079081 : Int) * 1099511627776 ≤ (1198219841040 : Int) * 800819602574779164566420853863384064800000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 226180948738074414877712371614651706691846144 rfl
  have hBridge19 : (rup (q11EdgeS000G029082F03LogArgument / pow2z q11EdgeS000G029082F03LogK)) = N3.frac (1198219841040) 1099511627776 := root129_rup_cert (1198219841040 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G029082F03LogUp = N3.frac (74888740065) (68719476736) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1198219841040 : Int) * 68719476736 = (74888740065 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS000G029082F03LogArgument / pow2z q11EdgeS000G029082F03LogK)) = q11EdgeS000G029082F03LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G029082F03LogY_exact : logCoordinate q11EdgeS000G029082F03LogDown = q11EdgeS000G029082F03LogY := by
  have hBridge1 : q11EdgeS000G029082F03LogDown = N3.frac (1198219841039) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1198219841039 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (98708213263 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS000G029082F03LogDown - (1 : Rat)) = N3.frac (98708213263) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1198219841039 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2297731468815 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS000G029082F03LogDown + (1 : Rat)) = N3.frac (2297731468815) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2297731468815 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2297731468815 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (98708213263 : Int) * 1099511627776 * (2297731468815 : Int) = (98708213263 : Int) * 1099511627776 * (2297731468815 : Int) := rfl
  have hBridge19 : ((q11EdgeS000G029082F03LogDown - (1 : Rat)) / (q11EdgeS000G029082F03LogDown + (1 : Rat))) = N3.frac (98708213263) (2297731468815) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS000G029082F03LogDown = ((q11EdgeS000G029082F03LogDown - (1 : Rat)) / (q11EdgeS000G029082F03LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS000G029082F03LogDown = N3.frac (98708213263) (2297731468815) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS000G029082F03LogY = N3.frac (98708213263) (2297731468815) := rfl
  have hInt23 : (2297731468815 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2297731468815 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (98708213263 : Int) * 2297731468815 = (98708213263 : Int) * 2297731468815 := rfl
  have hBridge26 : logCoordinate q11EdgeS000G029082F03LogDown = q11EdgeS000G029082F03LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS000G029082F03LogH0 : Rat := ((28731489134739987507202213892505210510772085947898884576606053206292935986468855840312171170129849483268561875221163008587988 : Rat) / 28713806018567651880653581775546573877874118190396561533792190054736866311058487292023218893062927700003073225526786552734375)
def q11EdgeS000G029082F03LogH1 : Rat := ((1814897985793157125894894930246035662467386985993945052672621483214945988756835178462764749600886477 : Rat) / 5438663858477047345146047797604175798261341146520192537847554749874492005302544441867168169940234375)
def q11EdgeS000G029082F03LogH2 : Rat := ((206298751220939238323390401387566346580769000995301558394766634495646479008 : Rat) / 1030133885642929993131038327575050270169636515437873710799141423945119734375)
def q11EdgeS000G029082F03LogH3 : Rat := ((27913928042390975969893825041781126099190800431557 : Rat) / 195117008508585256589634080907199269556080249954375)
def q11EdgeS000G029082F03LogH4 : Rat := ((587504633665659348429404 : Rat) / 5279569902782737317504225)
def q11EdgeS000G029082F03LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G029082F03LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G029082F03LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G029082F03LogP1 : Rat := ((9743311365573889107169 : Rat) / 5279569902782737317504225)
def q11EdgeS000G029082F03LogP2 : Rat := ((94932116366521323745588190058697231967194561 : Rat) / 27873858358369322369947725843885609936582892850625)
def q11EdgeS000G029082F03LogP3 : Rat := ((924953168351910226668480315655440362615544509514430737110002907809 : Rat) / 147161983663275713304434046796435752881376645062553387257020203420731390625)
def q11EdgeS000G029082F03LogP4 : Rat := ((9012106717826745778917345853982854090857307907954264076555235268279827073386500827982721 : Rat) / 776951979782435335020863971086310828323048735217170362549650678553498857900363491695309738562890625)
def q11EdgeS000G029082F03LogP5 : Rat := ((87807761811566130126696491405838387854176154709711654718386649683860397357587232700465448744352248006049226849 : Rat) / 4101972288366807411521940253649510553982016884342365933398884293533838044436926756003316984723275385714724746503826650390625)
def q11EdgeS000G029082F03LogP6 : Rat := ((855538363644237182141058715056140314037213964934671328485018554228799187162795472898127951343175794751267264446754490192435353180481 : Rat) / 21656649435710227931174665898062353445685370265613262266823311360170157403433906310895796477386157898545500599344760218061737780834496807246337890625)
theorem q11EdgeS000G029082F03LogH6_exact : hsum (q11EdgeS000G029082F03LogY ^ 2) 6 0 = q11EdgeS000G029082F03LogH6 := by
  have hBridge1 : q11EdgeS000G029082F03LogY = N3.frac (98708213263) (2297731468815) := rfl
  have hInt2 : (2297731468815 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2297731468815 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5279569902782737317504225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (98708213263 : Int) * (98708213263 : Int) * (5279569902782737317504225 : Int) = (9743311365573889107169 : Int) * 2297731468815 * 2297731468815 := rfl
  have hBridge6 : (q11EdgeS000G029082F03LogY * q11EdgeS000G029082F03LogY) = N3.frac (9743311365573889107169) (5279569902782737317504225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G029082F03LogY ^ 2) = (q11EdgeS000G029082F03LogY * q11EdgeS000G029082F03LogY) := pow_two q11EdgeS000G029082F03LogY
  have hBridge8 : (q11EdgeS000G029082F03LogY ^ 2) = N3.frac (9743311365573889107169) (5279569902782737317504225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G029082F03LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS000G029082F03LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS000G029082F03LogH5_exact : hsum (q11EdgeS000G029082F03LogY ^ 2) 5 1 = q11EdgeS000G029082F03LogH5 := by
  have hBridge1 : q11EdgeS000G029082F03LogY = N3.frac (98708213263) (2297731468815) := rfl
  have hInt2 : (2297731468815 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2297731468815 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5279569902782737317504225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (98708213263 : Int) * (98708213263 : Int) * (5279569902782737317504225 : Int) = (9743311365573889107169 : Int) * 2297731468815 * 2297731468815 := rfl
  have hBridge6 : (q11EdgeS000G029082F03LogY * q11EdgeS000G029082F03LogY) = N3.frac (9743311365573889107169) (5279569902782737317504225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G029082F03LogY ^ 2) = (q11EdgeS000G029082F03LogY * q11EdgeS000G029082F03LogY) := pow_two q11EdgeS000G029082F03LogY
  have hBridge8 : (q11EdgeS000G029082F03LogY ^ 2) = N3.frac (9743311365573889107169) (5279569902782737317504225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G029082F03LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G029082F03LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (5279569902782737317504225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (9743311365573889107169 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 5279569902782737317504225 * 1 := rfl
  have hBridge23 : ((q11EdgeS000G029082F03LogY ^ 2) * q11EdgeS000G029082F03LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G029082F03LogY ^ 2) * q11EdgeS000G029082F03LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G029082F03LogY ^ 2) * q11EdgeS000G029082F03LogH6)) = q11EdgeS000G029082F03LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G029082F03LogY ^ 2) 5 0 q11EdgeS000G029082F03LogH6 q11EdgeS000G029082F03LogH5 q11EdgeS000G029082F03LogH6_exact hBridge32
theorem q11EdgeS000G029082F03LogH4_exact : hsum (q11EdgeS000G029082F03LogY ^ 2) 4 2 = q11EdgeS000G029082F03LogH4 := by
  have hBridge1 : q11EdgeS000G029082F03LogY = N3.frac (98708213263) (2297731468815) := rfl
  have hInt2 : (2297731468815 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2297731468815 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5279569902782737317504225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (98708213263 : Int) * (98708213263 : Int) * (5279569902782737317504225 : Int) = (9743311365573889107169 : Int) * 2297731468815 * 2297731468815 := rfl
  have hBridge6 : (q11EdgeS000G029082F03LogY * q11EdgeS000G029082F03LogY) = N3.frac (9743311365573889107169) (5279569902782737317504225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G029082F03LogY ^ 2) = (q11EdgeS000G029082F03LogY * q11EdgeS000G029082F03LogY) := pow_two q11EdgeS000G029082F03LogY
  have hBridge8 : (q11EdgeS000G029082F03LogY ^ 2) = N3.frac (9743311365573889107169) (5279569902782737317504225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G029082F03LogH4 = N3.frac (587504633665659348429404) (5279569902782737317504225) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G029082F03LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (5279569902782737317504225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (5279569902782737317504225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (9743311365573889107169 : Int) * (1 : Int) * (5279569902782737317504225 : Int) = (885755578688535373379 : Int) * 5279569902782737317504225 * 11 := rfl
  have hBridge23 : ((q11EdgeS000G029082F03LogY ^ 2) * q11EdgeS000G029082F03LogH5) = N3.frac (885755578688535373379) (5279569902782737317504225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (5279569902782737317504225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (5279569902782737317504225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 5279569902782737317504225 + (885755578688535373379 : Int) * 9) * (5279569902782737317504225 : Int) = (587504633665659348429404 : Int) * 9 * 5279569902782737317504225 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G029082F03LogY ^ 2) * q11EdgeS000G029082F03LogH5)) = N3.frac (587504633665659348429404) (5279569902782737317504225) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (5279569902782737317504225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (5279569902782737317504225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (587504633665659348429404 : Int) * 5279569902782737317504225 = (587504633665659348429404 : Int) * 5279569902782737317504225 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G029082F03LogY ^ 2) * q11EdgeS000G029082F03LogH5)) = q11EdgeS000G029082F03LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G029082F03LogY ^ 2) 4 1 q11EdgeS000G029082F03LogH5 q11EdgeS000G029082F03LogH4 q11EdgeS000G029082F03LogH5_exact hBridge32
theorem q11EdgeS000G029082F03LogH3_exact : hsum (q11EdgeS000G029082F03LogY ^ 2) 3 3 = q11EdgeS000G029082F03LogH3 := by
  have hBridge1 : q11EdgeS000G029082F03LogY = N3.frac (98708213263) (2297731468815) := rfl
  have hInt2 : (2297731468815 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2297731468815 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5279569902782737317504225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (98708213263 : Int) * (98708213263 : Int) * (5279569902782737317504225 : Int) = (9743311365573889107169 : Int) * 2297731468815 * 2297731468815 := rfl
  have hBridge6 : (q11EdgeS000G029082F03LogY * q11EdgeS000G029082F03LogY) = N3.frac (9743311365573889107169) (5279569902782737317504225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G029082F03LogY ^ 2) = (q11EdgeS000G029082F03LogY * q11EdgeS000G029082F03LogY) := pow_two q11EdgeS000G029082F03LogY
  have hBridge8 : (q11EdgeS000G029082F03LogY ^ 2) = N3.frac (9743311365573889107169) (5279569902782737317504225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G029082F03LogH3 = N3.frac (27913928042390975969893825041781126099190800431557) (195117008508585256589634080907199269556080249954375) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G029082F03LogH4 = N3.frac (587504633665659348429404) (5279569902782737317504225) := rfl
  have hInt19 : (5279569902782737317504225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (5279569902782737317504225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (27873858358369322369947725843885609936582892850625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (9743311365573889107169 : Int) * (587504633665659348429404 : Int) * (27873858358369322369947725843885609936582892850625 : Int) = (5724240574521942849442742556502308943986797276 : Int) * 5279569902782737317504225 * 5279569902782737317504225 := rfl
  have hBridge23 : ((q11EdgeS000G029082F03LogY ^ 2) * q11EdgeS000G029082F03LogH4) = N3.frac (5724240574521942849442742556502308943986797276) (27873858358369322369947725843885609936582892850625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (27873858358369322369947725843885609936582892850625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (195117008508585256589634080907199269556080249954375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 27873858358369322369947725843885609936582892850625 + (5724240574521942849442742556502308943986797276 : Int) * 7) * (195117008508585256589634080907199269556080249954375 : Int) = (27913928042390975969893825041781126099190800431557 : Int) * 7 * 27873858358369322369947725843885609936582892850625 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G029082F03LogY ^ 2) * q11EdgeS000G029082F03LogH4)) = N3.frac (27913928042390975969893825041781126099190800431557) (195117008508585256589634080907199269556080249954375) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (195117008508585256589634080907199269556080249954375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (195117008508585256589634080907199269556080249954375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (27913928042390975969893825041781126099190800431557 : Int) * 195117008508585256589634080907199269556080249954375 = (27913928042390975969893825041781126099190800431557 : Int) * 195117008508585256589634080907199269556080249954375 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G029082F03LogY ^ 2) * q11EdgeS000G029082F03LogH4)) = q11EdgeS000G029082F03LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G029082F03LogY ^ 2) 3 2 q11EdgeS000G029082F03LogH4 q11EdgeS000G029082F03LogH3 q11EdgeS000G029082F03LogH4_exact hBridge32
theorem q11EdgeS000G029082F03LogH2_exact : hsum (q11EdgeS000G029082F03LogY ^ 2) 2 4 = q11EdgeS000G029082F03LogH2 := by
  have hBridge1 : q11EdgeS000G029082F03LogY = N3.frac (98708213263) (2297731468815) := rfl
  have hInt2 : (2297731468815 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2297731468815 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5279569902782737317504225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (98708213263 : Int) * (98708213263 : Int) * (5279569902782737317504225 : Int) = (9743311365573889107169 : Int) * 2297731468815 * 2297731468815 := rfl
  have hBridge6 : (q11EdgeS000G029082F03LogY * q11EdgeS000G029082F03LogY) = N3.frac (9743311365573889107169) (5279569902782737317504225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G029082F03LogY ^ 2) = (q11EdgeS000G029082F03LogY * q11EdgeS000G029082F03LogY) := pow_two q11EdgeS000G029082F03LogY
  have hBridge8 : (q11EdgeS000G029082F03LogY ^ 2) = N3.frac (9743311365573889107169) (5279569902782737317504225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G029082F03LogH2 = N3.frac (206298751220939238323390401387566346580769000995301558394766634495646479008) (1030133885642929993131038327575050270169636515437873710799141423945119734375) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G029082F03LogH3 = N3.frac (27913928042390975969893825041781126099190800431557) (195117008508585256589634080907199269556080249954375) := rfl
  have hInt19 : (5279569902782737317504225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (195117008508585256589634080907199269556080249954375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1030133885642929993131038327575050270169636515437873710799141423945119734375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (9743311365573889107169 : Int) * (27913928042390975969893825041781126099190800431557 : Int) * (1030133885642929993131038327575050270169636515437873710799141423945119734375 : Int) = (271974092353239697182735872556292546841697907726816234938349706622532133 : Int) * 5279569902782737317504225 * 195117008508585256589634080907199269556080249954375 := rfl
  have hBridge23 : ((q11EdgeS000G029082F03LogY ^ 2) * q11EdgeS000G029082F03LogH3) = N3.frac (271974092353239697182735872556292546841697907726816234938349706622532133) (1030133885642929993131038327575050270169636515437873710799141423945119734375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1030133885642929993131038327575050270169636515437873710799141423945119734375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1030133885642929993131038327575050270169636515437873710799141423945119734375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1030133885642929993131038327575050270169636515437873710799141423945119734375 + (271974092353239697182735872556292546841697907726816234938349706622532133 : Int) * 5) * (1030133885642929993131038327575050270169636515437873710799141423945119734375 : Int) = (206298751220939238323390401387566346580769000995301558394766634495646479008 : Int) * 5 * 1030133885642929993131038327575050270169636515437873710799141423945119734375 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G029082F03LogY ^ 2) * q11EdgeS000G029082F03LogH3)) = N3.frac (206298751220939238323390401387566346580769000995301558394766634495646479008) (1030133885642929993131038327575050270169636515437873710799141423945119734375) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1030133885642929993131038327575050270169636515437873710799141423945119734375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1030133885642929993131038327575050270169636515437873710799141423945119734375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (206298751220939238323390401387566346580769000995301558394766634495646479008 : Int) * 1030133885642929993131038327575050270169636515437873710799141423945119734375 = (206298751220939238323390401387566346580769000995301558394766634495646479008 : Int) * 1030133885642929993131038327575050270169636515437873710799141423945119734375 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G029082F03LogY ^ 2) * q11EdgeS000G029082F03LogH3)) = q11EdgeS000G029082F03LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G029082F03LogY ^ 2) 2 3 q11EdgeS000G029082F03LogH3 q11EdgeS000G029082F03LogH2 q11EdgeS000G029082F03LogH3_exact hBridge32
theorem q11EdgeS000G029082F03LogH1_exact : hsum (q11EdgeS000G029082F03LogY ^ 2) 1 5 = q11EdgeS000G029082F03LogH1 := by
  have hBridge1 : q11EdgeS000G029082F03LogY = N3.frac (98708213263) (2297731468815) := rfl
  have hInt2 : (2297731468815 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2297731468815 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5279569902782737317504225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (98708213263 : Int) * (98708213263 : Int) * (5279569902782737317504225 : Int) = (9743311365573889107169 : Int) * 2297731468815 * 2297731468815 := rfl
  have hBridge6 : (q11EdgeS000G029082F03LogY * q11EdgeS000G029082F03LogY) = N3.frac (9743311365573889107169) (5279569902782737317504225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G029082F03LogY ^ 2) = (q11EdgeS000G029082F03LogY * q11EdgeS000G029082F03LogY) := pow_two q11EdgeS000G029082F03LogY
  have hBridge8 : (q11EdgeS000G029082F03LogY ^ 2) = N3.frac (9743311365573889107169) (5279569902782737317504225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G029082F03LogH1 = N3.frac (1814897985793157125894894930246035662467386985993945052672621483214945988756835178462764749600886477) (5438663858477047345146047797604175798261341146520192537847554749874492005302544441867168169940234375) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G029082F03LogH2 = N3.frac (206298751220939238323390401387566346580769000995301558394766634495646479008) (1030133885642929993131038327575050270169636515437873710799141423945119734375) := rfl
  have hInt19 : (5279569902782737317504225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1030133885642929993131038327575050270169636515437873710799141423945119734375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (5438663858477047345146047797604175798261341146520192537847554749874492005302544441867168169940234375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (9743311365573889107169 : Int) * (206298751220939238323390401387566346580769000995301558394766634495646479008 : Int) * (5438663858477047345146047797604175798261341146520192537847554749874492005302544441867168169940234375 : Int) = (2010032967474677512878997711310396380273270487214206723436566590115320322653697840375359620808352 : Int) * 5279569902782737317504225 * 1030133885642929993131038327575050270169636515437873710799141423945119734375 := rfl
  have hBridge23 : ((q11EdgeS000G029082F03LogY ^ 2) * q11EdgeS000G029082F03LogH2) = N3.frac (2010032967474677512878997711310396380273270487214206723436566590115320322653697840375359620808352) (5438663858477047345146047797604175798261341146520192537847554749874492005302544441867168169940234375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (5438663858477047345146047797604175798261341146520192537847554749874492005302544441867168169940234375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (5438663858477047345146047797604175798261341146520192537847554749874492005302544441867168169940234375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 5438663858477047345146047797604175798261341146520192537847554749874492005302544441867168169940234375 + (2010032967474677512878997711310396380273270487214206723436566590115320322653697840375359620808352 : Int) * 3) * (5438663858477047345146047797604175798261341146520192537847554749874492005302544441867168169940234375 : Int) = (1814897985793157125894894930246035662467386985993945052672621483214945988756835178462764749600886477 : Int) * 3 * 5438663858477047345146047797604175798261341146520192537847554749874492005302544441867168169940234375 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G029082F03LogY ^ 2) * q11EdgeS000G029082F03LogH2)) = N3.frac (1814897985793157125894894930246035662467386985993945052672621483214945988756835178462764749600886477) (5438663858477047345146047797604175798261341146520192537847554749874492005302544441867168169940234375) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (5438663858477047345146047797604175798261341146520192537847554749874492005302544441867168169940234375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (5438663858477047345146047797604175798261341146520192537847554749874492005302544441867168169940234375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1814897985793157125894894930246035662467386985993945052672621483214945988756835178462764749600886477 : Int) * 5438663858477047345146047797604175798261341146520192537847554749874492005302544441867168169940234375 = (1814897985793157125894894930246035662467386985993945052672621483214945988756835178462764749600886477 : Int) * 5438663858477047345146047797604175798261341146520192537847554749874492005302544441867168169940234375 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G029082F03LogY ^ 2) * q11EdgeS000G029082F03LogH2)) = q11EdgeS000G029082F03LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G029082F03LogY ^ 2) 1 4 q11EdgeS000G029082F03LogH2 q11EdgeS000G029082F03LogH1 q11EdgeS000G029082F03LogH2_exact hBridge32
theorem q11EdgeS000G029082F03LogH0_exact : hsum (q11EdgeS000G029082F03LogY ^ 2) 0 6 = q11EdgeS000G029082F03LogH0 := by
  have hBridge1 : q11EdgeS000G029082F03LogY = N3.frac (98708213263) (2297731468815) := rfl
  have hInt2 : (2297731468815 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2297731468815 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5279569902782737317504225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (98708213263 : Int) * (98708213263 : Int) * (5279569902782737317504225 : Int) = (9743311365573889107169 : Int) * 2297731468815 * 2297731468815 := rfl
  have hBridge6 : (q11EdgeS000G029082F03LogY * q11EdgeS000G029082F03LogY) = N3.frac (9743311365573889107169) (5279569902782737317504225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G029082F03LogY ^ 2) = (q11EdgeS000G029082F03LogY * q11EdgeS000G029082F03LogY) := pow_two q11EdgeS000G029082F03LogY
  have hBridge8 : (q11EdgeS000G029082F03LogY ^ 2) = N3.frac (9743311365573889107169) (5279569902782737317504225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G029082F03LogH0 = N3.frac (28731489134739987507202213892505210510772085947898884576606053206292935986468855840312171170129849483268561875221163008587988) (28713806018567651880653581775546573877874118190396561533792190054736866311058487292023218893062927700003073225526786552734375) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G029082F03LogH1 = N3.frac (1814897985793157125894894930246035662467386985993945052672621483214945988756835178462764749600886477) (5438663858477047345146047797604175798261341146520192537847554749874492005302544441867168169940234375) := rfl
  have hInt19 : (5279569902782737317504225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (5438663858477047345146047797604175798261341146520192537847554749874492005302544441867168169940234375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (28713806018567651880653581775546573877874118190396561533792190054736866311058487292023218893062927700003073225526786552734375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (9743311365573889107169 : Int) * (1814897985793157125894894930246035662467386985993945052672621483214945988756835178462764749600886477 : Int) * (28713806018567651880653581775546573877874118190396561533792190054736866311058487292023218893062927700003073225526786552734375 : Int) = (17683116172335626548632116958636632897967757502323042813863151556069675410368548288952277066921783265488649694376455853613 : Int) * 5279569902782737317504225 * 5438663858477047345146047797604175798261341146520192537847554749874492005302544441867168169940234375 := rfl
  have hBridge23 : ((q11EdgeS000G029082F03LogY ^ 2) * q11EdgeS000G029082F03LogH1) = N3.frac (17683116172335626548632116958636632897967757502323042813863151556069675410368548288952277066921783265488649694376455853613) (28713806018567651880653581775546573877874118190396561533792190054736866311058487292023218893062927700003073225526786552734375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (28713806018567651880653581775546573877874118190396561533792190054736866311058487292023218893062927700003073225526786552734375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (28713806018567651880653581775546573877874118190396561533792190054736866311058487292023218893062927700003073225526786552734375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 28713806018567651880653581775546573877874118190396561533792190054736866311058487292023218893062927700003073225526786552734375 + (17683116172335626548632116958636632897967757502323042813863151556069675410368548288952277066921783265488649694376455853613 : Int) * 1) * (28713806018567651880653581775546573877874118190396561533792190054736866311058487292023218893062927700003073225526786552734375 : Int) = (28731489134739987507202213892505210510772085947898884576606053206292935986468855840312171170129849483268561875221163008587988 : Int) * 1 * 28713806018567651880653581775546573877874118190396561533792190054736866311058487292023218893062927700003073225526786552734375 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G029082F03LogY ^ 2) * q11EdgeS000G029082F03LogH1)) = N3.frac (28731489134739987507202213892505210510772085947898884576606053206292935986468855840312171170129849483268561875221163008587988) (28713806018567651880653581775546573877874118190396561533792190054736866311058487292023218893062927700003073225526786552734375) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (28713806018567651880653581775546573877874118190396561533792190054736866311058487292023218893062927700003073225526786552734375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (28713806018567651880653581775546573877874118190396561533792190054736866311058487292023218893062927700003073225526786552734375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (28731489134739987507202213892505210510772085947898884576606053206292935986468855840312171170129849483268561875221163008587988 : Int) * 28713806018567651880653581775546573877874118190396561533792190054736866311058487292023218893062927700003073225526786552734375 = (28731489134739987507202213892505210510772085947898884576606053206292935986468855840312171170129849483268561875221163008587988 : Int) * 28713806018567651880653581775546573877874118190396561533792190054736866311058487292023218893062927700003073225526786552734375 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G029082F03LogY ^ 2) * q11EdgeS000G029082F03LogH1)) = q11EdgeS000G029082F03LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G029082F03LogY ^ 2) 0 5 q11EdgeS000G029082F03LogH1 q11EdgeS000G029082F03LogH0 q11EdgeS000G029082F03LogH1_exact hBridge32
theorem q11EdgeS000G029082F03LogP0_exact : (q11EdgeS000G029082F03LogY ^ 2) ^ (0 : Nat) = q11EdgeS000G029082F03LogP0 := by
  have hBridge1 : q11EdgeS000G029082F03LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G029082F03LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS000G029082F03LogP1_exact : (q11EdgeS000G029082F03LogY ^ 2) ^ (1 : Nat) = q11EdgeS000G029082F03LogP1 := by
  have hBridge1 : q11EdgeS000G029082F03LogP1 = N3.frac (9743311365573889107169) (5279569902782737317504225) := rfl
  have hBridge2 : q11EdgeS000G029082F03LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G029082F03LogY = N3.frac (98708213263) (2297731468815) := rfl
  have hInt4 : (2297731468815 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2297731468815 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5279569902782737317504225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (98708213263 : Int) * (98708213263 : Int) * (5279569902782737317504225 : Int) = (9743311365573889107169 : Int) * 2297731468815 * 2297731468815 := rfl
  have hBridge8 : (q11EdgeS000G029082F03LogY * q11EdgeS000G029082F03LogY) = N3.frac (9743311365573889107169) (5279569902782737317504225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G029082F03LogY ^ 2) = (q11EdgeS000G029082F03LogY * q11EdgeS000G029082F03LogY) := pow_two q11EdgeS000G029082F03LogY
  have hBridge10 : (q11EdgeS000G029082F03LogY ^ 2) = N3.frac (9743311365573889107169) (5279569902782737317504225) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5279569902782737317504225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5279569902782737317504225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (9743311365573889107169 : Int) * (5279569902782737317504225 : Int) = (9743311365573889107169 : Int) * 1 * 5279569902782737317504225 := rfl
  have hBridge15 : (q11EdgeS000G029082F03LogP0 * (q11EdgeS000G029082F03LogY ^ 2)) = N3.frac (9743311365573889107169) (5279569902782737317504225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5279569902782737317504225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5279569902782737317504225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (9743311365573889107169 : Int) * 5279569902782737317504225 = (9743311365573889107169 : Int) * 5279569902782737317504225 := rfl
  have hBridge19 : (q11EdgeS000G029082F03LogP0 * (q11EdgeS000G029082F03LogY ^ 2)) = q11EdgeS000G029082F03LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G029082F03LogY ^ 2) 0 q11EdgeS000G029082F03LogP0 q11EdgeS000G029082F03LogP1 q11EdgeS000G029082F03LogP0_exact hBridge19
theorem q11EdgeS000G029082F03LogP2_exact : (q11EdgeS000G029082F03LogY ^ 2) ^ (2 : Nat) = q11EdgeS000G029082F03LogP2 := by
  have hBridge1 : q11EdgeS000G029082F03LogP2 = N3.frac (94932116366521323745588190058697231967194561) (27873858358369322369947725843885609936582892850625) := rfl
  have hBridge2 : q11EdgeS000G029082F03LogP1 = N3.frac (9743311365573889107169) (5279569902782737317504225) := rfl
  have hBridge3 : q11EdgeS000G029082F03LogY = N3.frac (98708213263) (2297731468815) := rfl
  have hInt4 : (2297731468815 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2297731468815 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5279569902782737317504225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (98708213263 : Int) * (98708213263 : Int) * (5279569902782737317504225 : Int) = (9743311365573889107169 : Int) * 2297731468815 * 2297731468815 := rfl
  have hBridge8 : (q11EdgeS000G029082F03LogY * q11EdgeS000G029082F03LogY) = N3.frac (9743311365573889107169) (5279569902782737317504225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G029082F03LogY ^ 2) = (q11EdgeS000G029082F03LogY * q11EdgeS000G029082F03LogY) := pow_two q11EdgeS000G029082F03LogY
  have hBridge10 : (q11EdgeS000G029082F03LogY ^ 2) = N3.frac (9743311365573889107169) (5279569902782737317504225) := hBridge9.trans hBridge8
  have hInt11 : (5279569902782737317504225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5279569902782737317504225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (27873858358369322369947725843885609936582892850625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9743311365573889107169 : Int) * (9743311365573889107169 : Int) * (27873858358369322369947725843885609936582892850625 : Int) = (94932116366521323745588190058697231967194561 : Int) * 5279569902782737317504225 * 5279569902782737317504225 := rfl
  have hBridge15 : (q11EdgeS000G029082F03LogP1 * (q11EdgeS000G029082F03LogY ^ 2)) = N3.frac (94932116366521323745588190058697231967194561) (27873858358369322369947725843885609936582892850625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (27873858358369322369947725843885609936582892850625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (27873858358369322369947725843885609936582892850625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (94932116366521323745588190058697231967194561 : Int) * 27873858358369322369947725843885609936582892850625 = (94932116366521323745588190058697231967194561 : Int) * 27873858358369322369947725843885609936582892850625 := rfl
  have hBridge19 : (q11EdgeS000G029082F03LogP1 * (q11EdgeS000G029082F03LogY ^ 2)) = q11EdgeS000G029082F03LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G029082F03LogY ^ 2) 1 q11EdgeS000G029082F03LogP1 q11EdgeS000G029082F03LogP2 q11EdgeS000G029082F03LogP1_exact hBridge19
theorem q11EdgeS000G029082F03LogP3_exact : (q11EdgeS000G029082F03LogY ^ 2) ^ (3 : Nat) = q11EdgeS000G029082F03LogP3 := by
  have hBridge1 : q11EdgeS000G029082F03LogP3 = N3.frac (924953168351910226668480315655440362615544509514430737110002907809) (147161983663275713304434046796435752881376645062553387257020203420731390625) := rfl
  have hBridge2 : q11EdgeS000G029082F03LogP2 = N3.frac (94932116366521323745588190058697231967194561) (27873858358369322369947725843885609936582892850625) := rfl
  have hBridge3 : q11EdgeS000G029082F03LogY = N3.frac (98708213263) (2297731468815) := rfl
  have hInt4 : (2297731468815 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2297731468815 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5279569902782737317504225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (98708213263 : Int) * (98708213263 : Int) * (5279569902782737317504225 : Int) = (9743311365573889107169 : Int) * 2297731468815 * 2297731468815 := rfl
  have hBridge8 : (q11EdgeS000G029082F03LogY * q11EdgeS000G029082F03LogY) = N3.frac (9743311365573889107169) (5279569902782737317504225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G029082F03LogY ^ 2) = (q11EdgeS000G029082F03LogY * q11EdgeS000G029082F03LogY) := pow_two q11EdgeS000G029082F03LogY
  have hBridge10 : (q11EdgeS000G029082F03LogY ^ 2) = N3.frac (9743311365573889107169) (5279569902782737317504225) := hBridge9.trans hBridge8
  have hInt11 : (27873858358369322369947725843885609936582892850625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5279569902782737317504225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (147161983663275713304434046796435752881376645062553387257020203420731390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (94932116366521323745588190058697231967194561 : Int) * (9743311365573889107169 : Int) * (147161983663275713304434046796435752881376645062553387257020203420731390625 : Int) = (924953168351910226668480315655440362615544509514430737110002907809 : Int) * 27873858358369322369947725843885609936582892850625 * 5279569902782737317504225 := rfl
  have hBridge15 : (q11EdgeS000G029082F03LogP2 * (q11EdgeS000G029082F03LogY ^ 2)) = N3.frac (924953168351910226668480315655440362615544509514430737110002907809) (147161983663275713304434046796435752881376645062553387257020203420731390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (147161983663275713304434046796435752881376645062553387257020203420731390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (147161983663275713304434046796435752881376645062553387257020203420731390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (924953168351910226668480315655440362615544509514430737110002907809 : Int) * 147161983663275713304434046796435752881376645062553387257020203420731390625 = (924953168351910226668480315655440362615544509514430737110002907809 : Int) * 147161983663275713304434046796435752881376645062553387257020203420731390625 := rfl
  have hBridge19 : (q11EdgeS000G029082F03LogP2 * (q11EdgeS000G029082F03LogY ^ 2)) = q11EdgeS000G029082F03LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G029082F03LogY ^ 2) 2 q11EdgeS000G029082F03LogP2 q11EdgeS000G029082F03LogP3 q11EdgeS000G029082F03LogP2_exact hBridge19
theorem q11EdgeS000G029082F03LogP4_exact : (q11EdgeS000G029082F03LogY ^ 2) ^ (4 : Nat) = q11EdgeS000G029082F03LogP4 := by
  have hBridge1 : q11EdgeS000G029082F03LogP4 = N3.frac (9012106717826745778917345853982854090857307907954264076555235268279827073386500827982721) (776951979782435335020863971086310828323048735217170362549650678553498857900363491695309738562890625) := rfl
  have hBridge2 : q11EdgeS000G029082F03LogP3 = N3.frac (924953168351910226668480315655440362615544509514430737110002907809) (147161983663275713304434046796435752881376645062553387257020203420731390625) := rfl
  have hBridge3 : q11EdgeS000G029082F03LogY = N3.frac (98708213263) (2297731468815) := rfl
  have hInt4 : (2297731468815 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2297731468815 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5279569902782737317504225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (98708213263 : Int) * (98708213263 : Int) * (5279569902782737317504225 : Int) = (9743311365573889107169 : Int) * 2297731468815 * 2297731468815 := rfl
  have hBridge8 : (q11EdgeS000G029082F03LogY * q11EdgeS000G029082F03LogY) = N3.frac (9743311365573889107169) (5279569902782737317504225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G029082F03LogY ^ 2) = (q11EdgeS000G029082F03LogY * q11EdgeS000G029082F03LogY) := pow_two q11EdgeS000G029082F03LogY
  have hBridge10 : (q11EdgeS000G029082F03LogY ^ 2) = N3.frac (9743311365573889107169) (5279569902782737317504225) := hBridge9.trans hBridge8
  have hInt11 : (147161983663275713304434046796435752881376645062553387257020203420731390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5279569902782737317504225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (776951979782435335020863971086310828323048735217170362549650678553498857900363491695309738562890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (924953168351910226668480315655440362615544509514430737110002907809 : Int) * (9743311365573889107169 : Int) * (776951979782435335020863971086310828323048735217170362549650678553498857900363491695309738562890625 : Int) = (9012106717826745778917345853982854090857307907954264076555235268279827073386500827982721 : Int) * 147161983663275713304434046796435752881376645062553387257020203420731390625 * 5279569902782737317504225 := rfl
  have hBridge15 : (q11EdgeS000G029082F03LogP3 * (q11EdgeS000G029082F03LogY ^ 2)) = N3.frac (9012106717826745778917345853982854090857307907954264076555235268279827073386500827982721) (776951979782435335020863971086310828323048735217170362549650678553498857900363491695309738562890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (776951979782435335020863971086310828323048735217170362549650678553498857900363491695309738562890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (776951979782435335020863971086310828323048735217170362549650678553498857900363491695309738562890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (9012106717826745778917345853982854090857307907954264076555235268279827073386500827982721 : Int) * 776951979782435335020863971086310828323048735217170362549650678553498857900363491695309738562890625 = (9012106717826745778917345853982854090857307907954264076555235268279827073386500827982721 : Int) * 776951979782435335020863971086310828323048735217170362549650678553498857900363491695309738562890625 := rfl
  have hBridge19 : (q11EdgeS000G029082F03LogP3 * (q11EdgeS000G029082F03LogY ^ 2)) = q11EdgeS000G029082F03LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G029082F03LogY ^ 2) 3 q11EdgeS000G029082F03LogP3 q11EdgeS000G029082F03LogP4 q11EdgeS000G029082F03LogP3_exact hBridge19
theorem q11EdgeS000G029082F03LogP5_exact : (q11EdgeS000G029082F03LogY ^ 2) ^ (5 : Nat) = q11EdgeS000G029082F03LogP5 := by
  have hBridge1 : q11EdgeS000G029082F03LogP5 = N3.frac (87807761811566130126696491405838387854176154709711654718386649683860397357587232700465448744352248006049226849) (4101972288366807411521940253649510553982016884342365933398884293533838044436926756003316984723275385714724746503826650390625) := rfl
  have hBridge2 : q11EdgeS000G029082F03LogP4 = N3.frac (9012106717826745778917345853982854090857307907954264076555235268279827073386500827982721) (776951979782435335020863971086310828323048735217170362549650678553498857900363491695309738562890625) := rfl
  have hBridge3 : q11EdgeS000G029082F03LogY = N3.frac (98708213263) (2297731468815) := rfl
  have hInt4 : (2297731468815 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2297731468815 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5279569902782737317504225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (98708213263 : Int) * (98708213263 : Int) * (5279569902782737317504225 : Int) = (9743311365573889107169 : Int) * 2297731468815 * 2297731468815 := rfl
  have hBridge8 : (q11EdgeS000G029082F03LogY * q11EdgeS000G029082F03LogY) = N3.frac (9743311365573889107169) (5279569902782737317504225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G029082F03LogY ^ 2) = (q11EdgeS000G029082F03LogY * q11EdgeS000G029082F03LogY) := pow_two q11EdgeS000G029082F03LogY
  have hBridge10 : (q11EdgeS000G029082F03LogY ^ 2) = N3.frac (9743311365573889107169) (5279569902782737317504225) := hBridge9.trans hBridge8
  have hInt11 : (776951979782435335020863971086310828323048735217170362549650678553498857900363491695309738562890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5279569902782737317504225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4101972288366807411521940253649510553982016884342365933398884293533838044436926756003316984723275385714724746503826650390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9012106717826745778917345853982854090857307907954264076555235268279827073386500827982721 : Int) * (9743311365573889107169 : Int) * (4101972288366807411521940253649510553982016884342365933398884293533838044436926756003316984723275385714724746503826650390625 : Int) = (87807761811566130126696491405838387854176154709711654718386649683860397357587232700465448744352248006049226849 : Int) * 776951979782435335020863971086310828323048735217170362549650678553498857900363491695309738562890625 * 5279569902782737317504225 := rfl
  have hBridge15 : (q11EdgeS000G029082F03LogP4 * (q11EdgeS000G029082F03LogY ^ 2)) = N3.frac (87807761811566130126696491405838387854176154709711654718386649683860397357587232700465448744352248006049226849) (4101972288366807411521940253649510553982016884342365933398884293533838044436926756003316984723275385714724746503826650390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4101972288366807411521940253649510553982016884342365933398884293533838044436926756003316984723275385714724746503826650390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4101972288366807411521940253649510553982016884342365933398884293533838044436926756003316984723275385714724746503826650390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (87807761811566130126696491405838387854176154709711654718386649683860397357587232700465448744352248006049226849 : Int) * 4101972288366807411521940253649510553982016884342365933398884293533838044436926756003316984723275385714724746503826650390625 = (87807761811566130126696491405838387854176154709711654718386649683860397357587232700465448744352248006049226849 : Int) * 4101972288366807411521940253649510553982016884342365933398884293533838044436926756003316984723275385714724746503826650390625 := rfl
  have hBridge19 : (q11EdgeS000G029082F03LogP4 * (q11EdgeS000G029082F03LogY ^ 2)) = q11EdgeS000G029082F03LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G029082F03LogY ^ 2) 4 q11EdgeS000G029082F03LogP4 q11EdgeS000G029082F03LogP5 q11EdgeS000G029082F03LogP4_exact hBridge19
theorem q11EdgeS000G029082F03LogP6_exact : (q11EdgeS000G029082F03LogY ^ 2) ^ (6 : Nat) = q11EdgeS000G029082F03LogP6 := by
  have hBridge1 : q11EdgeS000G029082F03LogP6 = N3.frac (855538363644237182141058715056140314037213964934671328485018554228799187162795472898127951343175794751267264446754490192435353180481) (21656649435710227931174665898062353445685370265613262266823311360170157403433906310895796477386157898545500599344760218061737780834496807246337890625) := rfl
  have hBridge2 : q11EdgeS000G029082F03LogP5 = N3.frac (87807761811566130126696491405838387854176154709711654718386649683860397357587232700465448744352248006049226849) (4101972288366807411521940253649510553982016884342365933398884293533838044436926756003316984723275385714724746503826650390625) := rfl
  have hBridge3 : q11EdgeS000G029082F03LogY = N3.frac (98708213263) (2297731468815) := rfl
  have hInt4 : (2297731468815 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2297731468815 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5279569902782737317504225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (98708213263 : Int) * (98708213263 : Int) * (5279569902782737317504225 : Int) = (9743311365573889107169 : Int) * 2297731468815 * 2297731468815 := rfl
  have hBridge8 : (q11EdgeS000G029082F03LogY * q11EdgeS000G029082F03LogY) = N3.frac (9743311365573889107169) (5279569902782737317504225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G029082F03LogY ^ 2) = (q11EdgeS000G029082F03LogY * q11EdgeS000G029082F03LogY) := pow_two q11EdgeS000G029082F03LogY
  have hBridge10 : (q11EdgeS000G029082F03LogY ^ 2) = N3.frac (9743311365573889107169) (5279569902782737317504225) := hBridge9.trans hBridge8
  have hInt11 : (4101972288366807411521940253649510553982016884342365933398884293533838044436926756003316984723275385714724746503826650390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5279569902782737317504225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (21656649435710227931174665898062353445685370265613262266823311360170157403433906310895796477386157898545500599344760218061737780834496807246337890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (87807761811566130126696491405838387854176154709711654718386649683860397357587232700465448744352248006049226849 : Int) * (9743311365573889107169 : Int) * (21656649435710227931174665898062353445685370265613262266823311360170157403433906310895796477386157898545500599344760218061737780834496807246337890625 : Int) = (855538363644237182141058715056140314037213964934671328485018554228799187162795472898127951343175794751267264446754490192435353180481 : Int) * 4101972288366807411521940253649510553982016884342365933398884293533838044436926756003316984723275385714724746503826650390625 * 5279569902782737317504225 := rfl
  have hBridge15 : (q11EdgeS000G029082F03LogP5 * (q11EdgeS000G029082F03LogY ^ 2)) = N3.frac (855538363644237182141058715056140314037213964934671328485018554228799187162795472898127951343175794751267264446754490192435353180481) (21656649435710227931174665898062353445685370265613262266823311360170157403433906310895796477386157898545500599344760218061737780834496807246337890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (21656649435710227931174665898062353445685370265613262266823311360170157403433906310895796477386157898545500599344760218061737780834496807246337890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (21656649435710227931174665898062353445685370265613262266823311360170157403433906310895796477386157898545500599344760218061737780834496807246337890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (855538363644237182141058715056140314037213964934671328485018554228799187162795472898127951343175794751267264446754490192435353180481 : Int) * 21656649435710227931174665898062353445685370265613262266823311360170157403433906310895796477386157898545500599344760218061737780834496807246337890625 = (855538363644237182141058715056140314037213964934671328485018554228799187162795472898127951343175794751267264446754490192435353180481 : Int) * 21656649435710227931174665898062353445685370265613262266823311360170157403433906310895796477386157898545500599344760218061737780834496807246337890625 := rfl
  have hBridge19 : (q11EdgeS000G029082F03LogP5 * (q11EdgeS000G029082F03LogY ^ 2)) = q11EdgeS000G029082F03LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G029082F03LogY ^ 2) 5 q11EdgeS000G029082F03LogP5 q11EdgeS000G029082F03LogP6 q11EdgeS000G029082F03LogP5_exact hBridge19
def q11EdgeS000G029082F03LogPositive : QI := ⟨((1952571454773 : Rat) / 549755813888), ((976285727387 : Rat) / 274877906944)⟩
theorem q11EdgeS000G029082F03LogPositive_exact : logPos q11EdgeS000G029082F03LogArgument q11EdgeS000G029082F03LogK = q11EdgeS000G029082F03LogPositive := by
  refine q11LogPos082_exact q11EdgeS000G029082F03LogArgument q11EdgeS000G029082F03LogK q11EdgeS000G029082F03LogDown q11EdgeS000G029082F03LogUp q11EdgeS000G029082F03LogY q11EdgeS000G029082F03LogH0 q11EdgeS000G029082F03LogP6 q11EdgeS000G029082F03LogPositive
    q11EdgeS000G029082F03LogDown_exact q11EdgeS000G029082F03LogUp_exact q11EdgeS000G029082F03LogY_exact q11EdgeS000G029082F03LogH0_exact q11EdgeS000G029082F03LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G029082F03LogDown = N3.frac (1198219841039) (1099511627776) := rfl
  have hBridge5 : q11EdgeS000G029082F03LogUp = N3.frac (74888740065) (68719476736) := rfl
  have hBridge6 : q11EdgeS000G029082F03LogY = N3.frac (98708213263) (2297731468815) := rfl
  have hBridge7 : q11EdgeS000G029082F03LogH0 = N3.frac (28731489134739987507202213892505210510772085947898884576606053206292935986468855840312171170129849483268561875221163008587988) (28713806018567651880653581775546573877874118190396561533792190054736866311058487292023218893062927700003073225526786552734375) := rfl
  have hBridge8 : q11EdgeS000G029082F03LogP6 = N3.frac (855538363644237182141058715056140314037213964934671328485018554228799187162795472898127951343175794751267264446754490192435353180481) (21656649435710227931174665898062353445685370265613262266823311360170157403433906310895796477386157898545500599344760218061737780834496807246337890625) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1198219841039 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1198219841038 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS000G029082F03LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (2297731468815 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2297731468814 rfl
  have hInt15 : (0 : Int) * 2297731468815 ≤ (98708213263 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 98708213263 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS000G029082F03LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2297731468815 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (28713806018567651880653581775546573877874118190396561533792190054736866311058487292023218893062927700003073225526786552734375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (65976615678312437918179751535317344845848608019292801160365858111446175077238708682872522580241739278352211122503663017941345923291015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (98708213263 : Int) * (28731489134739987507202213892505210510772085947898884576606053206292935986468855840312171170129849483268561875221163008587988 : Int) * (65976615678312437918179751535317344845848608019292801160365858111446175077238708682872522580241739278352211122503663017941345923291015625 : Int) = (2836033956875482028914871877367145676436000218532568605547451760623488059002775104593136864355737438196563555882641753542589820004084844 : Int) * 2297731468815 * 28713806018567651880653581775546573877874118190396561533792190054736866311058487292023218893062927700003073225526786552734375 := rfl
  have hBridge21 : (q11EdgeS000G029082F03LogY * q11EdgeS000G029082F03LogH0) = N3.frac (2836033956875482028914871877367145676436000218532568605547451760623488059002775104593136864355737438196563555882641753542589820004084844) (65976615678312437918179751535317344845848608019292801160365858111446175077238708682872522580241739278352211122503663017941345923291015625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (65976615678312437918179751535317344845848608019292801160365858111446175077238708682872522580241739278352211122503663017941345923291015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (65976615678312437918179751535317344845848608019292801160365858111446175077238708682872522580241739278352211122503663017941345923291015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (2836033956875482028914871877367145676436000218532568605547451760623488059002775104593136864355737438196563555882641753542589820004084844 : Int) * (65976615678312437918179751535317344845848608019292801160365858111446175077238708682872522580241739278352211122503663017941345923291015625 : Int) = (5672067913750964057829743754734291352872000437065137211094903521246976118005550209186273728711474876393127111765283507085179640008169688 : Int) * 1 * 65976615678312437918179751535317344845848608019292801160365858111446175077238708682872522580241739278352211122503663017941345923291015625 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS000G029082F03LogY * q11EdgeS000G029082F03LogH0)) = N3.frac (5672067913750964057829743754734291352872000437065137211094903521246976118005550209186273728711474876393127111765283507085179640008169688) (65976615678312437918179751535317344845848608019292801160365858111446175077238708682872522580241739278352211122503663017941345923291015625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2297731468815 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (21656649435710227931174665898062353445685370265613262266823311360170157403433906310895796477386157898545500599344760218061737780834496807246337890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (49761164917526002937016403802271702445210322144764687795091743655685851258921936072507696478393799520174466844241898722420976443508226905335555896955570068359375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (98708213263 : Int) * (855538363644237182141058715056140314037213964934671328485018554228799187162795472898127951343175794751267264446754490192435353180481 : Int) * (49761164917526002937016403802271702445210322144764687795091743655685851258921936072507696478393799520174466844241898722420976443508226905335555896955570068359375 : Int) = (84448663253273409635733798594366247135637108569133341354910738151328240662866267438079350494643483648007605178520859926117750751079643876919503 : Int) * 2297731468815 * 21656649435710227931174665898062353445685370265613262266823311360170157403433906310895796477386157898545500599344760218061737780834496807246337890625 := rfl
  have hBridge31 : (q11EdgeS000G029082F03LogY * q11EdgeS000G029082F03LogP6) = N3.frac (84448663253273409635733798594366247135637108569133341354910738151328240662866267438079350494643483648007605178520859926117750751079643876919503) (49761164917526002937016403802271702445210322144764687795091743655685851258921936072507696478393799520174466844241898722420976443508226905335555896955570068359375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2297731468815 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2297731468815 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (5279569902782737317504225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (98708213263 : Int) * (98708213263 : Int) * (5279569902782737317504225 : Int) = (9743311365573889107169 : Int) * 2297731468815 * 2297731468815 := rfl
  have hBridge36 : (q11EdgeS000G029082F03LogY * q11EdgeS000G029082F03LogY) = N3.frac (9743311365573889107169) (5279569902782737317504225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS000G029082F03LogY ^ 2) = (q11EdgeS000G029082F03LogY * q11EdgeS000G029082F03LogY) := pow_two q11EdgeS000G029082F03LogY
  have hBridge38 : (q11EdgeS000G029082F03LogY ^ 2) = N3.frac (9743311365573889107169) (5279569902782737317504225) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (5279569902782737317504225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (5279569902782737317504225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 5279569902782737317504225 - (9743311365573889107169 : Int) * 1) * (5279569902782737317504225 : Int) = (5269826591417163428397056 : Int) * 1 * 5279569902782737317504225 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS000G029082F03LogY ^ 2)) = N3.frac (5269826591417163428397056) (5279569902782737317504225) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (49761164917526002937016403802271702445210322144764687795091743655685851258921936072507696478393799520174466844241898722420976443508226905335555896955570068359375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (5279569902782737317504225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (49669331959040202648237158561477355930410259509966335019320199191103002349819534923215948962359201139788187741239411497285626624495213166223872648806400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (5269826591417163428397056 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (84448663253273409635733798594366247135637108569133341354910738151328240662866267438079350494643483648007605178520859926117750751079643876919503 : Int) * 5279569902782737317504225 * (49669331959040202648237158561477355930410259509966335019320199191103002349819534923215948962359201139788187741239411497285626624495213166223872648806400000000000 : Int) = (84448663253273409635733798594366247135637108569133341354910738151328240662866267438079350494643483648007605178520859926117750751079643876919503 : Int) * 49761164917526002937016403802271702445210322144764687795091743655685851258921936072507696478393799520174466844241898722420976443508226905335555896955570068359375 * (5269826591417163428397056 : Int) := rfl
  have hBridge49 : ((q11EdgeS000G029082F03LogY * q11EdgeS000G029082F03LogP6) / ((1 : Rat) - (q11EdgeS000G029082F03LogY ^ 2))) = N3.frac (84448663253273409635733798594366247135637108569133341354910738151328240662866267438079350494643483648007605178520859926117750751079643876919503) (49669331959040202648237158561477355930410259509966335019320199191103002349819534923215948962359201139788187741239411497285626624495213166223872648806400000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (49669331959040202648237158561477355930410259509966335019320199191103002349819534923215948962359201139788187741239411497285626624495213166223872648806400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (24834665979520101324118579280738677965205129754983167509660099595551501174909767461607974481179600569894093870619705748642813312247606583111936324403200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (84448663253273409635733798594366247135637108569133341354910738151328240662866267438079350494643483648007605178520859926117750751079643876919503 : Int) * (24834665979520101324118579280738677965205129754983167509660099595551501174909767461607974481179600569894093870619705748642813312247606583111936324403200000000000 : Int) = (84448663253273409635733798594366247135637108569133341354910738151328240662866267438079350494643483648007605178520859926117750751079643876919503 : Int) * 1 * 49669331959040202648237158561477355930410259509966335019320199191103002349819534923215948962359201139788187741239411497285626624495213166223872648806400000000000 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS000G029082F03LogY * q11EdgeS000G029082F03LogP6) / ((1 : Rat) - (q11EdgeS000G029082F03LogY ^ 2)))) = N3.frac (84448663253273409635733798594366247135637108569133341354910738151328240662866267438079350494643483648007605178520859926117750751079643876919503) (24834665979520101324118579280738677965205129754983167509660099595551501174909767461607974481179600569894093870619705748642813312247606583111936324403200000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge60 : (q11EdgeS000G029082F03LogK : Rat) = (5 : Rat) := by simp only [q11EdgeS000G029082F03LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS000G029082F03LogK : Rat) = N3.frac (5) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (5 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS000G029082F03LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((74888740065 : Int) * 1099511627776 - (1198219841039 : Int) * 68719476736) * (1099511627776 : Int) = (1 : Int) * 68719476736 * 1099511627776 := rfl
  have hBridge70 : (q11EdgeS000G029082F03LogUp - q11EdgeS000G029082F03LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1198219841039 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1198219841039 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 1099511627776 * (1198219841039 : Int) = (1 : Int) * 1099511627776 * (1198219841039 : Int) := rfl
  have hBridge76 : ((q11EdgeS000G029082F03LogUp - q11EdgeS000G029082F03LogDown) / q11EdgeS000G029082F03LogDown) = N3.frac (1) (1198219841039) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (65976615678312437918179751535317344845848608019292801160365858111446175077238708682872522580241739278352211122503663017941345923291015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (24834665979520101324118579280738677965205129754983167509660099595551501174909767461607974481179600569894093870619705748642813312247606583111936324403200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (57947553952213569756276684988390248585478636094960724189206899056286836074789457410418607122752401329752885698112646746833231061911082027261184756940800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((5672067913750964057829743754734291352872000437065137211094903521246976118005550209186273728711474876393127111765283507085179640008169688 : Int) * 24834665979520101324118579280738677965205129754983167509660099595551501174909767461607974481179600569894093870619705748642813312247606583111936324403200000000000 - (84448663253273409635733798594366247135637108569133341354910738151328240662866267438079350494643483648007605178520859926117750751079643876919503 : Int) * 65976615678312437918179751535317344845848608019292801160365858111446175077238708682872522580241739278352211122503663017941345923291015625) * (57947553952213569756276684988390248585478636094960724189206899056286836074789457410418607122752401329752885698112646746833231061911082027261184756940800000000000 : Int) = (4981802386701483843092741490969760790110874457946107051686919789465018993833070943985605947573630186734719747035707575714939724555235558037481699179973335127581 : Int) * 65976615678312437918179751535317344845848608019292801160365858111446175077238708682872522580241739278352211122503663017941345923291015625 * 24834665979520101324118579280738677965205129754983167509660099595551501174909767461607974481179600569894093870619705748642813312247606583111936324403200000000000 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS000G029082F03LogY * q11EdgeS000G029082F03LogH0)) - ((2 : Rat) * ((q11EdgeS000G029082F03LogY * q11EdgeS000G029082F03LogP6) / ((1 : Rat) - (q11EdgeS000G029082F03LogY ^ 2))))) = N3.frac (4981802386701483843092741490969760790110874457946107051686919789465018993833070943985605947573630186734719747035707575714939724555235558037481699179973335127581) (57947553952213569756276684988390248585478636094960724189206899056286836074789457410418607122752401329752885698112646746833231061911082027261184756940800000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (5 : Int) * (693147180559945309417 : Int) * (200000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS000G029082F03LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (57947553952213569756276684988390248585478636094960724189206899056286836074789457410418607122752401329752885698112646746833231061911082027261184756940800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (113178816312917128430227900367949704268512961122970164432044724719310226708573159004723842036625783847173604879126263177408654417795082084494501478400000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((4981802386701483843092741490969760790110874457946107051686919789465018993833070943985605947573630186734719747035707575714939724555235558037481699179973335127581 : Int) * 200000000000000000000 + (693147180559945309417 : Int) * 57947553952213569756276684988390248585478636094960724189206899056286836074789457410418607122752401329752885698112646746833231061911082027261184756940800000000000) * (113178816312917128430227900367949704268512961122970164432044724719310226708573159004723842036625783847173604879126263177408654417795082084494501478400000000000000000000 : Int) = (401977969918578597955522933075092259357743137187488682168748630623932998428054818472273650576023997872433205382661091410399765833393272084100839713520774821960316351089 : Int) * 57947553952213569756276684988390248585478636094960724189206899056286836074789457410418607122752401329752885698112646746833231061911082027261184756940800000000000 * 200000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS000G029082F03LogY * q11EdgeS000G029082F03LogH0)) - ((2 : Rat) * ((q11EdgeS000G029082F03LogY * q11EdgeS000G029082F03LogP6) / ((1 : Rat) - (q11EdgeS000G029082F03LogY ^ 2))))) + ((q11EdgeS000G029082F03LogK : Rat) * L2.lo)) = N3.frac (401977969918578597955522933075092259357743137187488682168748630623932998428054818472273650576023997872433205382661091410399765833393272084100839713520774821960316351089) (113178816312917128430227900367949704268512961122970164432044724719310226708573159004723842036625783847173604879126263177408654417795082084494501478400000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (65976615678312437918179751535317344845848608019292801160365858111446175077238708682872522580241739278352211122503663017941345923291015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (24834665979520101324118579280738677965205129754983167509660099595551501174909767461607974481179600569894093870619705748642813312247606583111936324403200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (34768532371328141853766010993034149151287181656976434513524139433772101644873674446251164273651440797851731418867588048099938637146649216356710854164480000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((5672067913750964057829743754734291352872000437065137211094903521246976118005550209186273728711474876393127111765283507085179640008169688 : Int) * 24834665979520101324118579280738677965205129754983167509660099595551501174909767461607974481179600569894093870619705748642813312247606583111936324403200000000000 + (84448663253273409635733798594366247135637108569133341354910738151328240662866267438079350494643483648007605178520859926117750751079643876919503 : Int) * 65976615678312437918179751535317344845848608019292801160365858111446175077238708682872522580241739278352211122503663017941345923291015625) * (34768532371328141853766010993034149151287181656976434513524139433772101644873674446251164273651440797851731418867588048099938637146649216356710854164480000000000 : Int) = (2989081432020890542311902003747403454121160738993156210796055867252367190049909390110437424569726938663013233223178759850258334591549127952191122530986856451157 : Int) * 65976615678312437918179751535317344845848608019292801160365858111446175077238708682872522580241739278352211122503663017941345923291015625 * 24834665979520101324118579280738677965205129754983167509660099595551501174909767461607974481179600569894093870619705748642813312247606583111936324403200000000000 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS000G029082F03LogY * q11EdgeS000G029082F03LogH0)) + ((2 : Rat) * ((q11EdgeS000G029082F03LogY * q11EdgeS000G029082F03LogP6) / ((1 : Rat) - (q11EdgeS000G029082F03LogY ^ 2))))) = N3.frac (2989081432020890542311902003747403454121160738993156210796055867252367190049909390110437424569726938663013233223178759850258334591549127952191122530986856451157) (34768532371328141853766010993034149151287181656976434513524139433772101644873674446251164273651440797851731418867588048099938637146649216356710854164480000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (34768532371328141853766010993034149151287181656976434513524139433772101644873674446251164273651440797851731418867588048099938637146649216356710854164480000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1198219841039 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (34768532371328141853766010993034149151287181656976434513524139433772101644873674446251164273651440797851731418867588048099938637146649216356710854164480000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((2989081432020890542311902003747403454121160738993156210796055867252367190049909390110437424569726938663013233223178759850258334591549127952191122530986856451157 : Int) * 1198219841039 + (1 : Int) * 34768532371328141853766010993034149151287181656976434513524139433772101644873674446251164273651440797851731418867588048099938637146649216356710854164480000000000) * (34768532371328141853766010993034149151287181656976434513524139433772101644873674446251164273651440797851731418867588048099938637146649216356710854164480000000000 : Int) = (2989081432049907364751747152145853359446584742586830341515798425258844216557033884981070950614215511572495197354986133934399460459300832731635125019306856451157 : Int) * 34768532371328141853766010993034149151287181656976434513524139433772101644873674446251164273651440797851731418867588048099938637146649216356710854164480000000000 * 1198219841039 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS000G029082F03LogY * q11EdgeS000G029082F03LogH0)) + ((2 : Rat) * ((q11EdgeS000G029082F03LogY * q11EdgeS000G029082F03LogP6) / ((1 : Rat) - (q11EdgeS000G029082F03LogY ^ 2))))) + ((q11EdgeS000G029082F03LogUp - q11EdgeS000G029082F03LogDown) / q11EdgeS000G029082F03LogDown)) = N3.frac (2989081432049907364751747152145853359446584742586830341515798425258844216557033884981070950614215511572495197354986133934399460459300832731635125019306856451157) (34768532371328141853766010993034149151287181656976434513524139433772101644873674446251164273651440797851731418867588048099938637146649216356710854164480000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (5 : Int) * (693147180559945309418 : Int) * (100000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS000G029082F03LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (34768532371328141853766010993034149151287181656976434513524139433772101644873674446251164273651440797851731418867588048099938637146649216356710854164480000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (339536448938751385290683701103849112805538883368910493296134174157930680125719477014171526109877351541520814637378789532225963253385246253483504435200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((2989081432049907364751747152145853359446584742586830341515798425258844216557033884981070950614215511572495197354986133934399460459300832731635125019306856451157 : Int) * 100000000000000000000 + (346573590279972654709 : Int) * 34768532371328141853766010993034149151287181656976434513524139433772101644873674446251164273651440797851731418867588048099938637146649216356710854164480000000000) * (339536448938751385290683701103849112805538883368910493296134174157930680125719477014171526109877351541520814637378789532225963253385246253483504435200000000000000000000 : Int) = (1205933909756019163584048730078993942083472479167781836118160759643915352635969260258213216281728299982171873672415098376655296355848736546732653893463262956666026731693 : Int) * 34768532371328141853766010993034149151287181656976434513524139433772101644873674446251164273651440797851731418867588048099938637146649216356710854164480000000000 * 100000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS000G029082F03LogY * q11EdgeS000G029082F03LogH0)) + ((2 : Rat) * ((q11EdgeS000G029082F03LogY * q11EdgeS000G029082F03LogP6) / ((1 : Rat) - (q11EdgeS000G029082F03LogY ^ 2))))) + ((q11EdgeS000G029082F03LogUp - q11EdgeS000G029082F03LogDown) / q11EdgeS000G029082F03LogDown)) + ((q11EdgeS000G029082F03LogK : Rat) * L2.hi)) = N3.frac (1205933909756019163584048730078993942083472479167781836118160759643915352635969260258213216281728299982171873672415098376655296355848736546732653893463262956666026731693) (339536448938751385290683701103849112805538883368910493296134174157930680125719477014171526109877351541520814637378789532225963253385246253483504435200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (113178816312917128430227900367949704268512961122970164432044724719310226708573159004723842036625783847173604879126263177408654417795082084494501478400000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (3905142909546 : Int) * 113178816312917128430227900367949704268512961122970164432044724719310226708573159004723842036625783847173604879126263177408654417795082084494501478400000000000000000000 ≤ (401977969918578597955522933075092259357743137187488682168748630623932998428054818472273650576023997872433205382661091410399765833393272084100839713520774821960316351089 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 70833521473347295930887234078764444140868009432733885923766705880737505902041019413470109403773681878504556261222696614352277303818126743918167679944022461775100248064 rfl
  have hInt114 : (401977969918578597955522933075092259357743137187488682168748630623932998428054818472273650576023997872433205382661091410399765833393272084100839713520774821960316351089 : Int) * 1099511627776 < ((3905142909546 : Int)+1) * 113178816312917128430227900367949704268512961122970164432044724719310226708573159004723842036625783847173604879126263177408654417795082084494501478400000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 42345294839569832499340666289185260127644951690236278508278018838572720806532139591253732632852101968669048617903566563056377113976955340576333798455977538224899751935 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS000G029082F03LogY * q11EdgeS000G029082F03LogH0)) - ((2 : Rat) * ((q11EdgeS000G029082F03LogY * q11EdgeS000G029082F03LogP6) / ((1 : Rat) - (q11EdgeS000G029082F03LogY ^ 2))))) + ((q11EdgeS000G029082F03LogK : Rat) * L2.lo))) = N3.frac (3905142909546) 1099511627776 := root129_rdn_cert (3905142909546 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (339536448938751385290683701103849112805538883368910493296134174157930680125719477014171526109877351541520814637378789532225963253385246253483504435200000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((3905142909548 : Int)-1) * 339536448938751385290683701103849112805538883368910493296134174157930680125719477014171526109877351541520814637378789532225963253385246253483504435200000000000000000000 < (1205933909756019163584048730078993942083472479167781836118160759643915352635969260258213216281728299982171873672415098376655296355848736546732653893463262956666026731693 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 184532414810074516084462342345163419757443291640558752930624639842887500157617882751710305789888951085891909853594795891358706919347782447409416685785601762099638304767 rfl
  have hInt118 : (1205933909756019163584048730078993942083472479167781836118160759643915352635969260258213216281728299982171873672415098376655296355848736546732653893463262956666026731693 : Int) * 1099511627776 ≤ (3905142909548 : Int) * 339536448938751385290683701103849112805538883368910493296134174157930680125719477014171526109877351541520814637378789532225963253385246253483504435200000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 155004034128676869206221358758685693048095591728351740365509534315043179968101594262461220319988400455628904783783993640867256334037463806074087749414398237900361695232 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS000G029082F03LogY * q11EdgeS000G029082F03LogH0)) + ((2 : Rat) * ((q11EdgeS000G029082F03LogY * q11EdgeS000G029082F03LogP6) / ((1 : Rat) - (q11EdgeS000G029082F03LogY ^ 2))))) + ((q11EdgeS000G029082F03LogUp - q11EdgeS000G029082F03LogDown) / q11EdgeS000G029082F03LogDown)) + ((q11EdgeS000G029082F03LogK : Rat) * L2.hi))) = N3.frac (3905142909548) 1099511627776 := root129_rup_cert (3905142909548 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS000G029082F03LogPositive.lo = N3.frac (1952571454773) (549755813888) := rfl
  have hBridge121 : q11EdgeS000G029082F03LogPositive.hi = N3.frac (976285727387) (274877906944) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (3905142909546 : Int) * 549755813888 = (1952571454773 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS000G029082F03LogY * q11EdgeS000G029082F03LogH0)) - ((2 : Rat) * ((q11EdgeS000G029082F03LogY * q11EdgeS000G029082F03LogP6) / ((1 : Rat) - (q11EdgeS000G029082F03LogY ^ 2))))) + ((q11EdgeS000G029082F03LogK : Rat) * L2.lo))) = q11EdgeS000G029082F03LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (3905142909548 : Int) * 274877906944 = (976285727387 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS000G029082F03LogY * q11EdgeS000G029082F03LogH0)) + ((2 : Rat) * ((q11EdgeS000G029082F03LogY * q11EdgeS000G029082F03LogP6) / ((1 : Rat) - (q11EdgeS000G029082F03LogY ^ 2))))) + ((q11EdgeS000G029082F03LogUp - q11EdgeS000G029082F03LogDown) / q11EdgeS000G029082F03LogDown)) + ((q11EdgeS000G029082F03LogK : Rat) * L2.hi))) = q11EdgeS000G029082F03LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS000G029082F03LogValue : QI := ⟨((1952571454773 : Rat) / 549755813888), ((976285727387 : Rat) / 274877906944)⟩
theorem q11EdgeS000G029082F03LogValue_exact : logI q11EdgeS000G029082F03LogArgument = q11EdgeS000G029082F03LogValue := by
  refine q11LogI082_exact q11EdgeS000G029082F03LogArgument q11EdgeS000G029082F03LogK q11EdgeS000G029082F03LogPositive q11EdgeS000G029082F03LogValue q11EdgeS000G029082F03LogK_exact q11EdgeS000G029082F03LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G029082F03LogArgument = N3.frac (872712859653476411341346394349827652722079081) (25025612580461848892700651683230752025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (25025612580461848892700651683230752025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25025612580461848892700651683230752024999999 rfl
  have hInt7 : (0 : Int) * 25025612580461848892700651683230752025000000 < (872712859653476411341346394349827652722079081 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 872712859653476411341346394349827652722079080 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS000G029082F03LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G029082F03LogPositive.lo = N3.frac (1952571454773) (549755813888) := rfl
  have hBridge10 : q11EdgeS000G029082F03LogPositive.hi = N3.frac (976285727387) (274877906944) := rfl
  have hBridge11 : q11EdgeS000G029082F03LogValue.lo = N3.frac (1952571454773) (549755813888) := rfl
  have hBridge12 : q11EdgeS000G029082F03LogValue.hi = N3.frac (976285727387) (274877906944) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1952571454773 : Int) * 549755813888 = (1952571454773 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS000G029082F03LogPositive.lo = q11EdgeS000G029082F03LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (976285727387 : Int) * 274877906944 = (976285727387 : Int) * 274877906944 := rfl
  have hBridge20 : q11EdgeS000G029082F03LogPositive.hi = q11EdgeS000G029082F03LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS000G029082F03AtanMagnitude : Rat := ((29540577505844923990509 : Rat) / 259114404550000000000)
def q11EdgeS000G029082F03AtanReduced : Rat := ((259114404550000000000 : Rat) / 29540577505844923990509)
def q11EdgeS000G029082F03AtanRatio : Rat := ((259114404550000000000 : Rat) / 29540577505844923990509)
def q11EdgeS000G029082F03AtanDown : Rat := ((1205542193 : Rat) / 137438953472)
def q11EdgeS000G029082F03AtanUp : Rat := ((9644337545 : Rat) / 1099511627776)
def q11EdgeS000G029082F03AtanIndex : Nat := 0
theorem q11EdgeS000G029082F03AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS000G029082F03AtanArgument = q11EdgeS000G029082F03AtanMagnitude := by
  have hBridge1 : q11EdgeS000G029082F03AtanArgument = N3.frac (29540577505844923990509) (259114404550000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (259114404550000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 259114404549999999999 rfl
  have hInt5 : (0 : Int) * 259114404550000000000 ≤ (29540577505844923990509 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 29540577505844923990509 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS000G029082F03AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS000G029082F03AtanMagnitude = N3.frac (29540577505844923990509) (259114404550000000000) := rfl
  have hInt8 : (259114404550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (259114404550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (29540577505844923990509 : Int) * 259114404550000000000 = (29540577505844923990509 : Int) * 259114404550000000000 := rfl
  have hBridge11 : q11EdgeS000G029082F03AtanArgument = q11EdgeS000G029082F03AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS000G029082F03AtanReduced_exact : q11AtanPArg082 q11EdgeS000G029082F03AtanMagnitude = q11EdgeS000G029082F03AtanReduced := by
  have hBridge1 : q11EdgeS000G029082F03AtanMagnitude = N3.frac (29540577505844923990509) (259114404550000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (259114404550000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 259114404549999999999 rfl
  have hInt5 : (1 : Int) * 259114404550000000000 < (29540577505844923990509 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 29281463101294923990508 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS000G029082F03AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (259114404550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (29540577505844923990509 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (29540577505844923990509 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 259114404550000000000 * (29540577505844923990509 : Int) = (259114404550000000000 : Int) * 1 * (29540577505844923990509 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS000G029082F03AtanMagnitude) = N3.frac (259114404550000000000) (29540577505844923990509) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS000G029082F03AtanReduced = N3.frac (259114404550000000000) (29540577505844923990509) := rfl
  have hInt14 : (29540577505844923990509 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (29540577505844923990509 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (259114404550000000000 : Int) * 29540577505844923990509 = (259114404550000000000 : Int) * 29540577505844923990509 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS000G029082F03AtanMagnitude) = q11EdgeS000G029082F03AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS000G029082F03AtanIndex_exact : atIdx q11EdgeS000G029082F03AtanReduced = q11EdgeS000G029082F03AtanIndex := by
  have hBridge1 : q11EdgeS000G029082F03AtanReduced = N3.frac (259114404550000000000) (29540577505844923990509) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (29540577505844923990509 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 29540577505844923990508 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (259114404550000000000 : Int) * 8 < (1 : Int) * 29540577505844923990509 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 27467662269444923990508 rfl
  have hBridge13 : q11EdgeS000G029082F03AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS000G029082F03AtanIndex]
theorem q11EdgeS000G029082F03AtanRatio_exact : (q11EdgeS000G029082F03AtanReduced - (q11EdgeS000G029082F03AtanIndex : Rat) / 4) / (1 + q11EdgeS000G029082F03AtanReduced * ((q11EdgeS000G029082F03AtanIndex : Rat) / 4)) = q11EdgeS000G029082F03AtanRatio := by
  have hBridge1 : q11EdgeS000G029082F03AtanReduced = N3.frac (259114404550000000000) (29540577505844923990509) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS000G029082F03AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS000G029082F03AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS000G029082F03AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS000G029082F03AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (29540577505844923990509 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (29540577505844923990509 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((259114404550000000000 : Int) * 1 - (0 : Int) * 29540577505844923990509) * (29540577505844923990509 : Int) = (259114404550000000000 : Int) * 29540577505844923990509 * 1 := rfl
  have hBridge16 : (q11EdgeS000G029082F03AtanReduced - ((q11EdgeS000G029082F03AtanIndex : Rat) / (4 : Rat))) = N3.frac (259114404550000000000) (29540577505844923990509) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (29540577505844923990509 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (259114404550000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 29540577505844923990509 * 1 := rfl
  have hBridge22 : (q11EdgeS000G029082F03AtanReduced * ((q11EdgeS000G029082F03AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS000G029082F03AtanReduced * ((q11EdgeS000G029082F03AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (29540577505844923990509 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (29540577505844923990509 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (259114404550000000000 : Int) * 1 * (29540577505844923990509 : Int) = (259114404550000000000 : Int) * 29540577505844923990509 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS000G029082F03AtanReduced - ((q11EdgeS000G029082F03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G029082F03AtanReduced * ((q11EdgeS000G029082F03AtanIndex : Rat) / (4 : Rat))))) = N3.frac (259114404550000000000) (29540577505844923990509) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS000G029082F03AtanRatio = N3.frac (259114404550000000000) (29540577505844923990509) := rfl
  have hInt35 : (29540577505844923990509 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (29540577505844923990509 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (259114404550000000000 : Int) * 29540577505844923990509 = (259114404550000000000 : Int) * 29540577505844923990509 := rfl
  have hBridge38 : ((q11EdgeS000G029082F03AtanReduced - ((q11EdgeS000G029082F03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G029082F03AtanReduced * ((q11EdgeS000G029082F03AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS000G029082F03AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS000G029082F03AtanDown_exact : rdn q11EdgeS000G029082F03AtanRatio = q11EdgeS000G029082F03AtanDown := by
  have hBridge1 : q11EdgeS000G029082F03AtanRatio = N3.frac (259114404550000000000) (29540577505844923990509) := rfl
  have hInt2 : 0 < (29540577505844923990509 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (9644337544 : Int) * 29540577505844923990509 ≤ (259114404550000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 15917400897307751630104 rfl
  have hInt4 : (259114404550000000000 : Int) * 1099511627776 < ((9644337544 : Int)+1) * 29540577505844923990509 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 13623176608537172360404 rfl
  have hBridge5 : (rdn q11EdgeS000G029082F03AtanRatio) = N3.frac (9644337544) 1099511627776 := root129_rdn_cert (9644337544 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G029082F03AtanDown = N3.frac (1205542193) (137438953472) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (9644337544 : Int) * 137438953472 = (1205542193 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS000G029082F03AtanRatio) = q11EdgeS000G029082F03AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS000G029082F03AtanUp_exact : rup q11EdgeS000G029082F03AtanRatio = q11EdgeS000G029082F03AtanUp := by
  have hBridge1 : q11EdgeS000G029082F03AtanRatio = N3.frac (259114404550000000000) (29540577505844923990509) := rfl
  have hInt2 : 0 < (29540577505844923990509 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((9644337545 : Int)-1) * 29540577505844923990509 < (259114404550000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 15917400897307751630103 rfl
  have hInt4 : (259114404550000000000 : Int) * 1099511627776 ≤ (9644337545 : Int) * 29540577505844923990509 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 13623176608537172360405 rfl
  have hBridge5 : (rup q11EdgeS000G029082F03AtanRatio) = N3.frac (9644337545) 1099511627776 := root129_rup_cert (9644337545 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G029082F03AtanUp = N3.frac (9644337545) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (9644337545 : Int) * 1099511627776 = (9644337545 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS000G029082F03AtanRatio) = q11EdgeS000G029082F03AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS000G029082F03AtanH0 : Rat := ((8332791150022096627358823012586341661171209837427749310974345254996349975611771725806269534863582313497463217120037 : Rat) / (3465 * 2 ^ 370))
def q11EdgeS000G029082F03AtanH1 : Rat := ((147041746676033583377520246480379713134050020225279425658040683530885758821769056377146205627 : Rat) / (3465 * 2 ^ 296))
def q11EdgeS000G029082F03AtanH2 : Rat := ((4670554085185201709146040589457105540419322883134191684178881490109797 : Rat) / (3465 * 2 ^ 222))
def q11EdgeS000G029082F03AtanH3 : Rat := ((35322266672341666333799063599027446315467605375 : Rat) / (693 * 2 ^ 148))
def q11EdgeS000G029082F03AtanH4 : Rat := ((207771045258452460159383 : Rat) / (99 * 2 ^ 74))
def q11EdgeS000G029082F03AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G029082F03AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G029082F03AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G029082F03AtanP1 : Rat := ((1453331979103249249 : Rat) / (1 * 2 ^ 74))
def q11EdgeS000G029082F03AtanP2 : Rat := ((2112173841484167311769527949419064001 : Rat) / (1 * 2 ^ 148))
def q11EdgeS000G029082F03AtanP3 : Rat := ((3069689789254297539271803366955572806763016323386185249 : Rat) / (1 * 2 ^ 222))
def q11EdgeS000G029082F03AtanP4 : Rat := ((4461278336649984342408194697148767536845313405939252145554142534934128001 : Rat) / (1 * 2 ^ 296))
def q11EdgeS000G029082F03AtanP5 : Rat := ((6483718474333973612510195284239928935660747438583782112811057945593996787903548959573121249 : Rat) / (1 * 2 ^ 370))
def q11EdgeS000G029082F03AtanP6 : Rat := ((9422995402252093640405629820798378098824311945956490507128945223881172694061571097799249014526777900545192001 : Rat) / (1 * 2 ^ 444))
theorem q11EdgeS000G029082F03AtanH6_exact : hsum (-q11EdgeS000G029082F03AtanDown ^ 2) 6 0 = q11EdgeS000G029082F03AtanH6 := by
  have hBridge1 : q11EdgeS000G029082F03AtanDown = N3.frac (1205542193) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (1205542193 : Int) * (1205542193 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (1453331979103249249 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS000G029082F03AtanDown * q11EdgeS000G029082F03AtanDown) = N3.frac (1453331979103249249) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G029082F03AtanDown ^ 2) = (q11EdgeS000G029082F03AtanDown * q11EdgeS000G029082F03AtanDown) := pow_two q11EdgeS000G029082F03AtanDown
  have hBridge8 : (q11EdgeS000G029082F03AtanDown ^ 2) = N3.frac (1453331979103249249) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G029082F03AtanDown ^ 2)) = N3.frac (-1453331979103249249) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1453331979103249249) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G029082F03AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS000G029082F03AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS000G029082F03AtanH5_exact : hsum (-q11EdgeS000G029082F03AtanDown ^ 2) 5 1 = q11EdgeS000G029082F03AtanH5 := by
  have hBridge1 : q11EdgeS000G029082F03AtanDown = N3.frac (1205542193) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (1205542193 : Int) * (1205542193 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (1453331979103249249 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS000G029082F03AtanDown * q11EdgeS000G029082F03AtanDown) = N3.frac (1453331979103249249) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G029082F03AtanDown ^ 2) = (q11EdgeS000G029082F03AtanDown * q11EdgeS000G029082F03AtanDown) := pow_two q11EdgeS000G029082F03AtanDown
  have hBridge8 : (q11EdgeS000G029082F03AtanDown ^ 2) = N3.frac (1453331979103249249) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G029082F03AtanDown ^ 2)) = N3.frac (-1453331979103249249) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1453331979103249249) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G029082F03AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G029082F03AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-1453331979103249249 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS000G029082F03AtanDown ^ 2)) * q11EdgeS000G029082F03AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G029082F03AtanDown ^ 2)) * q11EdgeS000G029082F03AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G029082F03AtanDown ^ 2)) * q11EdgeS000G029082F03AtanH6)) = q11EdgeS000G029082F03AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G029082F03AtanDown ^ 2) 5 0 q11EdgeS000G029082F03AtanH6 q11EdgeS000G029082F03AtanH5 q11EdgeS000G029082F03AtanH6_exact hBridge33
private theorem root158SharedFracBridge_22e4c6ddd3980a7f : q11EdgeS000G029082F03AtanH4 = N3.frac (207771045258452460159383) (((99 * 2 ^ 74 : Nat) : Int)) := by simp only [q11EdgeS000G029082F03AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G029082F03AtanH4_exact : hsum (-q11EdgeS000G029082F03AtanDown ^ 2) 4 2 = q11EdgeS000G029082F03AtanH4 := by
  have hBridge1 : q11EdgeS000G029082F03AtanDown = N3.frac (1205542193) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (1205542193 : Int) * (1205542193 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (1453331979103249249 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS000G029082F03AtanDown * q11EdgeS000G029082F03AtanDown) = N3.frac (1453331979103249249) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G029082F03AtanDown ^ 2) = (q11EdgeS000G029082F03AtanDown * q11EdgeS000G029082F03AtanDown) := pow_two q11EdgeS000G029082F03AtanDown
  have hBridge8 : (q11EdgeS000G029082F03AtanDown ^ 2) = N3.frac (1453331979103249249) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G029082F03AtanDown ^ 2)) = N3.frac (-1453331979103249249) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1453331979103249249) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G029082F03AtanH4 = N3.frac (207771045258452460159383) (((99 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_22e4c6ddd3980a7f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G029082F03AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-1453331979103249249 : Int) * (1 : Int) * (((11 * 2 ^ 74 : Nat) : Int) : Int) = (-1453331979103249249 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS000G029082F03AtanDown ^ 2)) * q11EdgeS000G029082F03AtanH5) = N3.frac (-1453331979103249249) (((11 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 74 : Nat) : Int) + (-1453331979103249249 : Int) * 9) * (((99 * 2 ^ 74 : Nat) : Int) : Int) = (207771045258452460159383 : Int) * 9 * ((11 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G029082F03AtanDown ^ 2)) * q11EdgeS000G029082F03AtanH5)) = N3.frac (207771045258452460159383) (((99 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (207771045258452460159383 : Int) * ((99 * 2 ^ 74 : Nat) : Int) = (207771045258452460159383 : Int) * ((99 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G029082F03AtanDown ^ 2)) * q11EdgeS000G029082F03AtanH5)) = q11EdgeS000G029082F03AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G029082F03AtanDown ^ 2) 4 1 q11EdgeS000G029082F03AtanH5 q11EdgeS000G029082F03AtanH4 q11EdgeS000G029082F03AtanH5_exact hBridge33
private theorem root158SharedFracBridge_aadc6255aa256cc3 : q11EdgeS000G029082F03AtanH3 = N3.frac (35322266672341666333799063599027446315467605375) (((693 * 2 ^ 148 : Nat) : Int)) := by simp only [q11EdgeS000G029082F03AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G029082F03AtanH3_exact : hsum (-q11EdgeS000G029082F03AtanDown ^ 2) 3 3 = q11EdgeS000G029082F03AtanH3 := by
  have hBridge1 : q11EdgeS000G029082F03AtanDown = N3.frac (1205542193) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (1205542193 : Int) * (1205542193 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (1453331979103249249 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS000G029082F03AtanDown * q11EdgeS000G029082F03AtanDown) = N3.frac (1453331979103249249) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G029082F03AtanDown ^ 2) = (q11EdgeS000G029082F03AtanDown * q11EdgeS000G029082F03AtanDown) := pow_two q11EdgeS000G029082F03AtanDown
  have hBridge8 : (q11EdgeS000G029082F03AtanDown ^ 2) = N3.frac (1453331979103249249) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G029082F03AtanDown ^ 2)) = N3.frac (-1453331979103249249) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1453331979103249249) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G029082F03AtanH3 = N3.frac (35322266672341666333799063599027446315467605375) (((693 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_aadc6255aa256cc3
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G029082F03AtanH4 = N3.frac (207771045258452460159383) (((99 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_22e4c6ddd3980a7f
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-1453331979103249249 : Int) * (207771045258452460159383 : Int) * (((99 * 2 ^ 148 : Nat) : Int) : Int) = (-301960304405817484787734978222615715053367 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((99 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G029082F03AtanDown ^ 2)) * q11EdgeS000G029082F03AtanH4) = N3.frac (-301960304405817484787734978222615715053367) (((99 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 148 : Nat) : Int) + (-301960304405817484787734978222615715053367 : Int) * 7) * (((693 * 2 ^ 148 : Nat) : Int) : Int) = (35322266672341666333799063599027446315467605375 : Int) * 7 * ((99 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G029082F03AtanDown ^ 2)) * q11EdgeS000G029082F03AtanH4)) = N3.frac (35322266672341666333799063599027446315467605375) (((693 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (35322266672341666333799063599027446315467605375 : Int) * ((693 * 2 ^ 148 : Nat) : Int) = (35322266672341666333799063599027446315467605375 : Int) * ((693 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G029082F03AtanDown ^ 2)) * q11EdgeS000G029082F03AtanH4)) = q11EdgeS000G029082F03AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G029082F03AtanDown ^ 2) 3 2 q11EdgeS000G029082F03AtanH4 q11EdgeS000G029082F03AtanH3 q11EdgeS000G029082F03AtanH4_exact hBridge33
private theorem root158SharedFracBridge_5765a0ae8ee4e379 : q11EdgeS000G029082F03AtanH2 = N3.frac (4670554085185201709146040589457105540419322883134191684178881490109797) (((3465 * 2 ^ 222 : Nat) : Int)) := by simp only [q11EdgeS000G029082F03AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G029082F03AtanH2_exact : hsum (-q11EdgeS000G029082F03AtanDown ^ 2) 2 4 = q11EdgeS000G029082F03AtanH2 := by
  have hBridge1 : q11EdgeS000G029082F03AtanDown = N3.frac (1205542193) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (1205542193 : Int) * (1205542193 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (1453331979103249249 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS000G029082F03AtanDown * q11EdgeS000G029082F03AtanDown) = N3.frac (1453331979103249249) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G029082F03AtanDown ^ 2) = (q11EdgeS000G029082F03AtanDown * q11EdgeS000G029082F03AtanDown) := pow_two q11EdgeS000G029082F03AtanDown
  have hBridge8 : (q11EdgeS000G029082F03AtanDown ^ 2) = N3.frac (1453331979103249249) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G029082F03AtanDown ^ 2)) = N3.frac (-1453331979103249249) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1453331979103249249) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G029082F03AtanH2 = N3.frac (4670554085185201709146040589457105540419322883134191684178881490109797) (((3465 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_5765a0ae8ee4e379
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G029082F03AtanH3 = N3.frac (35322266672341666333799063599027446315467605375) (((693 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_aadc6255aa256cc3
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-1453331979103249249 : Int) * (35322266672341666333799063599027446315467605375 : Int) * (((693 * 2 ^ 222 : Nat) : Int) : Int) = (-51334979729327056003954873809094757662477614192499634463797113375 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((693 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G029082F03AtanDown ^ 2)) * q11EdgeS000G029082F03AtanH3) = N3.frac (-51334979729327056003954873809094757662477614192499634463797113375) (((693 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 222 : Nat) : Int) + (-51334979729327056003954873809094757662477614192499634463797113375 : Int) * 5) * (((3465 * 2 ^ 222 : Nat) : Int) : Int) = (4670554085185201709146040589457105540419322883134191684178881490109797 : Int) * 5 * ((693 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G029082F03AtanDown ^ 2)) * q11EdgeS000G029082F03AtanH3)) = N3.frac (4670554085185201709146040589457105540419322883134191684178881490109797) (((3465 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (4670554085185201709146040589457105540419322883134191684178881490109797 : Int) * ((3465 * 2 ^ 222 : Nat) : Int) = (4670554085185201709146040589457105540419322883134191684178881490109797 : Int) * ((3465 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G029082F03AtanDown ^ 2)) * q11EdgeS000G029082F03AtanH3)) = q11EdgeS000G029082F03AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G029082F03AtanDown ^ 2) 2 3 q11EdgeS000G029082F03AtanH3 q11EdgeS000G029082F03AtanH2 q11EdgeS000G029082F03AtanH3_exact hBridge33
private theorem root158SharedFracBridge_a99725eadb0e86b8 : q11EdgeS000G029082F03AtanH1 = N3.frac (147041746676033583377520246480379713134050020225279425658040683530885758821769056377146205627) (((3465 * 2 ^ 296 : Nat) : Int)) := by simp only [q11EdgeS000G029082F03AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G029082F03AtanH1_exact : hsum (-q11EdgeS000G029082F03AtanDown ^ 2) 1 5 = q11EdgeS000G029082F03AtanH1 := by
  have hBridge1 : q11EdgeS000G029082F03AtanDown = N3.frac (1205542193) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (1205542193 : Int) * (1205542193 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (1453331979103249249 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS000G029082F03AtanDown * q11EdgeS000G029082F03AtanDown) = N3.frac (1453331979103249249) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G029082F03AtanDown ^ 2) = (q11EdgeS000G029082F03AtanDown * q11EdgeS000G029082F03AtanDown) := pow_two q11EdgeS000G029082F03AtanDown
  have hBridge8 : (q11EdgeS000G029082F03AtanDown ^ 2) = N3.frac (1453331979103249249) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G029082F03AtanDown ^ 2)) = N3.frac (-1453331979103249249) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1453331979103249249) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G029082F03AtanH1 = N3.frac (147041746676033583377520246480379713134050020225279425658040683530885758821769056377146205627) (((3465 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_a99725eadb0e86b8
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G029082F03AtanH2 = N3.frac (4670554085185201709146040589457105540419322883134191684178881490109797) (((3465 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_5765a0ae8ee4e379
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-1453331979103249249 : Int) * (4670554085185201709146040589457105540419322883134191684178881490109797 : Int) * (((3465 * 2 ^ 296 : Nat) : Int) : Int) = (-6787865612130974983176651672272866852854442480347434755705156883641254896812100467792453 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((3465 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G029082F03AtanDown ^ 2)) * q11EdgeS000G029082F03AtanH2) = N3.frac (-6787865612130974983176651672272866852854442480347434755705156883641254896812100467792453) (((3465 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 296 : Nat) : Int) + (-6787865612130974983176651672272866852854442480347434755705156883641254896812100467792453 : Int) * 3) * (((3465 * 2 ^ 296 : Nat) : Int) : Int) = (147041746676033583377520246480379713134050020225279425658040683530885758821769056377146205627 : Int) * 3 * ((3465 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G029082F03AtanDown ^ 2)) * q11EdgeS000G029082F03AtanH2)) = N3.frac (147041746676033583377520246480379713134050020225279425658040683530885758821769056377146205627) (((3465 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (147041746676033583377520246480379713134050020225279425658040683530885758821769056377146205627 : Int) * ((3465 * 2 ^ 296 : Nat) : Int) = (147041746676033583377520246480379713134050020225279425658040683530885758821769056377146205627 : Int) * ((3465 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G029082F03AtanDown ^ 2)) * q11EdgeS000G029082F03AtanH2)) = q11EdgeS000G029082F03AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G029082F03AtanDown ^ 2) 1 4 q11EdgeS000G029082F03AtanH2 q11EdgeS000G029082F03AtanH1 q11EdgeS000G029082F03AtanH2_exact hBridge33
private theorem root158SharedFracBridge_fe474b7b42ee1317 : q11EdgeS000G029082F03AtanH0 = N3.frac (8332791150022096627358823012586341661171209837427749310974345254996349975611771725806269534863582313497463217120037) (((3465 * 2 ^ 370 : Nat) : Int)) := by simp only [q11EdgeS000G029082F03AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G029082F03AtanH0_exact : hsum (-q11EdgeS000G029082F03AtanDown ^ 2) 0 6 = q11EdgeS000G029082F03AtanH0 := by
  have hBridge1 : q11EdgeS000G029082F03AtanDown = N3.frac (1205542193) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (1205542193 : Int) * (1205542193 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (1453331979103249249 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS000G029082F03AtanDown * q11EdgeS000G029082F03AtanDown) = N3.frac (1453331979103249249) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G029082F03AtanDown ^ 2) = (q11EdgeS000G029082F03AtanDown * q11EdgeS000G029082F03AtanDown) := pow_two q11EdgeS000G029082F03AtanDown
  have hBridge8 : (q11EdgeS000G029082F03AtanDown ^ 2) = N3.frac (1453331979103249249) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G029082F03AtanDown ^ 2)) = N3.frac (-1453331979103249249) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1453331979103249249) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G029082F03AtanH0 = N3.frac (8332791150022096627358823012586341661171209837427749310974345254996349975611771725806269534863582313497463217120037) (((3465 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_fe474b7b42ee1317
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G029082F03AtanH1 = N3.frac (147041746676033583377520246480379713134050020225279425658040683530885758821769056377146205627) (((3465 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_a99725eadb0e86b8
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-1453331979103249249 : Int) * (147041746676033583377520246480379713134050020225279425658040683530885758821769056377146205627 : Int) * (((3465 * 2 ^ 370 : Nat) : Int) : Int) = (-213700472707478509516461717712405882091955306794921474436278555372798938877368953888703245318607852327187324123 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((3465 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G029082F03AtanDown ^ 2)) * q11EdgeS000G029082F03AtanH1) = N3.frac (-213700472707478509516461717712405882091955306794921474436278555372798938877368953888703245318607852327187324123) (((3465 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 370 : Nat) : Int) + (-213700472707478509516461717712405882091955306794921474436278555372798938877368953888703245318607852327187324123 : Int) * 1) * (((3465 * 2 ^ 370 : Nat) : Int) : Int) = (8332791150022096627358823012586341661171209837427749310974345254996349975611771725806269534863582313497463217120037 : Int) * 1 * ((3465 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G029082F03AtanDown ^ 2)) * q11EdgeS000G029082F03AtanH1)) = N3.frac (8332791150022096627358823012586341661171209837427749310974345254996349975611771725806269534863582313497463217120037) (((3465 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8332791150022096627358823012586341661171209837427749310974345254996349975611771725806269534863582313497463217120037 : Int) * ((3465 * 2 ^ 370 : Nat) : Int) = (8332791150022096627358823012586341661171209837427749310974345254996349975611771725806269534863582313497463217120037 : Int) * ((3465 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G029082F03AtanDown ^ 2)) * q11EdgeS000G029082F03AtanH1)) = q11EdgeS000G029082F03AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G029082F03AtanDown ^ 2) 0 5 q11EdgeS000G029082F03AtanH1 q11EdgeS000G029082F03AtanH0 q11EdgeS000G029082F03AtanH1_exact hBridge33
theorem q11EdgeS000G029082F03AtanP0_exact : (q11EdgeS000G029082F03AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS000G029082F03AtanP0 := by
  have hBridge1 : q11EdgeS000G029082F03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G029082F03AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_f1998bd6b77e5a6a : q11EdgeS000G029082F03AtanP1 = N3.frac (1453331979103249249) (((1 * 2 ^ 74 : Nat) : Int)) := by simp only [q11EdgeS000G029082F03AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G029082F03AtanP1_exact : (q11EdgeS000G029082F03AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS000G029082F03AtanP1 := by
  have hBridge1 : q11EdgeS000G029082F03AtanP1 = N3.frac (1453331979103249249) (((1 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_f1998bd6b77e5a6a
  have hBridge2 : q11EdgeS000G029082F03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G029082F03AtanDown = N3.frac (1205542193) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (1205542193 : Int) * (1205542193 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (1453331979103249249 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS000G029082F03AtanDown * q11EdgeS000G029082F03AtanDown) = N3.frac (1453331979103249249) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G029082F03AtanDown ^ 2) = (q11EdgeS000G029082F03AtanDown * q11EdgeS000G029082F03AtanDown) := pow_two q11EdgeS000G029082F03AtanDown
  have hBridge10 : (q11EdgeS000G029082F03AtanDown ^ 2) = N3.frac (1453331979103249249) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (1453331979103249249 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (1453331979103249249 : Int) * 1 * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G029082F03AtanP0 * (q11EdgeS000G029082F03AtanDown ^ 2)) = N3.frac (1453331979103249249) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1453331979103249249 : Int) * ((1 * 2 ^ 74 : Nat) : Int) = (1453331979103249249 : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G029082F03AtanP0 * (q11EdgeS000G029082F03AtanDown ^ 2)) = q11EdgeS000G029082F03AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G029082F03AtanDown ^ 2) 0 q11EdgeS000G029082F03AtanP0 q11EdgeS000G029082F03AtanP1 q11EdgeS000G029082F03AtanP0_exact hBridge19
private theorem root158SharedFracBridge_ca628fa4474ab636 : q11EdgeS000G029082F03AtanP2 = N3.frac (2112173841484167311769527949419064001) (((1 * 2 ^ 148 : Nat) : Int)) := by simp only [q11EdgeS000G029082F03AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G029082F03AtanP2_exact : (q11EdgeS000G029082F03AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS000G029082F03AtanP2 := by
  have hBridge1 : q11EdgeS000G029082F03AtanP2 = N3.frac (2112173841484167311769527949419064001) (((1 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_ca628fa4474ab636
  have hBridge2 : q11EdgeS000G029082F03AtanP1 = N3.frac (1453331979103249249) (((1 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_f1998bd6b77e5a6a
  have hBridge3 : q11EdgeS000G029082F03AtanDown = N3.frac (1205542193) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (1205542193 : Int) * (1205542193 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (1453331979103249249 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS000G029082F03AtanDown * q11EdgeS000G029082F03AtanDown) = N3.frac (1453331979103249249) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G029082F03AtanDown ^ 2) = (q11EdgeS000G029082F03AtanDown * q11EdgeS000G029082F03AtanDown) := pow_two q11EdgeS000G029082F03AtanDown
  have hBridge10 : (q11EdgeS000G029082F03AtanDown ^ 2) = N3.frac (1453331979103249249) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1453331979103249249 : Int) * (1453331979103249249 : Int) * (((1 * 2 ^ 148 : Nat) : Int) : Int) = (2112173841484167311769527949419064001 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G029082F03AtanP1 * (q11EdgeS000G029082F03AtanDown ^ 2)) = N3.frac (2112173841484167311769527949419064001) (((1 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2112173841484167311769527949419064001 : Int) * ((1 * 2 ^ 148 : Nat) : Int) = (2112173841484167311769527949419064001 : Int) * ((1 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G029082F03AtanP1 * (q11EdgeS000G029082F03AtanDown ^ 2)) = q11EdgeS000G029082F03AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G029082F03AtanDown ^ 2) 1 q11EdgeS000G029082F03AtanP1 q11EdgeS000G029082F03AtanP2 q11EdgeS000G029082F03AtanP1_exact hBridge19
private theorem root158SharedFracBridge_77cc66ac360a600c : q11EdgeS000G029082F03AtanP3 = N3.frac (3069689789254297539271803366955572806763016323386185249) (((1 * 2 ^ 222 : Nat) : Int)) := by simp only [q11EdgeS000G029082F03AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G029082F03AtanP3_exact : (q11EdgeS000G029082F03AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS000G029082F03AtanP3 := by
  have hBridge1 : q11EdgeS000G029082F03AtanP3 = N3.frac (3069689789254297539271803366955572806763016323386185249) (((1 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_77cc66ac360a600c
  have hBridge2 : q11EdgeS000G029082F03AtanP2 = N3.frac (2112173841484167311769527949419064001) (((1 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_ca628fa4474ab636
  have hBridge3 : q11EdgeS000G029082F03AtanDown = N3.frac (1205542193) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (1205542193 : Int) * (1205542193 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (1453331979103249249 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS000G029082F03AtanDown * q11EdgeS000G029082F03AtanDown) = N3.frac (1453331979103249249) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G029082F03AtanDown ^ 2) = (q11EdgeS000G029082F03AtanDown * q11EdgeS000G029082F03AtanDown) := pow_two q11EdgeS000G029082F03AtanDown
  have hBridge10 : (q11EdgeS000G029082F03AtanDown ^ 2) = N3.frac (1453331979103249249) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2112173841484167311769527949419064001 : Int) * (1453331979103249249 : Int) * (((1 * 2 ^ 222 : Nat) : Int) : Int) = (3069689789254297539271803366955572806763016323386185249 : Int) * ((1 * 2 ^ 148 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G029082F03AtanP2 * (q11EdgeS000G029082F03AtanDown ^ 2)) = N3.frac (3069689789254297539271803366955572806763016323386185249) (((1 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3069689789254297539271803366955572806763016323386185249 : Int) * ((1 * 2 ^ 222 : Nat) : Int) = (3069689789254297539271803366955572806763016323386185249 : Int) * ((1 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G029082F03AtanP2 * (q11EdgeS000G029082F03AtanDown ^ 2)) = q11EdgeS000G029082F03AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G029082F03AtanDown ^ 2) 2 q11EdgeS000G029082F03AtanP2 q11EdgeS000G029082F03AtanP3 q11EdgeS000G029082F03AtanP2_exact hBridge19
private theorem root158SharedFracBridge_bd5d32c0b9804553 : q11EdgeS000G029082F03AtanP4 = N3.frac (4461278336649984342408194697148767536845313405939252145554142534934128001) (((1 * 2 ^ 296 : Nat) : Int)) := by simp only [q11EdgeS000G029082F03AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G029082F03AtanP4_exact : (q11EdgeS000G029082F03AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS000G029082F03AtanP4 := by
  have hBridge1 : q11EdgeS000G029082F03AtanP4 = N3.frac (4461278336649984342408194697148767536845313405939252145554142534934128001) (((1 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_bd5d32c0b9804553
  have hBridge2 : q11EdgeS000G029082F03AtanP3 = N3.frac (3069689789254297539271803366955572806763016323386185249) (((1 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_77cc66ac360a600c
  have hBridge3 : q11EdgeS000G029082F03AtanDown = N3.frac (1205542193) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (1205542193 : Int) * (1205542193 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (1453331979103249249 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS000G029082F03AtanDown * q11EdgeS000G029082F03AtanDown) = N3.frac (1453331979103249249) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G029082F03AtanDown ^ 2) = (q11EdgeS000G029082F03AtanDown * q11EdgeS000G029082F03AtanDown) := pow_two q11EdgeS000G029082F03AtanDown
  have hBridge10 : (q11EdgeS000G029082F03AtanDown ^ 2) = N3.frac (1453331979103249249) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3069689789254297539271803366955572806763016323386185249 : Int) * (1453331979103249249 : Int) * (((1 * 2 ^ 296 : Nat) : Int) : Int) = (4461278336649984342408194697148767536845313405939252145554142534934128001 : Int) * ((1 * 2 ^ 222 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G029082F03AtanP3 * (q11EdgeS000G029082F03AtanDown ^ 2)) = N3.frac (4461278336649984342408194697148767536845313405939252145554142534934128001) (((1 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4461278336649984342408194697148767536845313405939252145554142534934128001 : Int) * ((1 * 2 ^ 296 : Nat) : Int) = (4461278336649984342408194697148767536845313405939252145554142534934128001 : Int) * ((1 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G029082F03AtanP3 * (q11EdgeS000G029082F03AtanDown ^ 2)) = q11EdgeS000G029082F03AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G029082F03AtanDown ^ 2) 3 q11EdgeS000G029082F03AtanP3 q11EdgeS000G029082F03AtanP4 q11EdgeS000G029082F03AtanP3_exact hBridge19
private theorem root158SharedFracBridge_77dab90f38eed2fb : q11EdgeS000G029082F03AtanP5 = N3.frac (6483718474333973612510195284239928935660747438583782112811057945593996787903548959573121249) (((1 * 2 ^ 370 : Nat) : Int)) := by simp only [q11EdgeS000G029082F03AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G029082F03AtanP5_exact : (q11EdgeS000G029082F03AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS000G029082F03AtanP5 := by
  have hBridge1 : q11EdgeS000G029082F03AtanP5 = N3.frac (6483718474333973612510195284239928935660747438583782112811057945593996787903548959573121249) (((1 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_77dab90f38eed2fb
  have hBridge2 : q11EdgeS000G029082F03AtanP4 = N3.frac (4461278336649984342408194697148767536845313405939252145554142534934128001) (((1 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_bd5d32c0b9804553
  have hBridge3 : q11EdgeS000G029082F03AtanDown = N3.frac (1205542193) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (1205542193 : Int) * (1205542193 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (1453331979103249249 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS000G029082F03AtanDown * q11EdgeS000G029082F03AtanDown) = N3.frac (1453331979103249249) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G029082F03AtanDown ^ 2) = (q11EdgeS000G029082F03AtanDown * q11EdgeS000G029082F03AtanDown) := pow_two q11EdgeS000G029082F03AtanDown
  have hBridge10 : (q11EdgeS000G029082F03AtanDown ^ 2) = N3.frac (1453331979103249249) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (4461278336649984342408194697148767536845313405939252145554142534934128001 : Int) * (1453331979103249249 : Int) * (((1 * 2 ^ 370 : Nat) : Int) : Int) = (6483718474333973612510195284239928935660747438583782112811057945593996787903548959573121249 : Int) * ((1 * 2 ^ 296 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G029082F03AtanP4 * (q11EdgeS000G029082F03AtanDown ^ 2)) = N3.frac (6483718474333973612510195284239928935660747438583782112811057945593996787903548959573121249) (((1 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (6483718474333973612510195284239928935660747438583782112811057945593996787903548959573121249 : Int) * ((1 * 2 ^ 370 : Nat) : Int) = (6483718474333973612510195284239928935660747438583782112811057945593996787903548959573121249 : Int) * ((1 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G029082F03AtanP4 * (q11EdgeS000G029082F03AtanDown ^ 2)) = q11EdgeS000G029082F03AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G029082F03AtanDown ^ 2) 4 q11EdgeS000G029082F03AtanP4 q11EdgeS000G029082F03AtanP5 q11EdgeS000G029082F03AtanP4_exact hBridge19
private theorem root158SharedFracBridge_7bb24ea53e552cec : q11EdgeS000G029082F03AtanP6 = N3.frac (9422995402252093640405629820798378098824311945956490507128945223881172694061571097799249014526777900545192001) (((1 * 2 ^ 444 : Nat) : Int)) := by simp only [q11EdgeS000G029082F03AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G029082F03AtanP6_exact : (q11EdgeS000G029082F03AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS000G029082F03AtanP6 := by
  have hBridge1 : q11EdgeS000G029082F03AtanP6 = N3.frac (9422995402252093640405629820798378098824311945956490507128945223881172694061571097799249014526777900545192001) (((1 * 2 ^ 444 : Nat) : Int)) := root158SharedFracBridge_7bb24ea53e552cec
  have hBridge2 : q11EdgeS000G029082F03AtanP5 = N3.frac (6483718474333973612510195284239928935660747438583782112811057945593996787903548959573121249) (((1 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_77dab90f38eed2fb
  have hBridge3 : q11EdgeS000G029082F03AtanDown = N3.frac (1205542193) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (1205542193 : Int) * (1205542193 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (1453331979103249249 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS000G029082F03AtanDown * q11EdgeS000G029082F03AtanDown) = N3.frac (1453331979103249249) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G029082F03AtanDown ^ 2) = (q11EdgeS000G029082F03AtanDown * q11EdgeS000G029082F03AtanDown) := pow_two q11EdgeS000G029082F03AtanDown
  have hBridge10 : (q11EdgeS000G029082F03AtanDown ^ 2) = N3.frac (1453331979103249249) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (6483718474333973612510195284239928935660747438583782112811057945593996787903548959573121249 : Int) * (1453331979103249249 : Int) * (((1 * 2 ^ 444 : Nat) : Int) : Int) = (9422995402252093640405629820798378098824311945956490507128945223881172694061571097799249014526777900545192001 : Int) * ((1 * 2 ^ 370 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G029082F03AtanP5 * (q11EdgeS000G029082F03AtanDown ^ 2)) = N3.frac (9422995402252093640405629820798378098824311945956490507128945223881172694061571097799249014526777900545192001) (((1 * 2 ^ 444 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (9422995402252093640405629820798378098824311945956490507128945223881172694061571097799249014526777900545192001 : Int) * ((1 * 2 ^ 444 : Nat) : Int) = (9422995402252093640405629820798378098824311945956490507128945223881172694061571097799249014526777900545192001 : Int) * ((1 * 2 ^ 444 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G029082F03AtanP5 * (q11EdgeS000G029082F03AtanDown ^ 2)) = q11EdgeS000G029082F03AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G029082F03AtanDown ^ 2) 5 q11EdgeS000G029082F03AtanP5 q11EdgeS000G029082F03AtanP6 q11EdgeS000G029082F03AtanP5_exact hBridge19
def q11EdgeS000G029082F03AtanSeries : QI := ⟨((2466811380441951268974262697433459560171228241664893144433830005479276652278793480969840077429981729040165163524049950054645989175948348032521512327 : Rat) / (45045 * 2 ^ 481)), ((2466811380697736037223447247913207453122214777612681626461844942914389754984667810633955461000638498352171397530649205559956909317889921882741889657 : Rat) / (45045 * 2 ^ 481))⟩
def q11EdgeS000G029082F03AtanShifted : QI := ⟨((2466811380441951268974262697433459560171228241664893144433830005479276652278793480969840077429981729040165163524049950054645989175948348032521512327 : Rat) / (45045 * 2 ^ 481)), ((2466811380697736037223447247913207453122214777612681626461844942914389754984667810633955461000638498352171397530649205559956909317889921882741889657 : Rat) / (45045 * 2 ^ 481))⟩
def q11EdgeS000G029082F03AtanPositive : QI := ⟨((8379007710734793896999540432004871576650176881157468158719107869011912842906371770695274034961103853050834187244981219316020486677184201933668327544788925495044139 : Rat) / (859165191650390625 * 2 ^ 481)), ((8379007710739672604306504852036792707661697782038436638723465606949812420192336385222544620656790578531775923812126551917839619696928678006618212302302647115913173 : Rat) / (859165191650390625 * 2 ^ 481))⟩
def q11EdgeS000G029082F03AtanValue : QI := ⟨((1717464735963 : Rat) / 1099511627776), ((1717464735965 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_b3b6d5481b85a8ef : q11EdgeS000G029082F03AtanSeries.lo = N3.frac (2466811380441951268974262697433459560171228241664893144433830005479276652278793480969840077429981729040165163524049950054645989175948348032521512327) (((45045 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS000G029082F03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_b512494a697c6bf3 : q11EdgeS000G029082F03AtanSeries.hi = N3.frac (2466811380697736037223447247913207453122214777612681626461844942914389754984667810633955461000638498352171397530649205559956909317889921882741889657) (((45045 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS000G029082F03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G029082F03AtanSeries_exact : atser q11EdgeS000G029082F03AtanRatio = q11EdgeS000G029082F03AtanSeries := by
  refine q11Atser082_exact q11EdgeS000G029082F03AtanRatio q11EdgeS000G029082F03AtanDown q11EdgeS000G029082F03AtanUp q11EdgeS000G029082F03AtanH0 q11EdgeS000G029082F03AtanP6 q11EdgeS000G029082F03AtanSeries
    q11EdgeS000G029082F03AtanDown_exact q11EdgeS000G029082F03AtanUp_exact q11EdgeS000G029082F03AtanH0_exact q11EdgeS000G029082F03AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G029082F03AtanDown = N3.frac (1205542193) (137438953472) := rfl
  have hBridge5 : q11EdgeS000G029082F03AtanUp = N3.frac (9644337545) (1099511627776) := rfl
  have hBridge6 : q11EdgeS000G029082F03AtanH0 = N3.frac (8332791150022096627358823012586341661171209837427749310974345254996349975611771725806269534863582313497463217120037) (((3465 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_fe474b7b42ee1317
  have hBridge7 : q11EdgeS000G029082F03AtanP6 = N3.frac (9422995402252093640405629820798378098824311945956490507128945223881172694061571097799249014526777900545192001) (((1 * 2 ^ 444 : Nat) : Int)) := root158SharedFracBridge_7bb24ea53e552cec
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (137438953472 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 137438953471 rfl
  have hInt10 : (0 : Int) * 137438953472 ≤ (1205542193 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1205542193 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS000G029082F03AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (1205542193 : Int) * (8332791150022096627358823012586341661171209837427749310974345254996349975611771725806269534863582313497463217120037 : Int) * (((3465 * 2 ^ 407 : Nat) : Int) : Int) = (10045531316808630366604059292492204928055603255875822383406251145447443956594511802943884868208532978049745306703724549221141 : Int) * 137438953472 * ((3465 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS000G029082F03AtanDown * q11EdgeS000G029082F03AtanH0) = N3.frac (10045531316808630366604059292492204928055603255875822383406251145447443956594511802943884868208532978049745306703724549221141) (((3465 * 2 ^ 407 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (1205542193 : Int) * (9422995402252093640405629820798378098824311945956490507128945223881172694061571097799249014526777900545192001 : Int) * (((1 * 2 ^ 481 : Nat) : Int) : Int) = (11359818541859906106095956383711473744099831745044485048547910758974584901010704498266324130725700687447186660491598193 : Int) * 137438953472 * ((1 * 2 ^ 444 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS000G029082F03AtanDown * q11EdgeS000G029082F03AtanP6) = N3.frac (11359818541859906106095956383711473744099831745044485048547910758974584901010704498266324130725700687447186660491598193) (((1 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11359818541859906106095956383711473744099831745044485048547910758974584901010704498266324130725700687447186660491598193 : Int) * 1 * (((13 * 2 ^ 481 : Nat) : Int) : Int) = (11359818541859906106095956383711473744099831745044485048547910758974584901010704498266324130725700687447186660491598193 : Int) * ((1 * 2 ^ 481 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS000G029082F03AtanDown * q11EdgeS000G029082F03AtanP6) / (13 : Rat)) = N3.frac (11359818541859906106095956383711473744099831745044485048547910758974584901010704498266324130725700687447186660491598193) (((13 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((10045531316808630366604059292492204928055603255875822383406251145447443956594511802943884868208532978049745306703724549221141 : Int) * ((13 * 2 ^ 481 : Nat) : Int) - (11359818541859906106095956383711473744099831745044485048547910758974584901010704498266324130725700687447186660491598193 : Int) * ((3465 * 2 ^ 407 : Nat) : Int)) * (((45045 * 2 ^ 481 : Nat) : Int) : Int) = (2466811380441951268974262697433459560171228241664893144433830005479276652278793480969840077429981729040165163524049950054645989175948348032521512327 : Int) * ((3465 * 2 ^ 407 : Nat) : Int) * ((13 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS000G029082F03AtanDown * q11EdgeS000G029082F03AtanH0) - ((q11EdgeS000G029082F03AtanDown * q11EdgeS000G029082F03AtanP6) / (13 : Rat))) = N3.frac (2466811380441951268974262697433459560171228241664893144433830005479276652278793480969840077429981729040165163524049950054645989175948348032521512327) (((45045 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((10045531316808630366604059292492204928055603255875822383406251145447443956594511802943884868208532978049745306703724549221141 : Int) * ((13 * 2 ^ 481 : Nat) : Int) + (11359818541859906106095956383711473744099831745044485048547910758974584901010704498266324130725700687447186660491598193 : Int) * ((3465 * 2 ^ 407 : Nat) : Int)) * (((45045 * 2 ^ 481 : Nat) : Int) : Int) = (2466811380441951268974262776157002055260377556909870883554343052091110645437074867406861637123855093044347336509676175983751753184951905239296989817 : Int) * ((3465 * 2 ^ 407 : Nat) : Int) * ((13 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS000G029082F03AtanDown * q11EdgeS000G029082F03AtanH0) + ((q11EdgeS000G029082F03AtanDown * q11EdgeS000G029082F03AtanP6) / (13 : Rat))) = N3.frac (2466811380441951268974262776157002055260377556909870883554343052091110645437074867406861637123855093044347336509676175983751753184951905239296989817) (((45045 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((9644337545 : Int) * 137438953472 - (1205542193 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 137438953472 := rfl
  have hBridge43 : (q11EdgeS000G029082F03AtanUp - q11EdgeS000G029082F03AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((2466811380441951268974262776157002055260377556909870883554343052091110645437074867406861637123855093044347336509676175983751753184951905239296989817 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 481 : Nat) : Int)) * (((45045 * 2 ^ 481 : Nat) : Int) : Int) = (2466811380697736037223447247913207453122214777612681626461844942914389754984667810633955461000638498352171397530649205559956909317889921882741889657 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS000G029082F03AtanDown * q11EdgeS000G029082F03AtanH0) + ((q11EdgeS000G029082F03AtanDown * q11EdgeS000G029082F03AtanP6) / (13 : Rat))) + (q11EdgeS000G029082F03AtanUp - q11EdgeS000G029082F03AtanDown)) = N3.frac (2466811380697736037223447247913207453122214777612681626461844942914389754984667810633955461000638498352171397530649205559956909317889921882741889657) (((45045 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS000G029082F03AtanSeries.lo = N3.frac (2466811380441951268974262697433459560171228241664893144433830005479276652278793480969840077429981729040165163524049950054645989175948348032521512327) (((45045 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_b3b6d5481b85a8ef
  have hBridge52 : q11EdgeS000G029082F03AtanSeries.hi = N3.frac (2466811380697736037223447247913207453122214777612681626461844942914389754984667810633955461000638498352171397530649205559956909317889921882741889657) (((45045 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_b512494a697c6bf3
  have hInt53 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (2466811380441951268974262697433459560171228241664893144433830005479276652278793480969840077429981729040165163524049950054645989175948348032521512327 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) = (2466811380441951268974262697433459560171228241664893144433830005479276652278793480969840077429981729040165163524049950054645989175948348032521512327 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS000G029082F03AtanDown * q11EdgeS000G029082F03AtanH0) - ((q11EdgeS000G029082F03AtanDown * q11EdgeS000G029082F03AtanP6) / (13 : Rat))) = q11EdgeS000G029082F03AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (2466811380697736037223447247913207453122214777612681626461844942914389754984667810633955461000638498352171397530649205559956909317889921882741889657 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) = (2466811380697736037223447247913207453122214777612681626461844942914389754984667810633955461000638498352171397530649205559956909317889921882741889657 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS000G029082F03AtanDown * q11EdgeS000G029082F03AtanH0) + ((q11EdgeS000G029082F03AtanDown * q11EdgeS000G029082F03AtanP6) / (13 : Rat))) + (q11EdgeS000G029082F03AtanUp - q11EdgeS000G029082F03AtanDown)) = q11EdgeS000G029082F03AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_23770aad0586171e : q11EdgeS000G029082F03AtanShifted.lo = N3.frac (2466811380441951268974262697433459560171228241664893144433830005479276652278793480969840077429981729040165163524049950054645989175948348032521512327) (((45045 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS000G029082F03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_bb9b2e15f1ebaf06 : q11EdgeS000G029082F03AtanShifted.hi = N3.frac (2466811380697736037223447247913207453122214777612681626461844942914389754984667810633955461000638498352171397530649205559956909317889921882741889657) (((45045 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS000G029082F03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G029082F03AtanShifted_exact : atanS q11EdgeS000G029082F03AtanReduced = q11EdgeS000G029082F03AtanShifted := by
  refine q11AtanS082_exact q11EdgeS000G029082F03AtanReduced q11EdgeS000G029082F03AtanRatio q11EdgeS000G029082F03AtanIndex q11EdgeS000G029082F03AtanSeries q11EdgeS000G029082F03AtanShifted
    q11EdgeS000G029082F03AtanIndex_exact q11EdgeS000G029082F03AtanRatio_exact q11EdgeS000G029082F03AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G029082F03AtanSeries.lo = N3.frac (2466811380441951268974262697433459560171228241664893144433830005479276652278793480969840077429981729040165163524049950054645989175948348032521512327) (((45045 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_b3b6d5481b85a8ef
  have hBridge5 : q11EdgeS000G029082F03AtanSeries.hi = N3.frac (2466811380697736037223447247913207453122214777612681626461844942914389754984667810633955461000638498352171397530649205559956909317889921882741889657) (((45045 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_b512494a697c6bf3
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) + (2466811380441951268974262697433459560171228241664893144433830005479276652278793480969840077429981729040165163524049950054645989175948348032521512327 : Int) * 1) * (((45045 * 2 ^ 481 : Nat) : Int) : Int) = (2466811380441951268974262697433459560171228241664893144433830005479276652278793480969840077429981729040165163524049950054645989175948348032521512327 : Int) * 1 * ((45045 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS000G029082F03AtanSeries.lo) = N3.frac (2466811380441951268974262697433459560171228241664893144433830005479276652278793480969840077429981729040165163524049950054645989175948348032521512327) (((45045 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) + (2466811380697736037223447247913207453122214777612681626461844942914389754984667810633955461000638498352171397530649205559956909317889921882741889657 : Int) * 1) * (((45045 * 2 ^ 481 : Nat) : Int) : Int) = (2466811380697736037223447247913207453122214777612681626461844942914389754984667810633955461000638498352171397530649205559956909317889921882741889657 : Int) * 1 * ((45045 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS000G029082F03AtanSeries.hi) = N3.frac (2466811380697736037223447247913207453122214777612681626461844942914389754984667810633955461000638498352171397530649205559956909317889921882741889657) (((45045 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS000G029082F03AtanShifted.lo = N3.frac (2466811380441951268974262697433459560171228241664893144433830005479276652278793480969840077429981729040165163524049950054645989175948348032521512327) (((45045 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_23770aad0586171e
  have hBridge17 : q11EdgeS000G029082F03AtanShifted.hi = N3.frac (2466811380697736037223447247913207453122214777612681626461844942914389754984667810633955461000638498352171397530649205559956909317889921882741889657) (((45045 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_bb9b2e15f1ebaf06
  have hInt18 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (2466811380441951268974262697433459560171228241664893144433830005479276652278793480969840077429981729040165163524049950054645989175948348032521512327 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) = (2466811380441951268974262697433459560171228241664893144433830005479276652278793480969840077429981729040165163524049950054645989175948348032521512327 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS000G029082F03AtanSeries.lo) = q11EdgeS000G029082F03AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (2466811380697736037223447247913207453122214777612681626461844942914389754984667810633955461000638498352171397530649205559956909317889921882741889657 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) = (2466811380697736037223447247913207453122214777612681626461844942914389754984667810633955461000638498352171397530649205559956909317889921882741889657 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS000G029082F03AtanSeries.hi) = q11EdgeS000G029082F03AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS000G029082F03AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_d24a35d3a1ba41d3 : q11EdgeS000G029082F03AtanPositive.lo = N3.frac (8379007710734793896999540432004871576650176881157468158719107869011912842906371770695274034961103853050834187244981219316020486677184201933668327544788925495044139) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS000G029082F03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_cb0846cf02736f62 : q11EdgeS000G029082F03AtanPositive.hi = N3.frac (8379007710739672604306504852036792707661697782038436638723465606949812420192336385222544620656790578531775923812126551917839619696928678006618212302302647115913173) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS000G029082F03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G029082F03AtanPositive_exact : atanP q11EdgeS000G029082F03AtanMagnitude = q11EdgeS000G029082F03AtanPositive := by
  refine q11AtanP082_exact q11EdgeS000G029082F03AtanMagnitude q11EdgeS000G029082F03AtanReduced q11EdgeS000G029082F03AtanShifted q11EdgeS000G029082F03AtanPositive
    q11EdgeS000G029082F03AtanReduced_exact q11EdgeS000G029082F03AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G029082F03AtanMagnitude = N3.frac (29540577505844923990509) (259114404550000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (259114404550000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 259114404549999999999 rfl
  have hInt7 : (1 : Int) * 259114404550000000000 < (29540577505844923990509 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 29281463101294923990508 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS000G029082F03AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS000G029082F03AtanShifted.lo = N3.frac (2466811380441951268974262697433459560171228241664893144433830005479276652278793480969840077429981729040165163524049950054645989175948348032521512327) (((45045 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_23770aad0586171e
  have hBridge24 : q11EdgeS000G029082F03AtanShifted.hi = N3.frac (2466811380697736037223447247913207453122214777612681626461844942914389754984667810633955461000638498352171397530649205559956909317889921882741889657) (((45045 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_bb9b2e15f1ebaf06
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) - (2466811380697736037223447247913207453122214777612681626461844942914389754984667810633955461000638498352171397530649205559956909317889921882741889657 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) = (8379007710734793896999540432004871576650176881157468158719107869011912842906371770695274034961103853050834187244981219316020486677184201933668327544788925495044139 : Int) * 100000000000000000000 * ((45045 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G029082F03AtanShifted.hi) = N3.frac (8379007710734793896999540432004871576650176881157468158719107869011912842906371770695274034961103853050834187244981219316020486677184201933668327544788925495044139) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) - (2466811380441951268974262697433459560171228241664893144433830005479276652278793480969840077429981729040165163524049950054645989175948348032521512327 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) = (8379007710739672604306504852036792707661697782038436638723465606949812420192336385222544620656790578531775923812126551917839619696928678006618212302302647115913173 : Int) * 200000000000000000000 * ((45045 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G029082F03AtanShifted.lo) = N3.frac (8379007710739672604306504852036792707661697782038436638723465606949812420192336385222544620656790578531775923812126551917839619696928678006618212302302647115913173) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS000G029082F03AtanPositive.lo = N3.frac (8379007710734793896999540432004871576650176881157468158719107869011912842906371770695274034961103853050834187244981219316020486677184201933668327544788925495044139) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_d24a35d3a1ba41d3
  have hBridge46 : q11EdgeS000G029082F03AtanPositive.hi = N3.frac (8379007710739672604306504852036792707661697782038436638723465606949812420192336385222544620656790578531775923812126551917839619696928678006618212302302647115913173) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_cb0846cf02736f62
  have hInt47 : (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (8379007710734793896999540432004871576650176881157468158719107869011912842906371770695274034961103853050834187244981219316020486677184201933668327544788925495044139 : Int) * ((859165191650390625 * 2 ^ 481 : Nat) : Int) = (8379007710734793896999540432004871576650176881157468158719107869011912842906371770695274034961103853050834187244981219316020486677184201933668327544788925495044139 : Int) * ((859165191650390625 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G029082F03AtanShifted.hi) = q11EdgeS000G029082F03AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (8379007710739672604306504852036792707661697782038436638723465606949812420192336385222544620656790578531775923812126551917839619696928678006618212302302647115913173 : Int) * ((859165191650390625 * 2 ^ 481 : Nat) : Int) = (8379007710739672604306504852036792707661697782038436638723465606949812420192336385222544620656790578531775923812126551917839619696928678006618212302302647115913173 : Int) * ((859165191650390625 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G029082F03AtanShifted.lo) = q11EdgeS000G029082F03AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS000G029082F03AtanValue_exact : atanI q11EdgeS000G029082F03AtanArgument = q11EdgeS000G029082F03AtanValue := by
  refine q11AtanI082_exact q11EdgeS000G029082F03AtanArgument q11EdgeS000G029082F03AtanMagnitude q11EdgeS000G029082F03AtanPositive q11EdgeS000G029082F03AtanValue
    q11EdgeS000G029082F03AtanMagnitude_exact q11EdgeS000G029082F03AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G029082F03AtanArgument = N3.frac (29540577505844923990509) (259114404550000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (259114404550000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 259114404549999999999 rfl
  have hInt7 : (0 : Int) * 259114404550000000000 ≤ (29540577505844923990509 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 29540577505844923990509 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS000G029082F03AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G029082F03AtanPositive.lo = N3.frac (8379007710734793896999540432004871576650176881157468158719107869011912842906371770695274034961103853050834187244981219316020486677184201933668327544788925495044139) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_d24a35d3a1ba41d3
  have hBridge10 : q11EdgeS000G029082F03AtanPositive.hi = N3.frac (8379007710739672604306504852036792707661697782038436638723465606949812420192336385222544620656790578531775923812126551917839619696928678006618212302302647115913173) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_cb0846cf02736f62
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 481) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1717464735963 : Int) * ((859165191650390625 * 2 ^ 481 : Nat) : Int) ≤ (8379007710734793896999540432004871576650176881157468158719107869011912842906371770695274034961103853050834187244981219316020486677184201933668327544788925495044139 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 2718070308257311876372421084461060477127108751545945446758417672633653270896644329080786599547628206964984216817636682954402281980251398686210617393967892858404864 rfl
  have hInt13 : (8379007710734793896999540432004871576650176881157468158719107869011912842906371770695274034961103853050834187244981219316020486677184201933668327544788925495044139 : Int) * 1099511627776 < ((1717464735963 : Int)+1) * ((859165191650390625 * 2 ^ 481 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 2646125074775825256752275540906416033586300799553588606679796638825883089849218340227654120533510245217572092400341272990629992818086187206346182606032107141595135 rfl
  have hBridge14 : (rdn q11EdgeS000G029082F03AtanPositive.lo) = N3.frac (1717464735963) 1099511627776 := root129_rdn_cert (1717464735963 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 481) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1717464735965 : Int)-1) * ((859165191650390625 * 2 ^ 481 : Nat) : Int) < (8379007710739672604306504852036792707661697782038436638723465606949812420192336385222544620656790578531775923812126551917839619696928678006618212302302647115913173 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 2718070337747289513861109098021883103493305069386295406841397185287386467366440080441758795171994993140574878186734932289689241735325724599176923411404597911093247 rfl
  have hInt17 : (8379007710739672604306504852036792707661697782038436638723465606949812420192336385222544620656790578531775923812126551917839619696928678006618212302302647115913173 : Int) * 1099511627776 ≤ (1717464735965 : Int) * ((859165191650390625 * 2 ^ 481 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 2646125045285847619263587527345593407220104481713238646596817126172149893379422588866681924909143459041981431031243023655343033063011861293379876588595402088906752 rfl
  have hBridge18 : (rup q11EdgeS000G029082F03AtanPositive.hi) = N3.frac (1717464735965) 1099511627776 := root129_rup_cert (1717464735965 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS000G029082F03AtanValue.lo = N3.frac (1717464735963) (1099511627776) := rfl
  have hBridge20 : q11EdgeS000G029082F03AtanValue.hi = N3.frac (1717464735965) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1717464735963 : Int) * 1099511627776 = (1717464735963 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS000G029082F03AtanPositive.lo) = q11EdgeS000G029082F03AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1717464735965 : Int) * 1099511627776 = (1717464735965 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS000G029082F03AtanPositive.hi) = q11EdgeS000G029082F03AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS000G029082F03 : EV := ⟨⟨((5126354646605 : Rat) / 1099511627776), ((1281588661653 : Rat) / 274877906944)⟩, ⟨((1952571454773 : Rat) / 1099511627776), ((976285727387 : Rat) / 549755813888)⟩, ⟨((1717464735963 : Rat) / 1099511627776), ((1717464735965 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS000G029082F03AtU_exact : edge q11EdgeS000G029082F03U q11EdgeS000G029082Y = q11EdgeS000G029082F03 := by
  refine q11Edge082_exact q11EdgeS000G029082F03U q11EdgeS000G029082Y q11EdgeS000G029082F03LogArgument q11EdgeS000G029082F03AtanArgument q11EdgeS000G029082F03LogValue q11EdgeS000G029082F03AtanValue q11EdgeS000G029082F03
    q11EdgeS000G029082F03LogArgument_exact q11EdgeS000G029082F03AtanArgument_exact q11EdgeS000G029082F03LogValue_exact q11EdgeS000G029082F03AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G029082F03U = N3.frac (29540577505844923990509) (5002560602377731205000) := rfl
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
  have hInt18 : (0 : Int) * 5002560602377731205000 ≤ (29540577505844923990509 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 29540577505844923990509 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS000G029082F03U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1000512120475546241 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1000512120475546240 rfl
  have hInt22 : (0 : Int) * 1000512120475546241 ≤ (51822880910000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 51822880910000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS000G029082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS000G029082F03LogValue.lo = N3.frac (1952571454773) (549755813888) := rfl
  have hBridge25 : q11EdgeS000G029082F03LogValue.hi = N3.frac (976285727387) (274877906944) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1952571454773 : Int) * (1099511627776 : Int) = (1952571454773 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G029082F03LogValue.lo) = N3.frac (1952571454773) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (976285727387 : Int) * (549755813888 : Int) = (976285727387 : Int) * 2 * 274877906944 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G029082F03LogValue.hi) = N3.frac (976285727387) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS000G029082F03AtanValue.lo = N3.frac (1717464735963) (1099511627776) := rfl
  have hBridge37 : q11EdgeS000G029082F03AtanValue.hi = N3.frac (1717464735965) (1099511627776) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1952571454773 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (853059826997 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G029082F03LogValue.lo) - (1 : Rat)) = N3.frac (853059826997) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5002560602377731205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (5500373550968426333223339950080000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (29540577505844923990509 : Int) * (853059826997 : Int) * (5500373550968426333223339950080000 : Int) = (25199879936527540615654222409971473 : Int) * 5002560602377731205000 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS000G029082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G029082F03LogValue.lo) - (1 : Rat))) = N3.frac (25199879936527540615654222409971473) (5500373550968426333223339950080000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1000512120475546241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (8594333673388166145661468672 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (51822880910000000 : Int) * (1717464735963 : Int) * (8594333673388166145661468672 : Int) = (695343519366680805986953125 : Int) * 1000512120475546241 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS000G029082Y * q11EdgeS000G029082F03AtanValue.lo) = N3.frac (695343519366680805986953125) (8594333673388166145661468672) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (5500373550968426333223339950080000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (8594333673388166145661468672 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (5500373550968426333223339950080000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((25199879936527540615654222409971473 : Int) * 8594333673388166145661468672 + (695343519366680805986953125 : Int) * 5500373550968426333223339950080000) * (5500373550968426333223339950080000 : Int) = (25644899788922216331485872409971473 : Int) * 5500373550968426333223339950080000 * 8594333673388166145661468672 := rfl
  have hBridge57 : ((q11EdgeS000G029082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G029082F03LogValue.lo) - (1 : Rat))) + (q11EdgeS000G029082Y * q11EdgeS000G029082F03AtanValue.lo)) = N3.frac (25644899788922216331485872409971473) (5500373550968426333223339950080000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((976285727387 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (426529913499 : Int) * 549755813888 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G029082F03LogValue.hi) - (1 : Rat)) = N3.frac (426529913499) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5002560602377731205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (2750186775484213166611669975040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (29540577505844923990509 : Int) * (426529913499 : Int) * (2750186775484213166611669975040000 : Int) = (12599939968278540596580033666980991 : Int) * 5002560602377731205000 * 549755813888 := rfl
  have hBridge67 : (q11EdgeS000G029082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G029082F03LogValue.hi) - (1 : Rat))) = N3.frac (12599939968278540596580033666980991) (2750186775484213166611669975040000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1000512120475546241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (8594333673388166145661468672 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (51822880910000000 : Int) * (1717464735965 : Int) * (8594333673388166145661468672 : Int) = (695343519367490538501171875 : Int) * 1000512120475546241 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS000G029082Y * q11EdgeS000G029082F03AtanValue.hi) = N3.frac (695343519367490538501171875) (8594333673388166145661468672) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (2750186775484213166611669975040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (8594333673388166145661468672 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (2750186775484213166611669975040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((12599939968278540596580033666980991 : Int) * 8594333673388166145661468672 + (695343519367490538501171875 : Int) * 2750186775484213166611669975040000) * (2750186775484213166611669975040000 : Int) = (12822449894476137568900408666980991 : Int) * 2750186775484213166611669975040000 * 8594333673388166145661468672 := rfl
  have hBridge77 : ((q11EdgeS000G029082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G029082F03LogValue.hi) - (1 : Rat))) + (q11EdgeS000G029082Y * q11EdgeS000G029082F03AtanValue.hi)) = N3.frac (12822449894476137568900408666980991) (2750186775484213166611669975040000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (5500373550968426333223339950080000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (5126354646605 : Int) * 5500373550968426333223339950080000 ≤ (25644899788922216331485872409971473 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 28760317531933905045550476034048 rfl
  have hInt80 : (25644899788922216331485872409971473 : Int) * 1099511627776 < ((5126354646605 : Int)+1) * 5500373550968426333223339950080000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5471613233436492428177789474045951 rfl
  have hBridge81 : (rdn ((q11EdgeS000G029082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G029082F03LogValue.lo) - (1 : Rat))) + (q11EdgeS000G029082Y * q11EdgeS000G029082F03AtanValue.lo))) = N3.frac (5126354646605) 1099511627776 := root129_rdn_cert (5126354646605 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (2750186775484213166611669975040000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((5126354646612 : Int)-1) * 2750186775484213166611669975040000 < (12822449894476137568900408666980991 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 38263036034988699149327470166015 rfl
  have hInt84 : (12822449894476137568900408666980991 : Int) * 1099511627776 ≤ (5126354646612 : Int) * 2750186775484213166611669975040000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2711923739449224467462342504873984 rfl
  have hBridge85 : (rup ((q11EdgeS000G029082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G029082F03LogValue.hi) - (1 : Rat))) + (q11EdgeS000G029082Y * q11EdgeS000G029082F03AtanValue.hi))) = N3.frac (5126354646612) 1099511627776 := root129_rup_cert (5126354646612 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS000G029082F03.g.lo = N3.frac (5126354646605) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (5126354646605 : Int) * 1099511627776 = (5126354646605 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS000G029082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G029082F03LogValue.lo) - (1 : Rat))) + (q11EdgeS000G029082Y * q11EdgeS000G029082F03AtanValue.lo))) = q11EdgeS000G029082F03.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS000G029082F03.g.hi = N3.frac (1281588661653) (274877906944) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (5126354646612 : Int) * 274877906944 = (1281588661653 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS000G029082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G029082F03LogValue.hi) - (1 : Rat))) + (q11EdgeS000G029082Y * q11EdgeS000G029082F03AtanValue.hi))) = q11EdgeS000G029082F03.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS000G029082F03.l.lo = N3.frac (1952571454773) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1952571454773 : Int) * 1099511627776 = (1952571454773 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G029082F03LogValue.lo) = q11EdgeS000G029082F03.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS000G029082F03.l.hi = N3.frac (976285727387) (549755813888) := rfl
  have hInt102 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (976285727387 : Int) * 549755813888 = (976285727387 : Int) * 549755813888 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G029082F03LogValue.hi) = q11EdgeS000G029082F03.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS000G029082F03.a.lo = N3.frac (1717464735963) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1717464735963 : Int) * 1099511627776 = (1717464735963 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS000G029082F03AtanValue.lo = q11EdgeS000G029082F03.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS000G029082F03.a.hi = N3.frac (1717464735965) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1717464735965 : Int) * 1099511627776 = (1717464735965 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS000G029082F03AtanValue.hi = q11EdgeS000G029082F03.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS000G029082F03_exact : edge (q11EdgeS000G029082X + frequencyEdge 3) q11EdgeS000G029082Y = q11EdgeS000G029082F03 := by
  rw [q11EdgeS000G029082F03U_exact]
  exact q11EdgeS000G029082F03AtU_exact

end Li2Lean.P0.Q11Data
end
