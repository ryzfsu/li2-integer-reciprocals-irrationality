/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S002G027.Coordinates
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
def q11EdgeS002G027082P06U : Rat := ((6992725417992734409489 : Rat) / 5034145872028573805000)
def q11EdgeS002G027082P06LogArgument : Rat := ((49793530608966881619116454171609473533241121 : Rat) / 25342624660862329788976982382332178025000000)
def q11EdgeS002G027082P06AtanArgument : Rat := ((2330908472664244803163 : Rat) / 315404825850000000000)
theorem q11EdgeS002G027082P06U_exact : q11EdgeS002G027082X - pinnedEdge 6 = q11EdgeS002G027082P06U := by
  have hBridge1 : q11EdgeS002G027082X = N3.frac (12026871290021308214489) (5034145872028573805000) := rfl
  have hBridge2 : pinnedEdge 6 = N3.frac (32) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5034145872028573805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5034145872028573805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12026871290021308214489 : Int) * 32 - (32 : Int) * 5034145872028573805000) * (5034145872028573805000 : Int) = (6992725417992734409489 : Int) * 5034145872028573805000 * 32 := rfl
  have hBridge7 : (q11EdgeS002G027082X - pinnedEdge 6) = N3.frac (6992725417992734409489) (5034145872028573805000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS002G027082P06U = N3.frac (6992725417992734409489) (5034145872028573805000) := rfl
  have hInt9 : (5034145872028573805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5034145872028573805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (6992725417992734409489 : Int) * 5034145872028573805000 = (6992725417992734409489 : Int) * 5034145872028573805000 := rfl
  have hBridge12 : (q11EdgeS002G027082X - pinnedEdge 6) = q11EdgeS002G027082P06U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS002G027082P06LogArgument_exact : q11EdgeS002G027082P06U ^ 2 + q11EdgeS002G027082Y ^ 2 = q11EdgeS002G027082P06LogArgument := by
  have hBridge1 : q11EdgeS002G027082P06U = N3.frac (6992725417992734409489) (5034145872028573805000) := rfl
  have hInt2 : (5034145872028573805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5034145872028573805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (25342624660862329788976982382332178025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (6992725417992734409489 : Int) * (6992725417992734409489 : Int) * (25342624660862329788976982382332178025000000 : Int) = (48898208771441662165113954171609473533241121 : Int) * 5034145872028573805000 * 5034145872028573805000 := rfl
  have hBridge6 : (q11EdgeS002G027082P06U * q11EdgeS002G027082P06U) = N3.frac (48898208771441662165113954171609473533241121) (25342624660862329788976982382332178025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G027082P06U ^ 2) = (q11EdgeS002G027082P06U * q11EdgeS002G027082P06U) := pow_two q11EdgeS002G027082P06U
  have hBridge8 : (q11EdgeS002G027082P06U ^ 2) = N3.frac (48898208771441662165113954171609473533241121) (25342624660862329788976982382332178025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G027082Y = N3.frac (189242895510000000) (1006829174405714761) := rfl
  have hInt10 : (1006829174405714761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1006829174405714761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1013704986434493191559079295293287121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (189242895510000000 : Int) * (189242895510000000 : Int) * (1013704986434493191559079295293287121 : Int) = (35812873501008778160100000000000000 : Int) * 1006829174405714761 * 1006829174405714761 := rfl
  have hBridge14 : (q11EdgeS002G027082Y * q11EdgeS002G027082Y) = N3.frac (35812873501008778160100000000000000) (1013704986434493191559079295293287121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS002G027082Y ^ 2) = (q11EdgeS002G027082Y * q11EdgeS002G027082Y) := pow_two q11EdgeS002G027082Y
  have hBridge16 : (q11EdgeS002G027082Y ^ 2) = N3.frac (35812873501008778160100000000000000) (1013704986434493191559079295293287121) := hBridge15.trans hBridge14
  have hInt17 : (25342624660862329788976982382332178025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1013704986434493191559079295293287121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (25342624660862329788976982382332178025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((48898208771441662165113954171609473533241121 : Int) * 1013704986434493191559079295293287121 + (35812873501008778160100000000000000 : Int) * 25342624660862329788976982382332178025000000) * (25342624660862329788976982382332178025000000 : Int) = (49793530608966881619116454171609473533241121 : Int) * 25342624660862329788976982382332178025000000 * 1013704986434493191559079295293287121 := rfl
  have hBridge21 : ((q11EdgeS002G027082P06U ^ 2) + (q11EdgeS002G027082Y ^ 2)) = N3.frac (49793530608966881619116454171609473533241121) (25342624660862329788976982382332178025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS002G027082P06LogArgument = N3.frac (49793530608966881619116454171609473533241121) (25342624660862329788976982382332178025000000) := rfl
  have hInt23 : (25342624660862329788976982382332178025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (25342624660862329788976982382332178025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (49793530608966881619116454171609473533241121 : Int) * 25342624660862329788976982382332178025000000 = (49793530608966881619116454171609473533241121 : Int) * 25342624660862329788976982382332178025000000 := rfl
  have hBridge26 : ((q11EdgeS002G027082P06U ^ 2) + (q11EdgeS002G027082Y ^ 2)) = q11EdgeS002G027082P06LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS002G027082P06AtanArgument_exact : q11EdgeS002G027082P06U / q11EdgeS002G027082Y = q11EdgeS002G027082P06AtanArgument := by
  have hBridge1 : q11EdgeS002G027082P06U = N3.frac (6992725417992734409489) (5034145872028573805000) := rfl
  have hBridge2 : q11EdgeS002G027082Y = N3.frac (189242895510000000) (1006829174405714761) := rfl
  have hInt3 : (5034145872028573805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1006829174405714761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (315404825850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (189242895510000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (6992725417992734409489 : Int) * 1006829174405714761 * (315404825850000000000 : Int) = (2330908472664244803163 : Int) * 5034145872028573805000 * (189242895510000000 : Int) := rfl
  have hBridge8 : (q11EdgeS002G027082P06U / q11EdgeS002G027082Y) = N3.frac (2330908472664244803163) (315404825850000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS002G027082P06AtanArgument = N3.frac (2330908472664244803163) (315404825850000000000) := rfl
  have hInt10 : (315404825850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (315404825850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (2330908472664244803163 : Int) * 315404825850000000000 = (2330908472664244803163 : Int) * 315404825850000000000 := rfl
  have hBridge13 : (q11EdgeS002G027082P06U / q11EdgeS002G027082Y) = q11EdgeS002G027082P06AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS002G027082P06LogK : Int := 1
def q11EdgeS002G027082P06LogDown : Rat := ((540083817533 : Rat) / 549755813888)
def q11EdgeS002G027082P06LogUp : Rat := ((1080167635067 : Rat) / 1099511627776)
def q11EdgeS002G027082P06LogY : Rat := ((-9671996355 : Rat) / 1089839631421)
theorem q11EdgeS002G027082P06LogK_exact : logRed q11EdgeS002G027082P06LogArgument = q11EdgeS002G027082P06LogK := by
  have hBridge1 : q11EdgeS002G027082P06LogArgument = N3.frac (49793530608966881619116454171609473533241121) (25342624660862329788976982382332178025000000) := rfl
  have hInt2 : (25342624660862329788976982382332178025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (1152056355507056972207172076916832922845281 : Int) * 49793530608966881619116454171609473533241121 + (-2263575859598574188352543857151440701275566 : Int) * 25342624660862329788976982382332178025000000 = 1 := rfl
  have hBridge4 : q11EdgeS002G027082P06LogArgument.num = (49793530608966881619116454171609473533241121 : Int) ∧ q11EdgeS002G027082P06LogArgument.den = (25342624660862329788976982382332178025000000 : Nat) := N3.canonical hInt2 (1152056355507056972207172076916832922845281) (-2263575859598574188352543857151440701275566) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 145 ≤ 49793530608966881619116454171609473533241121 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (49793530608966881619116454171609473533241121 : Nat) < 2 ^ (145 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 49793530608966881619116454171609473533241121 = 145 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 25342624660862329788976982382332178025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (25342624660862329788976982382332178025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 25342624660862329788976982382332178025000000 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (25342624660862329788976982382332178025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (50685249321724659577953964764664356050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (49793530608966881619116454171609473533241121 : Int) * 1 * (50685249321724659577953964764664356050000000 : Int) = (49793530608966881619116454171609473533241121 : Int) * 25342624660862329788976982382332178025000000 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS002G027082P06LogArgument / pow2z (1 : Int)) = N3.frac (49793530608966881619116454171609473533241121) (50685249321724659577953964764664356050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (50685249321724659577953964764664356050000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 50685249321724659577953964764664356049999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (49793530608966881619116454171609473533241121 : Int) * 3 ≤ (4 : Int) * 50685249321724659577953964764664356050000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 53360405459997993454466496543829003600276637 rfl
  have hBridge42 : (q11EdgeS002G027082P06LogArgument / pow2z (1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (50685249321724659577953964764664356050000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 50685249321724659577953964764664356049999999 rfl
  have hInt45 : (2 : Int) * 50685249321724659577953964764664356050000000 ≤ (49793530608966881619116454171609473533241121 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 48010093183451325701441432985499708499723363 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS002G027082P06LogArgument / pow2z (1 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (145 : Int) - 144 = 1 := rfl
  have he : (Nat.log2 q11EdgeS002G027082P06LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS002G027082P06LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 49793530608966881619116454171609473533241121 : Int) - (Nat.log2 25342624660862329788976982382332178025000000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS002G027082P06LogArgument (1) he hBridge42 hBridge46
theorem q11EdgeS002G027082P06LogDown_exact : rdn (q11EdgeS002G027082P06LogArgument / pow2z q11EdgeS002G027082P06LogK) = q11EdgeS002G027082P06LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G027082P06LogK = pow2z (1 : Int) := by simp only [q11EdgeS002G027082P06LogK]
  have hBridge8 : pow2z q11EdgeS002G027082P06LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G027082P06LogArgument = N3.frac (49793530608966881619116454171609473533241121) (25342624660862329788976982382332178025000000) := rfl
  have hInt10 : (25342624660862329788976982382332178025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (50685249321724659577953964764664356050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (49793530608966881619116454171609473533241121 : Int) * 1 * (50685249321724659577953964764664356050000000 : Int) = (49793530608966881619116454171609473533241121 : Int) * 25342624660862329788976982382332178025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS002G027082P06LogArgument / pow2z q11EdgeS002G027082P06LogK) = N3.frac (49793530608966881619116454171609473533241121) (50685249321724659577953964764664356050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (50685249321724659577953964764664356050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1080167635066 : Int) * 50685249321724659577953964764664356050000000 ≤ (49793530608966881619116454171609473533241121 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1350437976967174265847172522045746508976896 rfl
  have hInt18 : (49793530608966881619116454171609473533241121 : Int) * 1099511627776 < ((1080167635066 : Int)+1) * 50685249321724659577953964764664356050000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 49334811344757485312106792242618609541023103 rfl
  have hBridge19 : (rdn (q11EdgeS002G027082P06LogArgument / pow2z q11EdgeS002G027082P06LogK)) = N3.frac (1080167635066) 1099511627776 := root129_rdn_cert (1080167635066 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G027082P06LogDown = N3.frac (540083817533) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1080167635066 : Int) * 549755813888 = (540083817533 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS002G027082P06LogArgument / pow2z q11EdgeS002G027082P06LogK)) = q11EdgeS002G027082P06LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G027082P06LogUp_exact : rup (q11EdgeS002G027082P06LogArgument / pow2z q11EdgeS002G027082P06LogK) = q11EdgeS002G027082P06LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G027082P06LogK = pow2z (1 : Int) := by simp only [q11EdgeS002G027082P06LogK]
  have hBridge8 : pow2z q11EdgeS002G027082P06LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G027082P06LogArgument = N3.frac (49793530608966881619116454171609473533241121) (25342624660862329788976982382332178025000000) := rfl
  have hInt10 : (25342624660862329788976982382332178025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (50685249321724659577953964764664356050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (49793530608966881619116454171609473533241121 : Int) * 1 * (50685249321724659577953964764664356050000000 : Int) = (49793530608966881619116454171609473533241121 : Int) * 25342624660862329788976982382332178025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS002G027082P06LogArgument / pow2z q11EdgeS002G027082P06LogK) = N3.frac (49793530608966881619116454171609473533241121) (50685249321724659577953964764664356050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (50685249321724659577953964764664356050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1080167635067 : Int)-1) * 50685249321724659577953964764664356050000000 < (49793530608966881619116454171609473533241121 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1350437976967174265847172522045746508976895 rfl
  have hInt18 : (49793530608966881619116454171609473533241121 : Int) * 1099511627776 ≤ (1080167635067 : Int) * 50685249321724659577953964764664356050000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 49334811344757485312106792242618609541023104 rfl
  have hBridge19 : (rup (q11EdgeS002G027082P06LogArgument / pow2z q11EdgeS002G027082P06LogK)) = N3.frac (1080167635067) 1099511627776 := root129_rup_cert (1080167635067 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G027082P06LogUp = N3.frac (1080167635067) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1080167635067 : Int) * 1099511627776 = (1080167635067 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS002G027082P06LogArgument / pow2z q11EdgeS002G027082P06LogK)) = q11EdgeS002G027082P06LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G027082P06LogY_exact : logCoordinate q11EdgeS002G027082P06LogDown = q11EdgeS002G027082P06LogY := by
  have hBridge1 : q11EdgeS002G027082P06LogDown = N3.frac (540083817533) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((540083817533 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-9671996355 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS002G027082P06LogDown - (1 : Rat)) = N3.frac (-9671996355) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((540083817533 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (1089839631421 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS002G027082P06LogDown + (1 : Rat)) = N3.frac (1089839631421) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1089839631421 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1089839631421 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-9671996355 : Int) * 549755813888 * (1089839631421 : Int) = (-9671996355 : Int) * 549755813888 * (1089839631421 : Int) := rfl
  have hBridge19 : ((q11EdgeS002G027082P06LogDown - (1 : Rat)) / (q11EdgeS002G027082P06LogDown + (1 : Rat))) = N3.frac (-9671996355) (1089839631421) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS002G027082P06LogDown = ((q11EdgeS002G027082P06LogDown - (1 : Rat)) / (q11EdgeS002G027082P06LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS002G027082P06LogDown = N3.frac (-9671996355) (1089839631421) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS002G027082P06LogY = N3.frac (-9671996355) (1089839631421) := rfl
  have hInt23 : (1089839631421 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1089839631421 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-9671996355 : Int) * 1089839631421 = (-9671996355 : Int) * 1089839631421 := rfl
  have hBridge26 : logCoordinate q11EdgeS002G027082P06LogDown = q11EdgeS002G027082P06LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS002G027082P06LogH0 : Rat := ((26003395090752936572317420780844235748947405144608866287425980755026464604466130294798544497829572951443122986264650329636 : Rat) / 26002712398497074039106823016615212971906798450420523609484989710754455646610686595172162832781850694714460676323219734211)
def q11EdgeS002G027082P06LogH1 : Rat := ((21893438864964834069460162820848997426419888668378236307125215727696633098631279070833632137921611 : Rat) / 65677212768284804467476644576920642164116157215477534226707388031026912992134167340456105698072513)
def q11EdgeS002G027082P06LogH2 : Rat := ((18432858898619297178599271797657791685959064012201744516217822320874493856 : Rat) / 92159109551199220319686818786173340922355790070053759600048102660016698655)
def q11EdgeS002G027082P06LogH3 : Rat := ((15519212398648788715558421319172382249454884383591 : Rat) / 108627832041494641389885690367600852903243559078237)
def q11EdgeS002G027082P06LogH4 : Rat := ((13066096571995892634845876 : Rat) / 117587291799370251917444859)
def q11EdgeS002G027082P06LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G027082P06LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G027082P06LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G027082P06LogP1 : Rat := ((93547513491133286025 : Rat) / 1187750422215861130479241)
def q11EdgeS002G027082P06LogP2 : Rat := ((8751137280373764159524716291714460300625 : Rat) / 1410751065473956381686827147631179907834331936081)
def q11EdgeS002G027082P06LogP3 : Rat := ((818647132798524156537921002986216481816276464080365611265625 : Rat) / 1675620173658167642176123977930424380406468910364613810909965502909394521)
def q11EdgeS002G027082P06LogP4 : Rat := ((76582403699947521340828923290636754872006724631594555198281843484919165375390625 : Rat) / 1990218568735903165681110441724867944367156279256894976566890546394754939155580828498669869638561)
def q11EdgeS002G027082P06LogP5 : Rat := ((7164093443304256432797315408481967697759947943492602817352829761099848151746591594581625324228515625 : Rat) / 2363882945317915821736983910601382997446072586401865782680453610068586876964607872288378439343804608610405516029383612201)
def q11EdgeS002G027082P06LogP6 : Rat := ((670183128039244445802616985249057282837892753481944792580613504629943111674924390795641697519914510974097551914306640625 : Rat) / 2807702966370227886325502557946130135059485056433461276607851720847941216797922888682674465848766024070298878218442278675017308462627478824819441)
theorem q11EdgeS002G027082P06LogH6_exact : hsum (q11EdgeS002G027082P06LogY ^ 2) 6 0 = q11EdgeS002G027082P06LogH6 := by
  have hBridge1 : q11EdgeS002G027082P06LogY = N3.frac (-9671996355) (1089839631421) := rfl
  have hInt2 : (1089839631421 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1089839631421 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1187750422215861130479241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-9671996355 : Int) * (-9671996355 : Int) * (1187750422215861130479241 : Int) = (93547513491133286025 : Int) * 1089839631421 * 1089839631421 := rfl
  have hBridge6 : (q11EdgeS002G027082P06LogY * q11EdgeS002G027082P06LogY) = N3.frac (93547513491133286025) (1187750422215861130479241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G027082P06LogY ^ 2) = (q11EdgeS002G027082P06LogY * q11EdgeS002G027082P06LogY) := pow_two q11EdgeS002G027082P06LogY
  have hBridge8 : (q11EdgeS002G027082P06LogY ^ 2) = N3.frac (93547513491133286025) (1187750422215861130479241) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G027082P06LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS002G027082P06LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS002G027082P06LogH5_exact : hsum (q11EdgeS002G027082P06LogY ^ 2) 5 1 = q11EdgeS002G027082P06LogH5 := by
  have hBridge1 : q11EdgeS002G027082P06LogY = N3.frac (-9671996355) (1089839631421) := rfl
  have hInt2 : (1089839631421 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1089839631421 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1187750422215861130479241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-9671996355 : Int) * (-9671996355 : Int) * (1187750422215861130479241 : Int) = (93547513491133286025 : Int) * 1089839631421 * 1089839631421 := rfl
  have hBridge6 : (q11EdgeS002G027082P06LogY * q11EdgeS002G027082P06LogY) = N3.frac (93547513491133286025) (1187750422215861130479241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G027082P06LogY ^ 2) = (q11EdgeS002G027082P06LogY * q11EdgeS002G027082P06LogY) := pow_two q11EdgeS002G027082P06LogY
  have hBridge8 : (q11EdgeS002G027082P06LogY ^ 2) = N3.frac (93547513491133286025) (1187750422215861130479241) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G027082P06LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G027082P06LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (1187750422215861130479241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (93547513491133286025 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1187750422215861130479241 * 1 := rfl
  have hBridge23 : ((q11EdgeS002G027082P06LogY ^ 2) * q11EdgeS002G027082P06LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G027082P06LogY ^ 2) * q11EdgeS002G027082P06LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G027082P06LogY ^ 2) * q11EdgeS002G027082P06LogH6)) = q11EdgeS002G027082P06LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G027082P06LogY ^ 2) 5 0 q11EdgeS002G027082P06LogH6 q11EdgeS002G027082P06LogH5 q11EdgeS002G027082P06LogH6_exact hBridge32
theorem q11EdgeS002G027082P06LogH4_exact : hsum (q11EdgeS002G027082P06LogY ^ 2) 4 2 = q11EdgeS002G027082P06LogH4 := by
  have hBridge1 : q11EdgeS002G027082P06LogY = N3.frac (-9671996355) (1089839631421) := rfl
  have hInt2 : (1089839631421 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1089839631421 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1187750422215861130479241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-9671996355 : Int) * (-9671996355 : Int) * (1187750422215861130479241 : Int) = (93547513491133286025 : Int) * 1089839631421 * 1089839631421 := rfl
  have hBridge6 : (q11EdgeS002G027082P06LogY * q11EdgeS002G027082P06LogY) = N3.frac (93547513491133286025) (1187750422215861130479241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G027082P06LogY ^ 2) = (q11EdgeS002G027082P06LogY * q11EdgeS002G027082P06LogY) := pow_two q11EdgeS002G027082P06LogY
  have hBridge8 : (q11EdgeS002G027082P06LogY ^ 2) = N3.frac (93547513491133286025) (1187750422215861130479241) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G027082P06LogH4 = N3.frac (13066096571995892634845876) (117587291799370251917444859) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G027082P06LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (1187750422215861130479241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (13065254644374472435271651 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (93547513491133286025 : Int) * (1 : Int) * (13065254644374472435271651 : Int) = (93547513491133286025 : Int) * 1187750422215861130479241 * 11 := rfl
  have hBridge23 : ((q11EdgeS002G027082P06LogY ^ 2) * q11EdgeS002G027082P06LogH5) = N3.frac (93547513491133286025) (13065254644374472435271651) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (13065254644374472435271651 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (117587291799370251917444859 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 13065254644374472435271651 + (93547513491133286025 : Int) * 9) * (117587291799370251917444859 : Int) = (13066096571995892634845876 : Int) * 9 * 13065254644374472435271651 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G027082P06LogY ^ 2) * q11EdgeS002G027082P06LogH5)) = N3.frac (13066096571995892634845876) (117587291799370251917444859) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (117587291799370251917444859 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (117587291799370251917444859 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (13066096571995892634845876 : Int) * 117587291799370251917444859 = (13066096571995892634845876 : Int) * 117587291799370251917444859 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G027082P06LogY ^ 2) * q11EdgeS002G027082P06LogH5)) = q11EdgeS002G027082P06LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G027082P06LogY ^ 2) 4 1 q11EdgeS002G027082P06LogH5 q11EdgeS002G027082P06LogH4 q11EdgeS002G027082P06LogH5_exact hBridge32
theorem q11EdgeS002G027082P06LogH3_exact : hsum (q11EdgeS002G027082P06LogY ^ 2) 3 3 = q11EdgeS002G027082P06LogH3 := by
  have hBridge1 : q11EdgeS002G027082P06LogY = N3.frac (-9671996355) (1089839631421) := rfl
  have hInt2 : (1089839631421 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1089839631421 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1187750422215861130479241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-9671996355 : Int) * (-9671996355 : Int) * (1187750422215861130479241 : Int) = (93547513491133286025 : Int) * 1089839631421 * 1089839631421 := rfl
  have hBridge6 : (q11EdgeS002G027082P06LogY * q11EdgeS002G027082P06LogY) = N3.frac (93547513491133286025) (1187750422215861130479241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G027082P06LogY ^ 2) = (q11EdgeS002G027082P06LogY * q11EdgeS002G027082P06LogY) := pow_two q11EdgeS002G027082P06LogY
  have hBridge8 : (q11EdgeS002G027082P06LogY ^ 2) = N3.frac (93547513491133286025) (1187750422215861130479241) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G027082P06LogH3 = N3.frac (15519212398648788715558421319172382249454884383591) (108627832041494641389885690367600852903243559078237) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G027082P06LogH4 = N3.frac (13066096571995892634845876) (117587291799370251917444859) := rfl
  have hInt19 : (1187750422215861130479241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (117587291799370251917444859 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (15518261720213520198555098623942978986177651296891 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (93547513491133286025 : Int) * (13066096571995892634845876 : Int) * (15518261720213520198555098623942978986177651296891 : Int) = (135811205038359571903242175629037611033298100 : Int) * 1187750422215861130479241 * 117587291799370251917444859 := rfl
  have hBridge23 : ((q11EdgeS002G027082P06LogY ^ 2) * q11EdgeS002G027082P06LogH4) = N3.frac (135811205038359571903242175629037611033298100) (15518261720213520198555098623942978986177651296891) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (15518261720213520198555098623942978986177651296891 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (108627832041494641389885690367600852903243559078237 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 15518261720213520198555098623942978986177651296891 + (135811205038359571903242175629037611033298100 : Int) * 7) * (108627832041494641389885690367600852903243559078237 : Int) = (15519212398648788715558421319172382249454884383591 : Int) * 7 * 15518261720213520198555098623942978986177651296891 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G027082P06LogY ^ 2) * q11EdgeS002G027082P06LogH4)) = N3.frac (15519212398648788715558421319172382249454884383591) (108627832041494641389885690367600852903243559078237) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (108627832041494641389885690367600852903243559078237 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (108627832041494641389885690367600852903243559078237 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (15519212398648788715558421319172382249454884383591 : Int) * 108627832041494641389885690367600852903243559078237 = (15519212398648788715558421319172382249454884383591 : Int) * 108627832041494641389885690367600852903243559078237 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G027082P06LogY ^ 2) * q11EdgeS002G027082P06LogH4)) = q11EdgeS002G027082P06LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G027082P06LogY ^ 2) 3 2 q11EdgeS002G027082P06LogH4 q11EdgeS002G027082P06LogH3 q11EdgeS002G027082P06LogH4_exact hBridge32
theorem q11EdgeS002G027082P06LogH2_exact : hsum (q11EdgeS002G027082P06LogY ^ 2) 2 4 = q11EdgeS002G027082P06LogH2 := by
  have hBridge1 : q11EdgeS002G027082P06LogY = N3.frac (-9671996355) (1089839631421) := rfl
  have hInt2 : (1089839631421 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1089839631421 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1187750422215861130479241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-9671996355 : Int) * (-9671996355 : Int) * (1187750422215861130479241 : Int) = (93547513491133286025 : Int) * 1089839631421 * 1089839631421 := rfl
  have hBridge6 : (q11EdgeS002G027082P06LogY * q11EdgeS002G027082P06LogY) = N3.frac (93547513491133286025) (1187750422215861130479241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G027082P06LogY ^ 2) = (q11EdgeS002G027082P06LogY * q11EdgeS002G027082P06LogY) := pow_two q11EdgeS002G027082P06LogY
  have hBridge8 : (q11EdgeS002G027082P06LogY ^ 2) = N3.frac (93547513491133286025) (1187750422215861130479241) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G027082P06LogH2 = N3.frac (18432858898619297178599271797657791685959064012201744516217822320874493856) (92159109551199220319686818786173340922355790070053759600048102660016698655) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G027082P06LogH3 = N3.frac (15519212398648788715558421319172382249454884383591) (108627832041494641389885690367600852903243559078237) := rfl
  have hInt19 : (1187750422215861130479241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (108627832041494641389885690367600852903243559078237 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (18431821910239844063937363757234668184471158014010751920009620532003339731 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (93547513491133286025 : Int) * (15519212398648788715558421319172382249454884383591 : Int) * (18431821910239844063937363757234668184471158014010751920009620532003339731 : Int) = (207397675890622932381608084624700297581199638198519241640357774230825 : Int) * 1187750422215861130479241 * 108627832041494641389885690367600852903243559078237 := rfl
  have hBridge23 : ((q11EdgeS002G027082P06LogY ^ 2) * q11EdgeS002G027082P06LogH3) = N3.frac (207397675890622932381608084624700297581199638198519241640357774230825) (18431821910239844063937363757234668184471158014010751920009620532003339731) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (18431821910239844063937363757234668184471158014010751920009620532003339731 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (92159109551199220319686818786173340922355790070053759600048102660016698655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 18431821910239844063937363757234668184471158014010751920009620532003339731 + (207397675890622932381608084624700297581199638198519241640357774230825 : Int) * 5) * (92159109551199220319686818786173340922355790070053759600048102660016698655 : Int) = (18432858898619297178599271797657791685959064012201744516217822320874493856 : Int) * 5 * 18431821910239844063937363757234668184471158014010751920009620532003339731 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G027082P06LogY ^ 2) * q11EdgeS002G027082P06LogH3)) = N3.frac (18432858898619297178599271797657791685959064012201744516217822320874493856) (92159109551199220319686818786173340922355790070053759600048102660016698655) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (92159109551199220319686818786173340922355790070053759600048102660016698655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (92159109551199220319686818786173340922355790070053759600048102660016698655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (18432858898619297178599271797657791685959064012201744516217822320874493856 : Int) * 92159109551199220319686818786173340922355790070053759600048102660016698655 = (18432858898619297178599271797657791685959064012201744516217822320874493856 : Int) * 92159109551199220319686818786173340922355790070053759600048102660016698655 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G027082P06LogY ^ 2) * q11EdgeS002G027082P06LogH3)) = q11EdgeS002G027082P06LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G027082P06LogY ^ 2) 2 3 q11EdgeS002G027082P06LogH3 q11EdgeS002G027082P06LogH2 q11EdgeS002G027082P06LogH3_exact hBridge32
theorem q11EdgeS002G027082P06LogH1_exact : hsum (q11EdgeS002G027082P06LogY ^ 2) 1 5 = q11EdgeS002G027082P06LogH1 := by
  have hBridge1 : q11EdgeS002G027082P06LogY = N3.frac (-9671996355) (1089839631421) := rfl
  have hInt2 : (1089839631421 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1089839631421 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1187750422215861130479241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-9671996355 : Int) * (-9671996355 : Int) * (1187750422215861130479241 : Int) = (93547513491133286025 : Int) * 1089839631421 * 1089839631421 := rfl
  have hBridge6 : (q11EdgeS002G027082P06LogY * q11EdgeS002G027082P06LogY) = N3.frac (93547513491133286025) (1187750422215861130479241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G027082P06LogY ^ 2) = (q11EdgeS002G027082P06LogY * q11EdgeS002G027082P06LogY) := pow_two q11EdgeS002G027082P06LogY
  have hBridge8 : (q11EdgeS002G027082P06LogY ^ 2) = N3.frac (93547513491133286025) (1187750422215861130479241) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G027082P06LogH1 = N3.frac (21893438864964834069460162820848997426419888668378236307125215727696633098631279070833632137921611) (65677212768284804467476644576920642164116157215477534226707388031026912992134167340456105698072513) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G027082P06LogH2 = N3.frac (18432858898619297178599271797657791685959064012201744516217822320874493856) (92159109551199220319686818786173340922355790070053759600048102660016698655) := rfl
  have hInt19 : (1187750422215861130479241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (92159109551199220319686818786173340922355790070053759600048102660016698655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (21892404256094934822492214858973547388038719071825844742235796010342304330711389113485368566024171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (93547513491133286025 : Int) * (18432858898619297178599271797657791685959064012201744516217822320874493856 : Int) * (21892404256094934822492214858973547388038719071825844742235796010342304330711389113485368566024171 : Int) = (344869623299748989315987291816679460389865517463854963139905784776255973296652449421190632480 : Int) * 1187750422215861130479241 * 92159109551199220319686818786173340922355790070053759600048102660016698655 := rfl
  have hBridge23 : ((q11EdgeS002G027082P06LogY ^ 2) * q11EdgeS002G027082P06LogH2) = N3.frac (344869623299748989315987291816679460389865517463854963139905784776255973296652449421190632480) (21892404256094934822492214858973547388038719071825844742235796010342304330711389113485368566024171) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (21892404256094934822492214858973547388038719071825844742235796010342304330711389113485368566024171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (65677212768284804467476644576920642164116157215477534226707388031026912992134167340456105698072513 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 21892404256094934822492214858973547388038719071825844742235796010342304330711389113485368566024171 + (344869623299748989315987291816679460389865517463854963139905784776255973296652449421190632480 : Int) * 3) * (65677212768284804467476644576920642164116157215477534226707388031026912992134167340456105698072513 : Int) = (21893438864964834069460162820848997426419888668378236307125215727696633098631279070833632137921611 : Int) * 3 * 21892404256094934822492214858973547388038719071825844742235796010342304330711389113485368566024171 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G027082P06LogY ^ 2) * q11EdgeS002G027082P06LogH2)) = N3.frac (21893438864964834069460162820848997426419888668378236307125215727696633098631279070833632137921611) (65677212768284804467476644576920642164116157215477534226707388031026912992134167340456105698072513) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (65677212768284804467476644576920642164116157215477534226707388031026912992134167340456105698072513 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (65677212768284804467476644576920642164116157215477534226707388031026912992134167340456105698072513 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (21893438864964834069460162820848997426419888668378236307125215727696633098631279070833632137921611 : Int) * 65677212768284804467476644576920642164116157215477534226707388031026912992134167340456105698072513 = (21893438864964834069460162820848997426419888668378236307125215727696633098631279070833632137921611 : Int) * 65677212768284804467476644576920642164116157215477534226707388031026912992134167340456105698072513 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G027082P06LogY ^ 2) * q11EdgeS002G027082P06LogH2)) = q11EdgeS002G027082P06LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G027082P06LogY ^ 2) 1 4 q11EdgeS002G027082P06LogH2 q11EdgeS002G027082P06LogH1 q11EdgeS002G027082P06LogH2_exact hBridge32
theorem q11EdgeS002G027082P06LogH0_exact : hsum (q11EdgeS002G027082P06LogY ^ 2) 0 6 = q11EdgeS002G027082P06LogH0 := by
  have hBridge1 : q11EdgeS002G027082P06LogY = N3.frac (-9671996355) (1089839631421) := rfl
  have hInt2 : (1089839631421 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1089839631421 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1187750422215861130479241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-9671996355 : Int) * (-9671996355 : Int) * (1187750422215861130479241 : Int) = (93547513491133286025 : Int) * 1089839631421 * 1089839631421 := rfl
  have hBridge6 : (q11EdgeS002G027082P06LogY * q11EdgeS002G027082P06LogY) = N3.frac (93547513491133286025) (1187750422215861130479241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G027082P06LogY ^ 2) = (q11EdgeS002G027082P06LogY * q11EdgeS002G027082P06LogY) := pow_two q11EdgeS002G027082P06LogY
  have hBridge8 : (q11EdgeS002G027082P06LogY ^ 2) = N3.frac (93547513491133286025) (1187750422215861130479241) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G027082P06LogH0 = N3.frac (26003395090752936572317420780844235748947405144608866287425980755026464604466130294798544497829572951443122986264650329636) (26002712398497074039106823016615212971906798450420523609484989710754455646610686595172162832781850694714460676323219734211) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G027082P06LogH1 = N3.frac (21893438864964834069460162820848997426419888668378236307125215727696633098631279070833632137921611) (65677212768284804467476644576920642164116157215477534226707388031026912992134167340456105698072513) := rfl
  have hInt19 : (1187750422215861130479241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (65677212768284804467476644576920642164116157215477534226707388031026912992134167340456105698072513 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (26002712398497074039106823016615212971906798450420523609484989710754455646610686595172162832781850694714460676323219734211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (93547513491133286025 : Int) * (21893438864964834069460162820848997426419888668378236307125215727696633098631279070833632137921611 : Int) * (26002712398497074039106823016615212971906798450420523609484989710754455646610686595172162832781850694714460676323219734211 : Int) = (682692255862533210597764229022777040606694188342677940991044272008957855443699626381665047722256728662309941430595425 : Int) * 1187750422215861130479241 * 65677212768284804467476644576920642164116157215477534226707388031026912992134167340456105698072513 := rfl
  have hBridge23 : ((q11EdgeS002G027082P06LogY ^ 2) * q11EdgeS002G027082P06LogH1) = N3.frac (682692255862533210597764229022777040606694188342677940991044272008957855443699626381665047722256728662309941430595425) (26002712398497074039106823016615212971906798450420523609484989710754455646610686595172162832781850694714460676323219734211) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (26002712398497074039106823016615212971906798450420523609484989710754455646610686595172162832781850694714460676323219734211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (26002712398497074039106823016615212971906798450420523609484989710754455646610686595172162832781850694714460676323219734211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 26002712398497074039106823016615212971906798450420523609484989710754455646610686595172162832781850694714460676323219734211 + (682692255862533210597764229022777040606694188342677940991044272008957855443699626381665047722256728662309941430595425 : Int) * 1) * (26002712398497074039106823016615212971906798450420523609484989710754455646610686595172162832781850694714460676323219734211 : Int) = (26003395090752936572317420780844235748947405144608866287425980755026464604466130294798544497829572951443122986264650329636 : Int) * 1 * 26002712398497074039106823016615212971906798450420523609484989710754455646610686595172162832781850694714460676323219734211 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G027082P06LogY ^ 2) * q11EdgeS002G027082P06LogH1)) = N3.frac (26003395090752936572317420780844235748947405144608866287425980755026464604466130294798544497829572951443122986264650329636) (26002712398497074039106823016615212971906798450420523609484989710754455646610686595172162832781850694714460676323219734211) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (26002712398497074039106823016615212971906798450420523609484989710754455646610686595172162832781850694714460676323219734211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (26002712398497074039106823016615212971906798450420523609484989710754455646610686595172162832781850694714460676323219734211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (26003395090752936572317420780844235748947405144608866287425980755026464604466130294798544497829572951443122986264650329636 : Int) * 26002712398497074039106823016615212971906798450420523609484989710754455646610686595172162832781850694714460676323219734211 = (26003395090752936572317420780844235748947405144608866287425980755026464604466130294798544497829572951443122986264650329636 : Int) * 26002712398497074039106823016615212971906798450420523609484989710754455646610686595172162832781850694714460676323219734211 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G027082P06LogY ^ 2) * q11EdgeS002G027082P06LogH1)) = q11EdgeS002G027082P06LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G027082P06LogY ^ 2) 0 5 q11EdgeS002G027082P06LogH1 q11EdgeS002G027082P06LogH0 q11EdgeS002G027082P06LogH1_exact hBridge32
theorem q11EdgeS002G027082P06LogP0_exact : (q11EdgeS002G027082P06LogY ^ 2) ^ (0 : Nat) = q11EdgeS002G027082P06LogP0 := by
  have hBridge1 : q11EdgeS002G027082P06LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G027082P06LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS002G027082P06LogP1_exact : (q11EdgeS002G027082P06LogY ^ 2) ^ (1 : Nat) = q11EdgeS002G027082P06LogP1 := by
  have hBridge1 : q11EdgeS002G027082P06LogP1 = N3.frac (93547513491133286025) (1187750422215861130479241) := rfl
  have hBridge2 : q11EdgeS002G027082P06LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G027082P06LogY = N3.frac (-9671996355) (1089839631421) := rfl
  have hInt4 : (1089839631421 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1089839631421 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1187750422215861130479241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-9671996355 : Int) * (-9671996355 : Int) * (1187750422215861130479241 : Int) = (93547513491133286025 : Int) * 1089839631421 * 1089839631421 := rfl
  have hBridge8 : (q11EdgeS002G027082P06LogY * q11EdgeS002G027082P06LogY) = N3.frac (93547513491133286025) (1187750422215861130479241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G027082P06LogY ^ 2) = (q11EdgeS002G027082P06LogY * q11EdgeS002G027082P06LogY) := pow_two q11EdgeS002G027082P06LogY
  have hBridge10 : (q11EdgeS002G027082P06LogY ^ 2) = N3.frac (93547513491133286025) (1187750422215861130479241) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1187750422215861130479241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1187750422215861130479241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (93547513491133286025 : Int) * (1187750422215861130479241 : Int) = (93547513491133286025 : Int) * 1 * 1187750422215861130479241 := rfl
  have hBridge15 : (q11EdgeS002G027082P06LogP0 * (q11EdgeS002G027082P06LogY ^ 2)) = N3.frac (93547513491133286025) (1187750422215861130479241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1187750422215861130479241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1187750422215861130479241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (93547513491133286025 : Int) * 1187750422215861130479241 = (93547513491133286025 : Int) * 1187750422215861130479241 := rfl
  have hBridge19 : (q11EdgeS002G027082P06LogP0 * (q11EdgeS002G027082P06LogY ^ 2)) = q11EdgeS002G027082P06LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G027082P06LogY ^ 2) 0 q11EdgeS002G027082P06LogP0 q11EdgeS002G027082P06LogP1 q11EdgeS002G027082P06LogP0_exact hBridge19
theorem q11EdgeS002G027082P06LogP2_exact : (q11EdgeS002G027082P06LogY ^ 2) ^ (2 : Nat) = q11EdgeS002G027082P06LogP2 := by
  have hBridge1 : q11EdgeS002G027082P06LogP2 = N3.frac (8751137280373764159524716291714460300625) (1410751065473956381686827147631179907834331936081) := rfl
  have hBridge2 : q11EdgeS002G027082P06LogP1 = N3.frac (93547513491133286025) (1187750422215861130479241) := rfl
  have hBridge3 : q11EdgeS002G027082P06LogY = N3.frac (-9671996355) (1089839631421) := rfl
  have hInt4 : (1089839631421 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1089839631421 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1187750422215861130479241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-9671996355 : Int) * (-9671996355 : Int) * (1187750422215861130479241 : Int) = (93547513491133286025 : Int) * 1089839631421 * 1089839631421 := rfl
  have hBridge8 : (q11EdgeS002G027082P06LogY * q11EdgeS002G027082P06LogY) = N3.frac (93547513491133286025) (1187750422215861130479241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G027082P06LogY ^ 2) = (q11EdgeS002G027082P06LogY * q11EdgeS002G027082P06LogY) := pow_two q11EdgeS002G027082P06LogY
  have hBridge10 : (q11EdgeS002G027082P06LogY ^ 2) = N3.frac (93547513491133286025) (1187750422215861130479241) := hBridge9.trans hBridge8
  have hInt11 : (1187750422215861130479241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1187750422215861130479241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1410751065473956381686827147631179907834331936081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (93547513491133286025 : Int) * (93547513491133286025 : Int) * (1410751065473956381686827147631179907834331936081 : Int) = (8751137280373764159524716291714460300625 : Int) * 1187750422215861130479241 * 1187750422215861130479241 := rfl
  have hBridge15 : (q11EdgeS002G027082P06LogP1 * (q11EdgeS002G027082P06LogY ^ 2)) = N3.frac (8751137280373764159524716291714460300625) (1410751065473956381686827147631179907834331936081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1410751065473956381686827147631179907834331936081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1410751065473956381686827147631179907834331936081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8751137280373764159524716291714460300625 : Int) * 1410751065473956381686827147631179907834331936081 = (8751137280373764159524716291714460300625 : Int) * 1410751065473956381686827147631179907834331936081 := rfl
  have hBridge19 : (q11EdgeS002G027082P06LogP1 * (q11EdgeS002G027082P06LogY ^ 2)) = q11EdgeS002G027082P06LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G027082P06LogY ^ 2) 1 q11EdgeS002G027082P06LogP1 q11EdgeS002G027082P06LogP2 q11EdgeS002G027082P06LogP1_exact hBridge19
theorem q11EdgeS002G027082P06LogP3_exact : (q11EdgeS002G027082P06LogY ^ 2) ^ (3 : Nat) = q11EdgeS002G027082P06LogP3 := by
  have hBridge1 : q11EdgeS002G027082P06LogP3 = N3.frac (818647132798524156537921002986216481816276464080365611265625) (1675620173658167642176123977930424380406468910364613810909965502909394521) := rfl
  have hBridge2 : q11EdgeS002G027082P06LogP2 = N3.frac (8751137280373764159524716291714460300625) (1410751065473956381686827147631179907834331936081) := rfl
  have hBridge3 : q11EdgeS002G027082P06LogY = N3.frac (-9671996355) (1089839631421) := rfl
  have hInt4 : (1089839631421 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1089839631421 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1187750422215861130479241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-9671996355 : Int) * (-9671996355 : Int) * (1187750422215861130479241 : Int) = (93547513491133286025 : Int) * 1089839631421 * 1089839631421 := rfl
  have hBridge8 : (q11EdgeS002G027082P06LogY * q11EdgeS002G027082P06LogY) = N3.frac (93547513491133286025) (1187750422215861130479241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G027082P06LogY ^ 2) = (q11EdgeS002G027082P06LogY * q11EdgeS002G027082P06LogY) := pow_two q11EdgeS002G027082P06LogY
  have hBridge10 : (q11EdgeS002G027082P06LogY ^ 2) = N3.frac (93547513491133286025) (1187750422215861130479241) := hBridge9.trans hBridge8
  have hInt11 : (1410751065473956381686827147631179907834331936081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1187750422215861130479241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1675620173658167642176123977930424380406468910364613810909965502909394521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (8751137280373764159524716291714460300625 : Int) * (93547513491133286025 : Int) * (1675620173658167642176123977930424380406468910364613810909965502909394521 : Int) = (818647132798524156537921002986216481816276464080365611265625 : Int) * 1410751065473956381686827147631179907834331936081 * 1187750422215861130479241 := rfl
  have hBridge15 : (q11EdgeS002G027082P06LogP2 * (q11EdgeS002G027082P06LogY ^ 2)) = N3.frac (818647132798524156537921002986216481816276464080365611265625) (1675620173658167642176123977930424380406468910364613810909965502909394521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1675620173658167642176123977930424380406468910364613810909965502909394521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1675620173658167642176123977930424380406468910364613810909965502909394521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (818647132798524156537921002986216481816276464080365611265625 : Int) * 1675620173658167642176123977930424380406468910364613810909965502909394521 = (818647132798524156537921002986216481816276464080365611265625 : Int) * 1675620173658167642176123977930424380406468910364613810909965502909394521 := rfl
  have hBridge19 : (q11EdgeS002G027082P06LogP2 * (q11EdgeS002G027082P06LogY ^ 2)) = q11EdgeS002G027082P06LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G027082P06LogY ^ 2) 2 q11EdgeS002G027082P06LogP2 q11EdgeS002G027082P06LogP3 q11EdgeS002G027082P06LogP2_exact hBridge19
theorem q11EdgeS002G027082P06LogP4_exact : (q11EdgeS002G027082P06LogY ^ 2) ^ (4 : Nat) = q11EdgeS002G027082P06LogP4 := by
  have hBridge1 : q11EdgeS002G027082P06LogP4 = N3.frac (76582403699947521340828923290636754872006724631594555198281843484919165375390625) (1990218568735903165681110441724867944367156279256894976566890546394754939155580828498669869638561) := rfl
  have hBridge2 : q11EdgeS002G027082P06LogP3 = N3.frac (818647132798524156537921002986216481816276464080365611265625) (1675620173658167642176123977930424380406468910364613810909965502909394521) := rfl
  have hBridge3 : q11EdgeS002G027082P06LogY = N3.frac (-9671996355) (1089839631421) := rfl
  have hInt4 : (1089839631421 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1089839631421 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1187750422215861130479241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-9671996355 : Int) * (-9671996355 : Int) * (1187750422215861130479241 : Int) = (93547513491133286025 : Int) * 1089839631421 * 1089839631421 := rfl
  have hBridge8 : (q11EdgeS002G027082P06LogY * q11EdgeS002G027082P06LogY) = N3.frac (93547513491133286025) (1187750422215861130479241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G027082P06LogY ^ 2) = (q11EdgeS002G027082P06LogY * q11EdgeS002G027082P06LogY) := pow_two q11EdgeS002G027082P06LogY
  have hBridge10 : (q11EdgeS002G027082P06LogY ^ 2) = N3.frac (93547513491133286025) (1187750422215861130479241) := hBridge9.trans hBridge8
  have hInt11 : (1675620173658167642176123977930424380406468910364613810909965502909394521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1187750422215861130479241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1990218568735903165681110441724867944367156279256894976566890546394754939155580828498669869638561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (818647132798524156537921002986216481816276464080365611265625 : Int) * (93547513491133286025 : Int) * (1990218568735903165681110441724867944367156279256894976566890546394754939155580828498669869638561 : Int) = (76582403699947521340828923290636754872006724631594555198281843484919165375390625 : Int) * 1675620173658167642176123977930424380406468910364613810909965502909394521 * 1187750422215861130479241 := rfl
  have hBridge15 : (q11EdgeS002G027082P06LogP3 * (q11EdgeS002G027082P06LogY ^ 2)) = N3.frac (76582403699947521340828923290636754872006724631594555198281843484919165375390625) (1990218568735903165681110441724867944367156279256894976566890546394754939155580828498669869638561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1990218568735903165681110441724867944367156279256894976566890546394754939155580828498669869638561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1990218568735903165681110441724867944367156279256894976566890546394754939155580828498669869638561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (76582403699947521340828923290636754872006724631594555198281843484919165375390625 : Int) * 1990218568735903165681110441724867944367156279256894976566890546394754939155580828498669869638561 = (76582403699947521340828923290636754872006724631594555198281843484919165375390625 : Int) * 1990218568735903165681110441724867944367156279256894976566890546394754939155580828498669869638561 := rfl
  have hBridge19 : (q11EdgeS002G027082P06LogP3 * (q11EdgeS002G027082P06LogY ^ 2)) = q11EdgeS002G027082P06LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G027082P06LogY ^ 2) 3 q11EdgeS002G027082P06LogP3 q11EdgeS002G027082P06LogP4 q11EdgeS002G027082P06LogP3_exact hBridge19
theorem q11EdgeS002G027082P06LogP5_exact : (q11EdgeS002G027082P06LogY ^ 2) ^ (5 : Nat) = q11EdgeS002G027082P06LogP5 := by
  have hBridge1 : q11EdgeS002G027082P06LogP5 = N3.frac (7164093443304256432797315408481967697759947943492602817352829761099848151746591594581625324228515625) (2363882945317915821736983910601382997446072586401865782680453610068586876964607872288378439343804608610405516029383612201) := rfl
  have hBridge2 : q11EdgeS002G027082P06LogP4 = N3.frac (76582403699947521340828923290636754872006724631594555198281843484919165375390625) (1990218568735903165681110441724867944367156279256894976566890546394754939155580828498669869638561) := rfl
  have hBridge3 : q11EdgeS002G027082P06LogY = N3.frac (-9671996355) (1089839631421) := rfl
  have hInt4 : (1089839631421 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1089839631421 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1187750422215861130479241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-9671996355 : Int) * (-9671996355 : Int) * (1187750422215861130479241 : Int) = (93547513491133286025 : Int) * 1089839631421 * 1089839631421 := rfl
  have hBridge8 : (q11EdgeS002G027082P06LogY * q11EdgeS002G027082P06LogY) = N3.frac (93547513491133286025) (1187750422215861130479241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G027082P06LogY ^ 2) = (q11EdgeS002G027082P06LogY * q11EdgeS002G027082P06LogY) := pow_two q11EdgeS002G027082P06LogY
  have hBridge10 : (q11EdgeS002G027082P06LogY ^ 2) = N3.frac (93547513491133286025) (1187750422215861130479241) := hBridge9.trans hBridge8
  have hInt11 : (1990218568735903165681110441724867944367156279256894976566890546394754939155580828498669869638561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1187750422215861130479241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2363882945317915821736983910601382997446072586401865782680453610068586876964607872288378439343804608610405516029383612201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (76582403699947521340828923290636754872006724631594555198281843484919165375390625 : Int) * (93547513491133286025 : Int) * (2363882945317915821736983910601382997446072586401865782680453610068586876964607872288378439343804608610405516029383612201 : Int) = (7164093443304256432797315408481967697759947943492602817352829761099848151746591594581625324228515625 : Int) * 1990218568735903165681110441724867944367156279256894976566890546394754939155580828498669869638561 * 1187750422215861130479241 := rfl
  have hBridge15 : (q11EdgeS002G027082P06LogP4 * (q11EdgeS002G027082P06LogY ^ 2)) = N3.frac (7164093443304256432797315408481967697759947943492602817352829761099848151746591594581625324228515625) (2363882945317915821736983910601382997446072586401865782680453610068586876964607872288378439343804608610405516029383612201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2363882945317915821736983910601382997446072586401865782680453610068586876964607872288378439343804608610405516029383612201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2363882945317915821736983910601382997446072586401865782680453610068586876964607872288378439343804608610405516029383612201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (7164093443304256432797315408481967697759947943492602817352829761099848151746591594581625324228515625 : Int) * 2363882945317915821736983910601382997446072586401865782680453610068586876964607872288378439343804608610405516029383612201 = (7164093443304256432797315408481967697759947943492602817352829761099848151746591594581625324228515625 : Int) * 2363882945317915821736983910601382997446072586401865782680453610068586876964607872288378439343804608610405516029383612201 := rfl
  have hBridge19 : (q11EdgeS002G027082P06LogP4 * (q11EdgeS002G027082P06LogY ^ 2)) = q11EdgeS002G027082P06LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G027082P06LogY ^ 2) 4 q11EdgeS002G027082P06LogP4 q11EdgeS002G027082P06LogP5 q11EdgeS002G027082P06LogP4_exact hBridge19
theorem q11EdgeS002G027082P06LogP6_exact : (q11EdgeS002G027082P06LogY ^ 2) ^ (6 : Nat) = q11EdgeS002G027082P06LogP6 := by
  have hBridge1 : q11EdgeS002G027082P06LogP6 = N3.frac (670183128039244445802616985249057282837892753481944792580613504629943111674924390795641697519914510974097551914306640625) (2807702966370227886325502557946130135059485056433461276607851720847941216797922888682674465848766024070298878218442278675017308462627478824819441) := rfl
  have hBridge2 : q11EdgeS002G027082P06LogP5 = N3.frac (7164093443304256432797315408481967697759947943492602817352829761099848151746591594581625324228515625) (2363882945317915821736983910601382997446072586401865782680453610068586876964607872288378439343804608610405516029383612201) := rfl
  have hBridge3 : q11EdgeS002G027082P06LogY = N3.frac (-9671996355) (1089839631421) := rfl
  have hInt4 : (1089839631421 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1089839631421 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1187750422215861130479241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-9671996355 : Int) * (-9671996355 : Int) * (1187750422215861130479241 : Int) = (93547513491133286025 : Int) * 1089839631421 * 1089839631421 := rfl
  have hBridge8 : (q11EdgeS002G027082P06LogY * q11EdgeS002G027082P06LogY) = N3.frac (93547513491133286025) (1187750422215861130479241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G027082P06LogY ^ 2) = (q11EdgeS002G027082P06LogY * q11EdgeS002G027082P06LogY) := pow_two q11EdgeS002G027082P06LogY
  have hBridge10 : (q11EdgeS002G027082P06LogY ^ 2) = N3.frac (93547513491133286025) (1187750422215861130479241) := hBridge9.trans hBridge8
  have hInt11 : (2363882945317915821736983910601382997446072586401865782680453610068586876964607872288378439343804608610405516029383612201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1187750422215861130479241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2807702966370227886325502557946130135059485056433461276607851720847941216797922888682674465848766024070298878218442278675017308462627478824819441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7164093443304256432797315408481967697759947943492602817352829761099848151746591594581625324228515625 : Int) * (93547513491133286025 : Int) * (2807702966370227886325502557946130135059485056433461276607851720847941216797922888682674465848766024070298878218442278675017308462627478824819441 : Int) = (670183128039244445802616985249057282837892753481944792580613504629943111674924390795641697519914510974097551914306640625 : Int) * 2363882945317915821736983910601382997446072586401865782680453610068586876964607872288378439343804608610405516029383612201 * 1187750422215861130479241 := rfl
  have hBridge15 : (q11EdgeS002G027082P06LogP5 * (q11EdgeS002G027082P06LogY ^ 2)) = N3.frac (670183128039244445802616985249057282837892753481944792580613504629943111674924390795641697519914510974097551914306640625) (2807702966370227886325502557946130135059485056433461276607851720847941216797922888682674465848766024070298878218442278675017308462627478824819441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2807702966370227886325502557946130135059485056433461276607851720847941216797922888682674465848766024070298878218442278675017308462627478824819441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2807702966370227886325502557946130135059485056433461276607851720847941216797922888682674465848766024070298878218442278675017308462627478824819441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (670183128039244445802616985249057282837892753481944792580613504629943111674924390795641697519914510974097551914306640625 : Int) * 2807702966370227886325502557946130135059485056433461276607851720847941216797922888682674465848766024070298878218442278675017308462627478824819441 = (670183128039244445802616985249057282837892753481944792580613504629943111674924390795641697519914510974097551914306640625 : Int) * 2807702966370227886325502557946130135059485056433461276607851720847941216797922888682674465848766024070298878218442278675017308462627478824819441 := rfl
  have hBridge19 : (q11EdgeS002G027082P06LogP5 * (q11EdgeS002G027082P06LogY ^ 2)) = q11EdgeS002G027082P06LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G027082P06LogY ^ 2) 5 q11EdgeS002G027082P06LogP5 q11EdgeS002G027082P06LogP6 q11EdgeS002G027082P06LogP5_exact hBridge19
def q11EdgeS002G027082P06LogPositive : QI := ⟨((742607207627 : Rat) / 1099511627776), ((742607207629 : Rat) / 1099511627776)⟩
theorem q11EdgeS002G027082P06LogPositive_exact : logPos q11EdgeS002G027082P06LogArgument q11EdgeS002G027082P06LogK = q11EdgeS002G027082P06LogPositive := by
  refine q11LogPos082_exact q11EdgeS002G027082P06LogArgument q11EdgeS002G027082P06LogK q11EdgeS002G027082P06LogDown q11EdgeS002G027082P06LogUp q11EdgeS002G027082P06LogY q11EdgeS002G027082P06LogH0 q11EdgeS002G027082P06LogP6 q11EdgeS002G027082P06LogPositive
    q11EdgeS002G027082P06LogDown_exact q11EdgeS002G027082P06LogUp_exact q11EdgeS002G027082P06LogY_exact q11EdgeS002G027082P06LogH0_exact q11EdgeS002G027082P06LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G027082P06LogDown = N3.frac (540083817533) (549755813888) := rfl
  have hBridge5 : q11EdgeS002G027082P06LogUp = N3.frac (1080167635067) (1099511627776) := rfl
  have hBridge6 : q11EdgeS002G027082P06LogY = N3.frac (-9671996355) (1089839631421) := rfl
  have hBridge7 : q11EdgeS002G027082P06LogH0 = N3.frac (26003395090752936572317420780844235748947405144608866287425980755026464604466130294798544497829572951443122986264650329636) (26002712398497074039106823016615212971906798450420523609484989710754455646610686595172162832781850694714460676323219734211) := rfl
  have hBridge8 : q11EdgeS002G027082P06LogP6 = N3.frac (670183128039244445802616985249057282837892753481944792580613504629943111674924390795641697519914510974097551914306640625) (2807702966370227886325502557946130135059485056433461276607851720847941216797922888682674465848766024070298878218442278675017308462627478824819441) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (540083817533 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 540083817532 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS002G027082P06LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1089839631421 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1089839631420 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-9671996355 : Int) * 1 < (0 : Int) * 1089839631421 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9671996354 rfl
  have hBridge16 : q11EdgeS002G027082P06LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS002G027082P06LogY) = N3.frac (9671996355) (1089839631421) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-9671996355) (1089839631421))
  have hInt18 : (1089839631421 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (26002712398497074039106823016615212971906798450420523609484989710754455646610686595172162832781850694714460676323219734211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (28338786496324318045127127736474203064284323250770437393014949726000613341735682906762175379718367417225860616322896176596509824243831 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-9671996355 : Int) * (26003395090752936572317420780844235748947405144608866287425980755026464604466130294798544497829572951443122986264650329636 : Int) * (28338786496324318045127127736474203064284323250770437393014949726000613341735682906762175379718367417225860616322896176596509824243831 : Int) = (-251504742535387296733000287695326701986579997645365202632666468194916113582932928932246597842312934997564477512968413053588940476780 : Int) * 1089839631421 * 26002712398497074039106823016615212971906798450420523609484989710754455646610686595172162832781850694714460676323219734211 := rfl
  have hBridge22 : (q11EdgeS002G027082P06LogY * q11EdgeS002G027082P06LogH0) = N3.frac (-251504742535387296733000287695326701986579997645365202632666468194916113582932928932246597842312934997564477512968413053588940476780) (28338786496324318045127127736474203064284323250770437393014949726000613341735682906762175379718367417225860616322896176596509824243831) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (28338786496324318045127127736474203064284323250770437393014949726000613341735682906762175379718367417225860616322896176596509824243831 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (28338786496324318045127127736474203064284323250770437393014949726000613341735682906762175379718367417225860616322896176596509824243831 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-251504742535387296733000287695326701986579997645365202632666468194916113582932928932246597842312934997564477512968413053588940476780 : Int) * (28338786496324318045127127736474203064284323250770437393014949726000613341735682906762175379718367417225860616322896176596509824243831 : Int) = (-503009485070774593466000575390653403973159995290730405265332936389832227165865857864493195684625869995128955025936826107177880953560 : Int) * 1 * 28338786496324318045127127736474203064284323250770437393014949726000613341735682906762175379718367417225860616322896176596509824243831 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS002G027082P06LogY * q11EdgeS002G027082P06LogH0)) = N3.frac (-503009485070774593466000575390653403973159995290730405265332936389832227165865857864493195684625869995128955025936826107177880953560) (28338786496324318045127127736474203064284323250770437393014949726000613341735682906762175379718367417225860616322896176596509824243831) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1089839631421 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (2807702966370227886325502557946130135059485056433461276607851720847941216797922888682674465848766024070298878218442278675017308462627478824819441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3059945966008577517860761593784603161166530143813500822509577248603540837301722534840305552089147215600442143630896898115944231695705395675667701806315255661 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (9671996355 : Int) * (670183128039244445802616985249057282837892753481944792580613504629943111674924390795641697519914510974097551914306640625 : Int) * (3059945966008577517860761593784603161166530143813500822509577248603540837301722534840305552089147215600442143630896898115944231695705395675667701806315255661 : Int) = (6482008771578070576756906530789970806794302767558283592150924860444585399977226652676042048298625690053079021529597100477294921875 : Int) * 1089839631421 * 2807702966370227886325502557946130135059485056433461276607851720847941216797922888682674465848766024070298878218442278675017308462627478824819441 := rfl
  have hBridge32 : ((-q11EdgeS002G027082P06LogY) * q11EdgeS002G027082P06LogP6) = N3.frac (6482008771578070576756906530789970806794302767558283592150924860444585399977226652676042048298625690053079021529597100477294921875) (3059945966008577517860761593784603161166530143813500822509577248603540837301722534840305552089147215600442143630896898115944231695705395675667701806315255661) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1089839631421 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1089839631421 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (1187750422215861130479241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-9671996355 : Int) * (-9671996355 : Int) * (1187750422215861130479241 : Int) = (93547513491133286025 : Int) * 1089839631421 * 1089839631421 := rfl
  have hBridge37 : (q11EdgeS002G027082P06LogY * q11EdgeS002G027082P06LogY) = N3.frac (93547513491133286025) (1187750422215861130479241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS002G027082P06LogY ^ 2) = (q11EdgeS002G027082P06LogY * q11EdgeS002G027082P06LogY) := pow_two q11EdgeS002G027082P06LogY
  have hBridge39 : (q11EdgeS002G027082P06LogY ^ 2) = N3.frac (93547513491133286025) (1187750422215861130479241) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1187750422215861130479241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1187750422215861130479241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 1187750422215861130479241 - (93547513491133286025 : Int) * 1) * (1187750422215861130479241 : Int) = (1187656874702369997193216 : Int) * 1 * 1187750422215861130479241 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS002G027082P06LogY ^ 2)) = N3.frac (1187656874702369997193216) (1187750422215861130479241) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (3059945966008577517860761593784603161166530143813500822509577248603540837301722534840305552089147215600442143630896898115944231695705395675667701806315255661 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (1187750422215861130479241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (3059704963916569586503630382559675800114766028071355119441842435226409441351224821490216796215307396073194857581023072365364130963869502033288668085418459136 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (1187656874702369997193216 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (6482008771578070576756906530789970806794302767558283592150924860444585399977226652676042048298625690053079021529597100477294921875 : Int) * 1187750422215861130479241 * (3059704963916569586503630382559675800114766028071355119441842435226409441351224821490216796215307396073194857581023072365364130963869502033288668085418459136 : Int) = (6482008771578070576756906530789970806794302767558283592150924860444585399977226652676042048298625690053079021529597100477294921875 : Int) * 3059945966008577517860761593784603161166530143813500822509577248603540837301722534840305552089147215600442143630896898115944231695705395675667701806315255661 * (1187656874702369997193216 : Int) := rfl
  have hBridge50 : (((-q11EdgeS002G027082P06LogY) * q11EdgeS002G027082P06LogP6) / ((1 : Rat) - (q11EdgeS002G027082P06LogY ^ 2))) = N3.frac (6482008771578070576756906530789970806794302767558283592150924860444585399977226652676042048298625690053079021529597100477294921875) (3059704963916569586503630382559675800114766028071355119441842435226409441351224821490216796215307396073194857581023072365364130963869502033288668085418459136) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (3059704963916569586503630382559675800114766028071355119441842435226409441351224821490216796215307396073194857581023072365364130963869502033288668085418459136 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (1529852481958284793251815191279837900057383014035677559720921217613204720675612410745108398107653698036597428790511536182682065481934751016644334042709229568 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (6482008771578070576756906530789970806794302767558283592150924860444585399977226652676042048298625690053079021529597100477294921875 : Int) * (1529852481958284793251815191279837900057383014035677559720921217613204720675612410745108398107653698036597428790511536182682065481934751016644334042709229568 : Int) = (6482008771578070576756906530789970806794302767558283592150924860444585399977226652676042048298625690053079021529597100477294921875 : Int) * 1 * 3059704963916569586503630382559675800114766028071355119441842435226409441351224821490216796215307396073194857581023072365364130963869502033288668085418459136 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS002G027082P06LogY) * q11EdgeS002G027082P06LogP6) / ((1 : Rat) - (q11EdgeS002G027082P06LogY ^ 2)))) = N3.frac (6482008771578070576756906530789970806794302767558283592150924860444585399977226652676042048298625690053079021529597100477294921875) (1529852481958284793251815191279837900057383014035677559720921217613204720675612410745108398107653698036597428790511536182682065481934751016644334042709229568) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge61 : (q11EdgeS002G027082P06LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS002G027082P06LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge62 : (q11EdgeS002G027082P06LogK : Rat) = N3.frac (1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS002G027082P06LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((1080167635067 : Int) * 549755813888 - (540083817533 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge71 : (q11EdgeS002G027082P06LogUp - q11EdgeS002G027082P06LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1080167635066 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (540083817533 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 549755813888 * (1080167635066 : Int) = (1 : Int) * 1099511627776 * (540083817533 : Int) := rfl
  have hBridge77 : ((q11EdgeS002G027082P06LogUp - q11EdgeS002G027082P06LogDown) / q11EdgeS002G027082P06LogDown) = N3.frac (1) (1080167635066) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (28338786496324318045127127736474203064284323250770437393014949726000613341735682906762175379718367417225860616322896176596509824243831 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (1529852481958284793251815191279837900057383014035677559720921217613204720675612410745108398107653698036597428790511536182682065481934751016644334042709229568 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (16828377301541132725769967104078216900631213154392453156930133393745251927431736518196192379184190678402571716695626898009502720301282261183087674469801525248 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-503009485070774593466000575390653403973159995290730405265332936389832227165865857864493195684625869995128955025936826107177880953560 : Int) * 1529852481958284793251815191279837900057383014035677559720921217613204720675612410745108398107653698036597428790511536182682065481934751016644334042709229568 - (6482008771578070576756906530789970806794302767558283592150924860444585399977226652676042048298625690053079021529597100477294921875 : Int) * 28338786496324318045127127736474203064284323250770437393014949726000613341735682906762175379718367417225860616322896176596509824243831) * (16828377301541132725769967104078216900631213154392453156930133393745251927431736518196192379184190678402571716695626898009502720301282261183087674469801525248 : Int) = (-298701336492402296525886093961341776444016670456067966874242307900382159651191686218754789428359149984804305688958784319428435936183571069759493143065665105 : Int) * 28338786496324318045127127736474203064284323250770437393014949726000613341735682906762175379718367417225860616322896176596509824243831 * 1529852481958284793251815191279837900057383014035677559720921217613204720675612410745108398107653698036597428790511536182682065481934751016644334042709229568 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS002G027082P06LogY * q11EdgeS002G027082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS002G027082P06LogY) * q11EdgeS002G027082P06LogP6) / ((1 : Rat) - (q11EdgeS002G027082P06LogY ^ 2))))) = N3.frac (-298701336492402296525886093961341776444016670456067966874242307900382159651191686218754789428359149984804305688958784319428435936183571069759493143065665105) (16828377301541132725769967104078216900631213154392453156930133393745251927431736518196192379184190678402571716695626898009502720301282261183087674469801525248) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS002G027082P06LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (16828377301541132725769967104078216900631213154392453156930133393745251927431736518196192379184190678402571716695626898009502720301282261183087674469801525248 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (8024395609636846888432487060584171724620443894573427751984659859535814250675075778101059140770049418641363008830846261029006347799912577239555203661824000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-298701336492402296525886093961341776444016670456067966874242307900382159651191686218754789428359149984804305688958784319428435936183571069759493143065665105 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 16828377301541132725769967104078216900631213154392453156930133393745251927431736518196192379184190678402571716695626898009502720301282261183087674469801525248) * (8024395609636846888432487060584171724620443894573427751984659859535814250675075778101059140770049418641363008830846261029006347799912577239555203661824000000000000000000000 : Int) = (5419655296072871418688177589419922641427916313401960823287172263433881212830281499315421094783610587981116401643385447293124988584374370946276614813066813301459306296143483 : Int) * 16828377301541132725769967104078216900631213154392453156930133393745251927431736518196192379184190678402571716695626898009502720301282261183087674469801525248 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS002G027082P06LogY * q11EdgeS002G027082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS002G027082P06LogY) * q11EdgeS002G027082P06LogP6) / ((1 : Rat) - (q11EdgeS002G027082P06LogY ^ 2))))) + ((q11EdgeS002G027082P06LogK : Rat) * L2.lo)) = N3.frac (5419655296072871418688177589419922641427916313401960823287172263433881212830281499315421094783610587981116401643385447293124988584374370946276614813066813301459306296143483) (8024395609636846888432487060584171724620443894573427751984659859535814250675075778101059140770049418641363008830846261029006347799912577239555203661824000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (28338786496324318045127127736474203064284323250770437393014949726000613341735682906762175379718367417225860616322896176596509824243831 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1529852481958284793251815191279837900057383014035677559720921217613204720675612410745108398107653698036597428790511536182682065481934751016644334042709229568 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (16828377301541132725769967104078216900631213154392453156930133393745251927431736518196192379184190678402571716695626898009502720301282261183087674469801525248 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-503009485070774593466000575390653403973159995290730405265332936389832227165865857864493195684625869995128955025936826107177880953560 : Int) * 1529852481958284793251815191279837900057383014035677559720921217613204720675612410745108398107653698036597428790511536182682065481934751016644334042709229568 + (6482008771578070576756906530789970806794302767558283592150924860444585399977226652676042048298625690053079021529597100477294921875 : Int) * 28338786496324318045127127736474203064284323250770437393014949726000613341735682906762175379718367417225860616322896176596509824243831) * (16828377301541132725769967104078216900631213154392453156930133393745251927431736518196192379184190678402571716695626898009502720301282261183087674469801525248 : Int) = (-298701336492402296525885951357148801726463981804124289494884558425721273368952658898407859647480350485817946816033721749663254768445097418623282642577383855 : Int) * 28338786496324318045127127736474203064284323250770437393014949726000613341735682906762175379718367417225860616322896176596509824243831 * 1529852481958284793251815191279837900057383014035677559720921217613204720675612410745108398107653698036597428790511536182682065481934751016644334042709229568 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS002G027082P06LogY * q11EdgeS002G027082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS002G027082P06LogY) * q11EdgeS002G027082P06LogP6) / ((1 : Rat) - (q11EdgeS002G027082P06LogY ^ 2))))) = N3.frac (-298701336492402296525885951357148801726463981804124289494884558425721273368952658898407859647480350485817946816033721749663254768445097418623282642577383855) (16828377301541132725769967104078216900631213154392453156930133393745251927431736518196192379184190678402571716695626898009502720301282261183087674469801525248) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (16828377301541132725769967104078216900631213154392453156930133393745251927431736518196192379184190678402571716695626898009502720301282261183087674469801525248 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1080167635066 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (16828377301541132725769967104078216900631213154392453156930133393745251927431736518196192379184190678402571716695626898009502720301282261183087674469801525248 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-298701336492402296525885951357148801726463981804124289494884558425721273368952658898407859647480350485817946816033721749663254768445097418623282642577383855 : Int) * 1080167635066 + (1 : Int) * 16828377301541132725769967104078216900631213154392453156930133393745251927431736518196192379184190678402571716695626898009502720301282261183087674469801525248) * (16828377301541132725769967104078216900631213154392453156930133393745251927431736518196192379184190678402571716695626898009502720301282261183087674469801525248 : Int) = (-298701336476822883891000911969843372505270867115002477781917974693674590756183789115534767812501821141087480288354098275415415683070959782415927497009258927 : Int) * 16828377301541132725769967104078216900631213154392453156930133393745251927431736518196192379184190678402571716695626898009502720301282261183087674469801525248 * 1080167635066 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS002G027082P06LogY * q11EdgeS002G027082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS002G027082P06LogY) * q11EdgeS002G027082P06LogP6) / ((1 : Rat) - (q11EdgeS002G027082P06LogY ^ 2))))) + ((q11EdgeS002G027082P06LogUp - q11EdgeS002G027082P06LogDown) / q11EdgeS002G027082P06LogDown)) = N3.frac (-298701336476822883891000911969843372505270867115002477781917974693674590756183789115534767812501821141087480288354098275415415683070959782415927497009258927) (16828377301541132725769967104078216900631213154392453156930133393745251927431736518196192379184190678402571716695626898009502720301282261183087674469801525248) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS002G027082P06LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (16828377301541132725769967104078216900631213154392453156930133393745251927431736518196192379184190678402571716695626898009502720301282261183087674469801525248 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (8024395609636846888432487060584171724620443894573427751984659859535814250675075778101059140770049418641363008830846261029006347799912577239555203661824000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-298701336476822883891000911969843372505270867115002477781917974693674590756183789115534767812501821141087480288354098275415415683070959782415927497009258927 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 16828377301541132725769967104078216900631213154392453156930133393745251927431736518196192379184190678402571716695626898009502720301282261183087674469801525248) * (8024395609636846888432487060584171724620443894573427751984659859535814250675075778101059140770049418641363008830846261029006347799912577239555203661824000000000000000000000 : Int) = (5419655296080300261543494495058159420004059468712183308826110569460864484453863400149011255889381207069247837886342026845973609938386020166434747540860358280165231128711557 : Int) * 16828377301541132725769967104078216900631213154392453156930133393745251927431736518196192379184190678402571716695626898009502720301282261183087674469801525248 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS002G027082P06LogY * q11EdgeS002G027082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS002G027082P06LogY) * q11EdgeS002G027082P06LogP6) / ((1 : Rat) - (q11EdgeS002G027082P06LogY ^ 2))))) + ((q11EdgeS002G027082P06LogUp - q11EdgeS002G027082P06LogDown) / q11EdgeS002G027082P06LogDown)) + ((q11EdgeS002G027082P06LogK : Rat) * L2.hi)) = N3.frac (5419655296080300261543494495058159420004059468712183308826110569460864484453863400149011255889381207069247837886342026845973609938386020166434747540860358280165231128711557) (8024395609636846888432487060584171724620443894573427751984659859535814250675075778101059140770049418641363008830846261029006347799912577239555203661824000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (8024395609636846888432487060584171724620443894573427751984659859535814250675075778101059140770049418641363008830846261029006347799912577239555203661824000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (742607207627 : Int) * 8024395609636846888432487060584171724620443894573427751984659859535814250675075778101059140770049418641363008830846261029006347799912577239555203661824000000000000000000000 ≤ (5419655296072871418688177589419922641427916313401960823287172263433881212830281499315421094783610587981116401643385447293124988584374370946276614813066813301459306296143483 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3124874528391744738841999265369191730100947787503696839019946574876484074344672445985350785568452171524850730569753622076228619133596556653639986200962461896486504584183808 rfl
  have hInt115 : (5419655296072871418688177589419922641427916313401960823287172263433881212830281499315421094783610587981116401643385447293124988584374370946276614813066813301459306296143483 : Int) * 1099511627776 < ((742607207627 : Int)+1) * 8024395609636846888432487060584171724620443894573427751984659859535814250675075778101059140770049418641363008830846261029006347799912577239555203661824000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4899521081245102149590487795214979994519496107069730912964713284659330176330403332115708355201597247116512278261092638952777728666316020585915217460861538103513495415816191 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS002G027082P06LogY * q11EdgeS002G027082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS002G027082P06LogY) * q11EdgeS002G027082P06LogP6) / ((1 : Rat) - (q11EdgeS002G027082P06LogY ^ 2))))) + ((q11EdgeS002G027082P06LogK : Rat) * L2.lo))) = N3.frac (742607207627) 1099511627776 := root129_rdn_cert (742607207627 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (8024395609636846888432487060584171724620443894573427751984659859535814250675075778101059140770049418641363008830846261029006347799912577239555203661824000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((742607207629 : Int)-1) * 8024395609636846888432487060584171724620443894573427751984659859535814250675075778101059140770049418641363008830846261029006347799912577239555203661824000000000000000000000 < (5419655296080300261543494495058159420004059468712183308826110569460864484453863400149011255889381207069247837886342026845973609938386020166434747540860358280165231128711557 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3268578019096496425038624803550664260624007220564946577603695076907155956862526003348229145265055018613438320780733243714043853056073487075024538941561132568909806653407231 rfl
  have hInt119 : (5419655296080300261543494495058159420004059468712183308826110569460864484453863400149011255889381207069247837886342026845973609938386020166434747540860358280165231128711557 : Int) * 1099511627776 ≤ (742607207629 : Int) * 8024395609636846888432487060584171724620443894573427751984659859535814250675075778101059140770049418641363008830846261029006347799912577239555203661824000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4755817590540350463393862257033507463996436674008481174380964782628658293812549774752829995504994400027924688050113017314962494743839090164530664720262867431090193346592768 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS002G027082P06LogY * q11EdgeS002G027082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS002G027082P06LogY) * q11EdgeS002G027082P06LogP6) / ((1 : Rat) - (q11EdgeS002G027082P06LogY ^ 2))))) + ((q11EdgeS002G027082P06LogUp - q11EdgeS002G027082P06LogDown) / q11EdgeS002G027082P06LogDown)) + ((q11EdgeS002G027082P06LogK : Rat) * L2.hi))) = N3.frac (742607207629) 1099511627776 := root129_rup_cert (742607207629 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS002G027082P06LogPositive.lo = N3.frac (742607207627) (1099511627776) := rfl
  have hBridge122 : q11EdgeS002G027082P06LogPositive.hi = N3.frac (742607207629) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (742607207627 : Int) * 1099511627776 = (742607207627 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS002G027082P06LogY * q11EdgeS002G027082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS002G027082P06LogY) * q11EdgeS002G027082P06LogP6) / ((1 : Rat) - (q11EdgeS002G027082P06LogY ^ 2))))) + ((q11EdgeS002G027082P06LogK : Rat) * L2.lo))) = q11EdgeS002G027082P06LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (742607207629 : Int) * 1099511627776 = (742607207629 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS002G027082P06LogY * q11EdgeS002G027082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS002G027082P06LogY) * q11EdgeS002G027082P06LogP6) / ((1 : Rat) - (q11EdgeS002G027082P06LogY ^ 2))))) + ((q11EdgeS002G027082P06LogUp - q11EdgeS002G027082P06LogDown) / q11EdgeS002G027082P06LogDown)) + ((q11EdgeS002G027082P06LogK : Rat) * L2.hi))) = q11EdgeS002G027082P06LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS002G027082P06LogValue : QI := ⟨((742607207627 : Rat) / 1099511627776), ((742607207629 : Rat) / 1099511627776)⟩
theorem q11EdgeS002G027082P06LogValue_exact : logI q11EdgeS002G027082P06LogArgument = q11EdgeS002G027082P06LogValue := by
  refine q11LogI082_exact q11EdgeS002G027082P06LogArgument q11EdgeS002G027082P06LogK q11EdgeS002G027082P06LogPositive q11EdgeS002G027082P06LogValue q11EdgeS002G027082P06LogK_exact q11EdgeS002G027082P06LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G027082P06LogArgument = N3.frac (49793530608966881619116454171609473533241121) (25342624660862329788976982382332178025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (25342624660862329788976982382332178025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25342624660862329788976982382332178024999999 rfl
  have hInt7 : (0 : Int) * 25342624660862329788976982382332178025000000 < (49793530608966881619116454171609473533241121 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 49793530608966881619116454171609473533241120 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS002G027082P06LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G027082P06LogPositive.lo = N3.frac (742607207627) (1099511627776) := rfl
  have hBridge10 : q11EdgeS002G027082P06LogPositive.hi = N3.frac (742607207629) (1099511627776) := rfl
  have hBridge11 : q11EdgeS002G027082P06LogValue.lo = N3.frac (742607207627) (1099511627776) := rfl
  have hBridge12 : q11EdgeS002G027082P06LogValue.hi = N3.frac (742607207629) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (742607207627 : Int) * 1099511627776 = (742607207627 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS002G027082P06LogPositive.lo = q11EdgeS002G027082P06LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (742607207629 : Int) * 1099511627776 = (742607207629 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS002G027082P06LogPositive.hi = q11EdgeS002G027082P06LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS002G027082P06AtanMagnitude : Rat := ((2330908472664244803163 : Rat) / 315404825850000000000)
def q11EdgeS002G027082P06AtanReduced : Rat := ((315404825850000000000 : Rat) / 2330908472664244803163)
def q11EdgeS002G027082P06AtanRatio : Rat := ((-1069289169264244803163 : Rat) / 9639038716506979212652)
def q11EdgeS002G027082P06AtanDown : Rat := ((-121972315875 : Rat) / 1099511627776)
def q11EdgeS002G027082P06AtanUp : Rat := ((-60986157937 : Rat) / 549755813888)
def q11EdgeS002G027082P06AtanIndex : Nat := 1
theorem q11EdgeS002G027082P06AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS002G027082P06AtanArgument = q11EdgeS002G027082P06AtanMagnitude := by
  have hBridge1 : q11EdgeS002G027082P06AtanArgument = N3.frac (2330908472664244803163) (315404825850000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (315404825850000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 315404825849999999999 rfl
  have hInt5 : (0 : Int) * 315404825850000000000 ≤ (2330908472664244803163 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2330908472664244803163 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS002G027082P06AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS002G027082P06AtanMagnitude = N3.frac (2330908472664244803163) (315404825850000000000) := rfl
  have hInt8 : (315404825850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (315404825850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2330908472664244803163 : Int) * 315404825850000000000 = (2330908472664244803163 : Int) * 315404825850000000000 := rfl
  have hBridge11 : q11EdgeS002G027082P06AtanArgument = q11EdgeS002G027082P06AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS002G027082P06AtanReduced_exact : q11AtanPArg082 q11EdgeS002G027082P06AtanMagnitude = q11EdgeS002G027082P06AtanReduced := by
  have hBridge1 : q11EdgeS002G027082P06AtanMagnitude = N3.frac (2330908472664244803163) (315404825850000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (315404825850000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 315404825849999999999 rfl
  have hInt5 : (1 : Int) * 315404825850000000000 < (2330908472664244803163 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2015503646814244803162 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS002G027082P06AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (315404825850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (2330908472664244803163 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2330908472664244803163 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 315404825850000000000 * (2330908472664244803163 : Int) = (315404825850000000000 : Int) * 1 * (2330908472664244803163 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS002G027082P06AtanMagnitude) = N3.frac (315404825850000000000) (2330908472664244803163) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS002G027082P06AtanReduced = N3.frac (315404825850000000000) (2330908472664244803163) := rfl
  have hInt14 : (2330908472664244803163 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (2330908472664244803163 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (315404825850000000000 : Int) * 2330908472664244803163 = (315404825850000000000 : Int) * 2330908472664244803163 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS002G027082P06AtanMagnitude) = q11EdgeS002G027082P06AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS002G027082P06AtanIndex_exact : atIdx q11EdgeS002G027082P06AtanReduced = q11EdgeS002G027082P06AtanIndex := by
  have hBridge1 : q11EdgeS002G027082P06AtanReduced = N3.frac (315404825850000000000) (2330908472664244803163) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (2330908472664244803163 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2330908472664244803162 rfl
  have hInt12 : (1 : Int) * 2330908472664244803163 ≤ (315404825850000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 192330134135755196837 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS002G027082P06AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (2330908472664244803163 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2330908472664244803162 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (315404825850000000000 : Int) * 8 < (3 : Int) * 2330908472664244803163 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4469486811192734409488 rfl
  have hBridge25 : q11EdgeS002G027082P06AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS002G027082P06AtanIndex]
theorem q11EdgeS002G027082P06AtanRatio_exact : (q11EdgeS002G027082P06AtanReduced - (q11EdgeS002G027082P06AtanIndex : Rat) / 4) / (1 + q11EdgeS002G027082P06AtanReduced * ((q11EdgeS002G027082P06AtanIndex : Rat) / 4)) = q11EdgeS002G027082P06AtanRatio := by
  have hBridge1 : q11EdgeS002G027082P06AtanReduced = N3.frac (315404825850000000000) (2330908472664244803163) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS002G027082P06AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS002G027082P06AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS002G027082P06AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS002G027082P06AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (2330908472664244803163 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9323633890656979212652 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((315404825850000000000 : Int) * 4 - (1 : Int) * 2330908472664244803163) * (9323633890656979212652 : Int) = (-1069289169264244803163 : Int) * 2330908472664244803163 * 4 := rfl
  have hBridge16 : (q11EdgeS002G027082P06AtanReduced - ((q11EdgeS002G027082P06AtanIndex : Rat) / (4 : Rat))) = N3.frac (-1069289169264244803163) (9323633890656979212652) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (2330908472664244803163 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2330908472664244803163 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (315404825850000000000 : Int) * (1 : Int) * (2330908472664244803163 : Int) = (78851206462500000000 : Int) * 2330908472664244803163 * 4 := rfl
  have hBridge22 : (q11EdgeS002G027082P06AtanReduced * ((q11EdgeS002G027082P06AtanIndex : Rat) / (4 : Rat))) = N3.frac (78851206462500000000) (2330908472664244803163) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2330908472664244803163 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2330908472664244803163 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 2330908472664244803163 + (78851206462500000000 : Int) * 1) * (2330908472664244803163 : Int) = (2409759679126744803163 : Int) * 1 * 2330908472664244803163 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS002G027082P06AtanReduced * ((q11EdgeS002G027082P06AtanIndex : Rat) / (4 : Rat)))) = N3.frac (2409759679126744803163) (2330908472664244803163) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (9323633890656979212652 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (2330908472664244803163 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (9639038716506979212652 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2409759679126744803163 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-1069289169264244803163 : Int) * 2330908472664244803163 * (9639038716506979212652 : Int) = (-1069289169264244803163 : Int) * 9323633890656979212652 * (2409759679126744803163 : Int) := rfl
  have hBridge33 : ((q11EdgeS002G027082P06AtanReduced - ((q11EdgeS002G027082P06AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G027082P06AtanReduced * ((q11EdgeS002G027082P06AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-1069289169264244803163) (9639038716506979212652) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS002G027082P06AtanRatio = N3.frac (-1069289169264244803163) (9639038716506979212652) := rfl
  have hInt35 : (9639038716506979212652 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (9639038716506979212652 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-1069289169264244803163 : Int) * 9639038716506979212652 = (-1069289169264244803163 : Int) * 9639038716506979212652 := rfl
  have hBridge38 : ((q11EdgeS002G027082P06AtanReduced - ((q11EdgeS002G027082P06AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G027082P06AtanReduced * ((q11EdgeS002G027082P06AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS002G027082P06AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS002G027082P06AtanDown_exact : rdn q11EdgeS002G027082P06AtanRatio = q11EdgeS002G027082P06AtanDown := by
  have hBridge1 : q11EdgeS002G027082P06AtanRatio = N3.frac (-1069289169264244803163) (9639038716506979212652) := rfl
  have hInt2 : 0 < (9639038716506979212652 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-121972315875 : Int) * 9639038716506979212652 ≤ (-1069289169264244803163 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 167253366549696995012 rfl
  have hInt4 : (-1069289169264244803163 : Int) * 1099511627776 < ((-121972315875 : Int)+1) * 9639038716506979212652 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9471785349957282217639 rfl
  have hBridge5 : (rdn q11EdgeS002G027082P06AtanRatio) = N3.frac (-121972315875) 1099511627776 := root129_rdn_cert (-121972315875 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G027082P06AtanDown = N3.frac (-121972315875) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-121972315875 : Int) * 1099511627776 = (-121972315875 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS002G027082P06AtanRatio) = q11EdgeS002G027082P06AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS002G027082P06AtanUp_exact : rup q11EdgeS002G027082P06AtanRatio = q11EdgeS002G027082P06AtanUp := by
  have hBridge1 : q11EdgeS002G027082P06AtanRatio = N3.frac (-1069289169264244803163) (9639038716506979212652) := rfl
  have hInt2 : 0 < (9639038716506979212652 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-121972315874 : Int)-1) * 9639038716506979212652 < (-1069289169264244803163 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 167253366549696995011 rfl
  have hInt4 : (-1069289169264244803163 : Int) * 1099511627776 ≤ (-121972315874 : Int) * 9639038716506979212652 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9471785349957282217640 rfl
  have hBridge5 : (rup q11EdgeS002G027082P06AtanRatio) = N3.frac (-121972315874) 1099511627776 := root129_rup_cert (-121972315874 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G027082P06AtanUp = N3.frac (-60986157937) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-121972315874 : Int) * 549755813888 = (-60986157937 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS002G027082P06AtanRatio) = q11EdgeS002G027082P06AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS002G027082P06AtanH0 : Rat := ((198023585334548974679268349814140172658198232136022408390486508188131800325906958423510601169870217206574807802839308380577 : Rat) / (77 * 2 ^ 400))
def q11EdgeS002G027082P06AtanH1 : Rat := ((163267170588311482585719687565746627996109677021934062742926422993531180503095535467764784594119477 : Rat) / (231 * 2 ^ 320))
def q11EdgeS002G027082P06AtanH2 : Rat := ((134862683428621027317197000816847882600894347620261704012529542436022425877 : Rat) / (385 * 2 ^ 240))
def q11EdgeS002G027082P06AtanH3 : Rat := ((15924191507769963424457575220729384901469908957111 : Rat) / (77 * 2 ^ 160))
def q11EdgeS002G027082P06AtanH4 : Rat := ((13164288803201723928627311 : Rat) / (99 * 2 ^ 80))
def q11EdgeS002G027082P06AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G027082P06AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G027082P06AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G027082P06AtanP1 : Rat := ((14877245839910777015625 : Rat) / (1 * 2 ^ 80))
def q11EdgeS002G027082P06AtanP2 : Rat := ((221332443781142521053757253240940781494140625 : Rat) / (1 * 2 ^ 160))
def q11EdgeS002G027082P06AtanP3 : Rat := ((3292817178480288500620957067072985267229093220198698001861572265625 : Rat) / (1 * 2 ^ 240))
def q11EdgeS002G027082P06AtanP4 : Rat := ((48988050670132614642197692575793775213072316645690697237680181378413467466831207275390625 : Rat) / (1 * 2 ^ 320))
def q11EdgeS002G027082P06AtanP5 : Rat := ((728807273037568793354455759775428126046224134927206465802153456171726830186516565649900258518755435943603515625 : Rat) / (1 * 2 ^ 400))
def q11EdgeS002G027082P06AtanP6 : Rat := ((10842644970894888134711779238345575212349111881854223309657831734611780800347377770119565671590419158883234500535763800144195556640625 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS002G027082P06AtanH6_exact : hsum (-q11EdgeS002G027082P06AtanDown ^ 2) 6 0 = q11EdgeS002G027082P06AtanH6 := by
  have hBridge1 : q11EdgeS002G027082P06AtanDown = N3.frac (-121972315875) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-121972315875 : Int) * (-121972315875 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14877245839910777015625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G027082P06AtanDown * q11EdgeS002G027082P06AtanDown) = N3.frac (14877245839910777015625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G027082P06AtanDown ^ 2) = (q11EdgeS002G027082P06AtanDown * q11EdgeS002G027082P06AtanDown) := pow_two q11EdgeS002G027082P06AtanDown
  have hBridge8 : (q11EdgeS002G027082P06AtanDown ^ 2) = N3.frac (14877245839910777015625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G027082P06AtanDown ^ 2)) = N3.frac (-14877245839910777015625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (14877245839910777015625) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G027082P06AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS002G027082P06AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS002G027082P06AtanH5_exact : hsum (-q11EdgeS002G027082P06AtanDown ^ 2) 5 1 = q11EdgeS002G027082P06AtanH5 := by
  have hBridge1 : q11EdgeS002G027082P06AtanDown = N3.frac (-121972315875) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-121972315875 : Int) * (-121972315875 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14877245839910777015625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G027082P06AtanDown * q11EdgeS002G027082P06AtanDown) = N3.frac (14877245839910777015625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G027082P06AtanDown ^ 2) = (q11EdgeS002G027082P06AtanDown * q11EdgeS002G027082P06AtanDown) := pow_two q11EdgeS002G027082P06AtanDown
  have hBridge8 : (q11EdgeS002G027082P06AtanDown ^ 2) = N3.frac (14877245839910777015625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G027082P06AtanDown ^ 2)) = N3.frac (-14877245839910777015625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (14877245839910777015625) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G027082P06AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G027082P06AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-14877245839910777015625 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS002G027082P06AtanDown ^ 2)) * q11EdgeS002G027082P06AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G027082P06AtanDown ^ 2)) * q11EdgeS002G027082P06AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G027082P06AtanDown ^ 2)) * q11EdgeS002G027082P06AtanH6)) = q11EdgeS002G027082P06AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G027082P06AtanDown ^ 2) 5 0 q11EdgeS002G027082P06AtanH6 q11EdgeS002G027082P06AtanH5 q11EdgeS002G027082P06AtanH6_exact hBridge33
private theorem root158SharedFracBridge_ae324c0c5f4c4ce5 : q11EdgeS002G027082P06AtanH4 = N3.frac (13164288803201723928627311) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS002G027082P06AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G027082P06AtanH4_exact : hsum (-q11EdgeS002G027082P06AtanDown ^ 2) 4 2 = q11EdgeS002G027082P06AtanH4 := by
  have hBridge1 : q11EdgeS002G027082P06AtanDown = N3.frac (-121972315875) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-121972315875 : Int) * (-121972315875 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14877245839910777015625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G027082P06AtanDown * q11EdgeS002G027082P06AtanDown) = N3.frac (14877245839910777015625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G027082P06AtanDown ^ 2) = (q11EdgeS002G027082P06AtanDown * q11EdgeS002G027082P06AtanDown) := pow_two q11EdgeS002G027082P06AtanDown
  have hBridge8 : (q11EdgeS002G027082P06AtanDown ^ 2) = N3.frac (14877245839910777015625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G027082P06AtanDown ^ 2)) = N3.frac (-14877245839910777015625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (14877245839910777015625) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G027082P06AtanH4 = N3.frac (13164288803201723928627311) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_ae324c0c5f4c4ce5
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G027082P06AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-14877245839910777015625 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-14877245839910777015625 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS002G027082P06AtanDown ^ 2)) * q11EdgeS002G027082P06AtanH5) = N3.frac (-14877245839910777015625) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-14877245839910777015625 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13164288803201723928627311 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G027082P06AtanDown ^ 2)) * q11EdgeS002G027082P06AtanH5)) = N3.frac (13164288803201723928627311) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13164288803201723928627311 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13164288803201723928627311 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G027082P06AtanDown ^ 2)) * q11EdgeS002G027082P06AtanH5)) = q11EdgeS002G027082P06AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G027082P06AtanDown ^ 2) 4 1 q11EdgeS002G027082P06AtanH5 q11EdgeS002G027082P06AtanH4 q11EdgeS002G027082P06AtanH5_exact hBridge33
private theorem root158SharedFracBridge_aff517f04d6631c9 : q11EdgeS002G027082P06AtanH3 = N3.frac (15924191507769963424457575220729384901469908957111) (((77 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS002G027082P06AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G027082P06AtanH3_exact : hsum (-q11EdgeS002G027082P06AtanDown ^ 2) 3 3 = q11EdgeS002G027082P06AtanH3 := by
  have hBridge1 : q11EdgeS002G027082P06AtanDown = N3.frac (-121972315875) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-121972315875 : Int) * (-121972315875 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14877245839910777015625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G027082P06AtanDown * q11EdgeS002G027082P06AtanDown) = N3.frac (14877245839910777015625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G027082P06AtanDown ^ 2) = (q11EdgeS002G027082P06AtanDown * q11EdgeS002G027082P06AtanDown) := pow_two q11EdgeS002G027082P06AtanDown
  have hBridge8 : (q11EdgeS002G027082P06AtanDown ^ 2) = N3.frac (14877245839910777015625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G027082P06AtanDown ^ 2)) = N3.frac (-14877245839910777015625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (14877245839910777015625) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G027082P06AtanH3 = N3.frac (15924191507769963424457575220729384901469908957111) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_aff517f04d6631c9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G027082P06AtanH4 = N3.frac (13164288803201723928627311) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_ae324c0c5f4c4ce5
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-14877245839910777015625 : Int) * (13164288803201723928627311 : Int) * (((11 * 2 ^ 160 : Nat) : Int) : Int) = (-21760928981424096540422562735675473535049859375 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G027082P06AtanDown ^ 2)) * q11EdgeS002G027082P06AtanH4) = N3.frac (-21760928981424096540422562735675473535049859375) (((11 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 160 : Nat) : Int) + (-21760928981424096540422562735675473535049859375 : Int) * 7) * (((77 * 2 ^ 160 : Nat) : Int) : Int) = (15924191507769963424457575220729384901469908957111 : Int) * 7 * ((11 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G027082P06AtanDown ^ 2)) * q11EdgeS002G027082P06AtanH4)) = N3.frac (15924191507769963424457575220729384901469908957111) (((77 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (15924191507769963424457575220729384901469908957111 : Int) * ((77 * 2 ^ 160 : Nat) : Int) = (15924191507769963424457575220729384901469908957111 : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G027082P06AtanDown ^ 2)) * q11EdgeS002G027082P06AtanH4)) = q11EdgeS002G027082P06AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G027082P06AtanDown ^ 2) 3 2 q11EdgeS002G027082P06AtanH4 q11EdgeS002G027082P06AtanH3 q11EdgeS002G027082P06AtanH4_exact hBridge33
private theorem root158SharedFracBridge_9d46250bbc6739c7 : q11EdgeS002G027082P06AtanH2 = N3.frac (134862683428621027317197000816847882600894347620261704012529542436022425877) (((385 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS002G027082P06AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G027082P06AtanH2_exact : hsum (-q11EdgeS002G027082P06AtanDown ^ 2) 2 4 = q11EdgeS002G027082P06AtanH2 := by
  have hBridge1 : q11EdgeS002G027082P06AtanDown = N3.frac (-121972315875) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-121972315875 : Int) * (-121972315875 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14877245839910777015625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G027082P06AtanDown * q11EdgeS002G027082P06AtanDown) = N3.frac (14877245839910777015625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G027082P06AtanDown ^ 2) = (q11EdgeS002G027082P06AtanDown * q11EdgeS002G027082P06AtanDown) := pow_two q11EdgeS002G027082P06AtanDown
  have hBridge8 : (q11EdgeS002G027082P06AtanDown ^ 2) = N3.frac (14877245839910777015625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G027082P06AtanDown ^ 2)) = N3.frac (-14877245839910777015625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (14877245839910777015625) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G027082P06AtanH2 = N3.frac (134862683428621027317197000816847882600894347620261704012529542436022425877) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_9d46250bbc6739c7
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G027082P06AtanH3 = N3.frac (15924191507769963424457575220729384901469908957111) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_aff517f04d6631c9
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-14877245839910777015625 : Int) * (15924191507769963424457575220729384901469908957111 : Int) * (((77 * 2 ^ 240 : Nat) : Int) : Int) = (-236908111862913212143381348071368623564382487832191152566827012701859375 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G027082P06AtanDown ^ 2)) * q11EdgeS002G027082P06AtanH3) = N3.frac (-236908111862913212143381348071368623564382487832191152566827012701859375) (((77 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 240 : Nat) : Int) + (-236908111862913212143381348071368623564382487832191152566827012701859375 : Int) * 5) * (((385 * 2 ^ 240 : Nat) : Int) : Int) = (134862683428621027317197000816847882600894347620261704012529542436022425877 : Int) * 5 * ((77 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G027082P06AtanDown ^ 2)) * q11EdgeS002G027082P06AtanH3)) = N3.frac (134862683428621027317197000816847882600894347620261704012529542436022425877) (((385 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (134862683428621027317197000816847882600894347620261704012529542436022425877 : Int) * ((385 * 2 ^ 240 : Nat) : Int) = (134862683428621027317197000816847882600894347620261704012529542436022425877 : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G027082P06AtanDown ^ 2)) * q11EdgeS002G027082P06AtanH3)) = q11EdgeS002G027082P06AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G027082P06AtanDown ^ 2) 2 3 q11EdgeS002G027082P06AtanH3 q11EdgeS002G027082P06AtanH2 q11EdgeS002G027082P06AtanH3_exact hBridge33
private theorem root158SharedFracBridge_dcd0be122bcf9100 : q11EdgeS002G027082P06AtanH1 = N3.frac (163267170588311482585719687565746627996109677021934062742926422993531180503095535467764784594119477) (((231 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS002G027082P06AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G027082P06AtanH1_exact : hsum (-q11EdgeS002G027082P06AtanDown ^ 2) 1 5 = q11EdgeS002G027082P06AtanH1 := by
  have hBridge1 : q11EdgeS002G027082P06AtanDown = N3.frac (-121972315875) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-121972315875 : Int) * (-121972315875 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14877245839910777015625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G027082P06AtanDown * q11EdgeS002G027082P06AtanDown) = N3.frac (14877245839910777015625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G027082P06AtanDown ^ 2) = (q11EdgeS002G027082P06AtanDown * q11EdgeS002G027082P06AtanDown) := pow_two q11EdgeS002G027082P06AtanDown
  have hBridge8 : (q11EdgeS002G027082P06AtanDown ^ 2) = N3.frac (14877245839910777015625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G027082P06AtanDown ^ 2)) = N3.frac (-14877245839910777015625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (14877245839910777015625) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G027082P06AtanH1 = N3.frac (163267170588311482585719687565746627996109677021934062742926422993531180503095535467764784594119477) (((231 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_dcd0be122bcf9100
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G027082P06AtanH2 = N3.frac (134862683428621027317197000816847882600894347620261704012529542436022425877) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_9d46250bbc6739c7
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((77 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-14877245839910777015625 : Int) * (134862683428621027317197000816847882600894347620261704012529542436022425877 : Int) * (((77 * 2 ^ 320 : Nat) : Int) : Int) = (-401277059199531252898994603102961609432857066509400180998593602926579460671262294667765366665625 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G027082P06AtanDown ^ 2)) * q11EdgeS002G027082P06AtanH2) = N3.frac (-401277059199531252898994603102961609432857066509400180998593602926579460671262294667765366665625) (((77 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((231 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 320 : Nat) : Int) + (-401277059199531252898994603102961609432857066509400180998593602926579460671262294667765366665625 : Int) * 3) * (((231 * 2 ^ 320 : Nat) : Int) : Int) = (163267170588311482585719687565746627996109677021934062742926422993531180503095535467764784594119477 : Int) * 3 * ((77 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G027082P06AtanDown ^ 2)) * q11EdgeS002G027082P06AtanH2)) = N3.frac (163267170588311482585719687565746627996109677021934062742926422993531180503095535467764784594119477) (((231 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((231 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt31 : (((231 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt32 : (163267170588311482585719687565746627996109677021934062742926422993531180503095535467764784594119477 : Int) * ((231 * 2 ^ 320 : Nat) : Int) = (163267170588311482585719687565746627996109677021934062742926422993531180503095535467764784594119477 : Int) * ((231 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G027082P06AtanDown ^ 2)) * q11EdgeS002G027082P06AtanH2)) = q11EdgeS002G027082P06AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G027082P06AtanDown ^ 2) 1 4 q11EdgeS002G027082P06AtanH2 q11EdgeS002G027082P06AtanH1 q11EdgeS002G027082P06AtanH2_exact hBridge33
private theorem root158SharedFracBridge_e78e358fdc7a5196 : q11EdgeS002G027082P06AtanH0 = N3.frac (198023585334548974679268349814140172658198232136022408390486508188131800325906958423510601169870217206574807802839308380577) (((77 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS002G027082P06AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G027082P06AtanH0_exact : hsum (-q11EdgeS002G027082P06AtanDown ^ 2) 0 6 = q11EdgeS002G027082P06AtanH0 := by
  have hBridge1 : q11EdgeS002G027082P06AtanDown = N3.frac (-121972315875) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-121972315875 : Int) * (-121972315875 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14877245839910777015625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G027082P06AtanDown * q11EdgeS002G027082P06AtanDown) = N3.frac (14877245839910777015625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G027082P06AtanDown ^ 2) = (q11EdgeS002G027082P06AtanDown * q11EdgeS002G027082P06AtanDown) := pow_two q11EdgeS002G027082P06AtanDown
  have hBridge8 : (q11EdgeS002G027082P06AtanDown ^ 2) = N3.frac (14877245839910777015625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G027082P06AtanDown ^ 2)) = N3.frac (-14877245839910777015625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (14877245839910777015625) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G027082P06AtanH0 = N3.frac (198023585334548974679268349814140172658198232136022408390486508188131800325906958423510601169870217206574807802839308380577) (((77 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_e78e358fdc7a5196
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G027082P06AtanH1 = N3.frac (163267170588311482585719687565746627996109677021934062742926422993531180503095535467764784594119477) (((231 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_dcd0be122bcf9100
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((231 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt22 : (((77 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-14877245839910777015625 : Int) * (163267170588311482585719687565746627996109677021934062742926422993531180503095535467764784594119477 : Int) * (((77 * 2 ^ 400 : Nat) : Int) : Int) = (-809655278142986724237426430091741665189113911827802097474262265498066569389813562972091032700395813989736439062248609375 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((231 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G027082P06AtanDown ^ 2)) * q11EdgeS002G027082P06AtanH1) = N3.frac (-809655278142986724237426430091741665189113911827802097474262265498066569389813562972091032700395813989736439062248609375) (((77 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((77 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 400 : Nat) : Int) + (-809655278142986724237426430091741665189113911827802097474262265498066569389813562972091032700395813989736439062248609375 : Int) * 1) * (((77 * 2 ^ 400 : Nat) : Int) : Int) = (198023585334548974679268349814140172658198232136022408390486508188131800325906958423510601169870217206574807802839308380577 : Int) * 1 * ((77 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G027082P06AtanDown ^ 2)) * q11EdgeS002G027082P06AtanH1)) = N3.frac (198023585334548974679268349814140172658198232136022408390486508188131800325906958423510601169870217206574807802839308380577) (((77 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (198023585334548974679268349814140172658198232136022408390486508188131800325906958423510601169870217206574807802839308380577 : Int) * ((77 * 2 ^ 400 : Nat) : Int) = (198023585334548974679268349814140172658198232136022408390486508188131800325906958423510601169870217206574807802839308380577 : Int) * ((77 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G027082P06AtanDown ^ 2)) * q11EdgeS002G027082P06AtanH1)) = q11EdgeS002G027082P06AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G027082P06AtanDown ^ 2) 0 5 q11EdgeS002G027082P06AtanH1 q11EdgeS002G027082P06AtanH0 q11EdgeS002G027082P06AtanH1_exact hBridge33
theorem q11EdgeS002G027082P06AtanP0_exact : (q11EdgeS002G027082P06AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS002G027082P06AtanP0 := by
  have hBridge1 : q11EdgeS002G027082P06AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G027082P06AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_26e204f90d02607e : q11EdgeS002G027082P06AtanP1 = N3.frac (14877245839910777015625) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS002G027082P06AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G027082P06AtanP1_exact : (q11EdgeS002G027082P06AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS002G027082P06AtanP1 := by
  have hBridge1 : q11EdgeS002G027082P06AtanP1 = N3.frac (14877245839910777015625) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_26e204f90d02607e
  have hBridge2 : q11EdgeS002G027082P06AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G027082P06AtanDown = N3.frac (-121972315875) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-121972315875 : Int) * (-121972315875 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14877245839910777015625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G027082P06AtanDown * q11EdgeS002G027082P06AtanDown) = N3.frac (14877245839910777015625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G027082P06AtanDown ^ 2) = (q11EdgeS002G027082P06AtanDown * q11EdgeS002G027082P06AtanDown) := pow_two q11EdgeS002G027082P06AtanDown
  have hBridge10 : (q11EdgeS002G027082P06AtanDown ^ 2) = N3.frac (14877245839910777015625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (14877245839910777015625 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14877245839910777015625 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G027082P06AtanP0 * (q11EdgeS002G027082P06AtanDown ^ 2)) = N3.frac (14877245839910777015625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (14877245839910777015625 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (14877245839910777015625 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G027082P06AtanP0 * (q11EdgeS002G027082P06AtanDown ^ 2)) = q11EdgeS002G027082P06AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G027082P06AtanDown ^ 2) 0 q11EdgeS002G027082P06AtanP0 q11EdgeS002G027082P06AtanP1 q11EdgeS002G027082P06AtanP0_exact hBridge19
private theorem root158SharedFracBridge_b5d1d9cb3b0db0b6 : q11EdgeS002G027082P06AtanP2 = N3.frac (221332443781142521053757253240940781494140625) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS002G027082P06AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G027082P06AtanP2_exact : (q11EdgeS002G027082P06AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS002G027082P06AtanP2 := by
  have hBridge1 : q11EdgeS002G027082P06AtanP2 = N3.frac (221332443781142521053757253240940781494140625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_b5d1d9cb3b0db0b6
  have hBridge2 : q11EdgeS002G027082P06AtanP1 = N3.frac (14877245839910777015625) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_26e204f90d02607e
  have hBridge3 : q11EdgeS002G027082P06AtanDown = N3.frac (-121972315875) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-121972315875 : Int) * (-121972315875 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14877245839910777015625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G027082P06AtanDown * q11EdgeS002G027082P06AtanDown) = N3.frac (14877245839910777015625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G027082P06AtanDown ^ 2) = (q11EdgeS002G027082P06AtanDown * q11EdgeS002G027082P06AtanDown) := pow_two q11EdgeS002G027082P06AtanDown
  have hBridge10 : (q11EdgeS002G027082P06AtanDown ^ 2) = N3.frac (14877245839910777015625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (14877245839910777015625 : Int) * (14877245839910777015625 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (221332443781142521053757253240940781494140625 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G027082P06AtanP1 * (q11EdgeS002G027082P06AtanDown ^ 2)) = N3.frac (221332443781142521053757253240940781494140625) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (221332443781142521053757253240940781494140625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (221332443781142521053757253240940781494140625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G027082P06AtanP1 * (q11EdgeS002G027082P06AtanDown ^ 2)) = q11EdgeS002G027082P06AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G027082P06AtanDown ^ 2) 1 q11EdgeS002G027082P06AtanP1 q11EdgeS002G027082P06AtanP2 q11EdgeS002G027082P06AtanP1_exact hBridge19
private theorem root158SharedFracBridge_795392598a1ec737 : q11EdgeS002G027082P06AtanP3 = N3.frac (3292817178480288500620957067072985267229093220198698001861572265625) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS002G027082P06AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G027082P06AtanP3_exact : (q11EdgeS002G027082P06AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS002G027082P06AtanP3 := by
  have hBridge1 : q11EdgeS002G027082P06AtanP3 = N3.frac (3292817178480288500620957067072985267229093220198698001861572265625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_795392598a1ec737
  have hBridge2 : q11EdgeS002G027082P06AtanP2 = N3.frac (221332443781142521053757253240940781494140625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_b5d1d9cb3b0db0b6
  have hBridge3 : q11EdgeS002G027082P06AtanDown = N3.frac (-121972315875) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-121972315875 : Int) * (-121972315875 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14877245839910777015625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G027082P06AtanDown * q11EdgeS002G027082P06AtanDown) = N3.frac (14877245839910777015625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G027082P06AtanDown ^ 2) = (q11EdgeS002G027082P06AtanDown * q11EdgeS002G027082P06AtanDown) := pow_two q11EdgeS002G027082P06AtanDown
  have hBridge10 : (q11EdgeS002G027082P06AtanDown ^ 2) = N3.frac (14877245839910777015625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (221332443781142521053757253240940781494140625 : Int) * (14877245839910777015625 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (3292817178480288500620957067072985267229093220198698001861572265625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G027082P06AtanP2 * (q11EdgeS002G027082P06AtanDown ^ 2)) = N3.frac (3292817178480288500620957067072985267229093220198698001861572265625) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3292817178480288500620957067072985267229093220198698001861572265625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (3292817178480288500620957067072985267229093220198698001861572265625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G027082P06AtanP2 * (q11EdgeS002G027082P06AtanDown ^ 2)) = q11EdgeS002G027082P06AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G027082P06AtanDown ^ 2) 2 q11EdgeS002G027082P06AtanP2 q11EdgeS002G027082P06AtanP3 q11EdgeS002G027082P06AtanP2_exact hBridge19
private theorem root158SharedFracBridge_21afce60d0f15ebf : q11EdgeS002G027082P06AtanP4 = N3.frac (48988050670132614642197692575793775213072316645690697237680181378413467466831207275390625) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS002G027082P06AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G027082P06AtanP4_exact : (q11EdgeS002G027082P06AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS002G027082P06AtanP4 := by
  have hBridge1 : q11EdgeS002G027082P06AtanP4 = N3.frac (48988050670132614642197692575793775213072316645690697237680181378413467466831207275390625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_21afce60d0f15ebf
  have hBridge2 : q11EdgeS002G027082P06AtanP3 = N3.frac (3292817178480288500620957067072985267229093220198698001861572265625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_795392598a1ec737
  have hBridge3 : q11EdgeS002G027082P06AtanDown = N3.frac (-121972315875) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-121972315875 : Int) * (-121972315875 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14877245839910777015625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G027082P06AtanDown * q11EdgeS002G027082P06AtanDown) = N3.frac (14877245839910777015625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G027082P06AtanDown ^ 2) = (q11EdgeS002G027082P06AtanDown * q11EdgeS002G027082P06AtanDown) := pow_two q11EdgeS002G027082P06AtanDown
  have hBridge10 : (q11EdgeS002G027082P06AtanDown ^ 2) = N3.frac (14877245839910777015625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3292817178480288500620957067072985267229093220198698001861572265625 : Int) * (14877245839910777015625 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (48988050670132614642197692575793775213072316645690697237680181378413467466831207275390625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G027082P06AtanP3 * (q11EdgeS002G027082P06AtanDown ^ 2)) = N3.frac (48988050670132614642197692575793775213072316645690697237680181378413467466831207275390625) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (48988050670132614642197692575793775213072316645690697237680181378413467466831207275390625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (48988050670132614642197692575793775213072316645690697237680181378413467466831207275390625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G027082P06AtanP3 * (q11EdgeS002G027082P06AtanDown ^ 2)) = q11EdgeS002G027082P06AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G027082P06AtanDown ^ 2) 3 q11EdgeS002G027082P06AtanP3 q11EdgeS002G027082P06AtanP4 q11EdgeS002G027082P06AtanP3_exact hBridge19
private theorem root158SharedFracBridge_57f7937c32ebb157 : q11EdgeS002G027082P06AtanP5 = N3.frac (728807273037568793354455759775428126046224134927206465802153456171726830186516565649900258518755435943603515625) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS002G027082P06AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G027082P06AtanP5_exact : (q11EdgeS002G027082P06AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS002G027082P06AtanP5 := by
  have hBridge1 : q11EdgeS002G027082P06AtanP5 = N3.frac (728807273037568793354455759775428126046224134927206465802153456171726830186516565649900258518755435943603515625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_57f7937c32ebb157
  have hBridge2 : q11EdgeS002G027082P06AtanP4 = N3.frac (48988050670132614642197692575793775213072316645690697237680181378413467466831207275390625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_21afce60d0f15ebf
  have hBridge3 : q11EdgeS002G027082P06AtanDown = N3.frac (-121972315875) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-121972315875 : Int) * (-121972315875 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14877245839910777015625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G027082P06AtanDown * q11EdgeS002G027082P06AtanDown) = N3.frac (14877245839910777015625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G027082P06AtanDown ^ 2) = (q11EdgeS002G027082P06AtanDown * q11EdgeS002G027082P06AtanDown) := pow_two q11EdgeS002G027082P06AtanDown
  have hBridge10 : (q11EdgeS002G027082P06AtanDown ^ 2) = N3.frac (14877245839910777015625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (48988050670132614642197692575793775213072316645690697237680181378413467466831207275390625 : Int) * (14877245839910777015625 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (728807273037568793354455759775428126046224134927206465802153456171726830186516565649900258518755435943603515625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G027082P06AtanP4 * (q11EdgeS002G027082P06AtanDown ^ 2)) = N3.frac (728807273037568793354455759775428126046224134927206465802153456171726830186516565649900258518755435943603515625) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (728807273037568793354455759775428126046224134927206465802153456171726830186516565649900258518755435943603515625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (728807273037568793354455759775428126046224134927206465802153456171726830186516565649900258518755435943603515625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G027082P06AtanP4 * (q11EdgeS002G027082P06AtanDown ^ 2)) = q11EdgeS002G027082P06AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G027082P06AtanDown ^ 2) 4 q11EdgeS002G027082P06AtanP4 q11EdgeS002G027082P06AtanP5 q11EdgeS002G027082P06AtanP4_exact hBridge19
private theorem root158SharedFracBridge_cf610fffda8e79f2 : q11EdgeS002G027082P06AtanP6 = N3.frac (10842644970894888134711779238345575212349111881854223309657831734611780800347377770119565671590419158883234500535763800144195556640625) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS002G027082P06AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G027082P06AtanP6_exact : (q11EdgeS002G027082P06AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS002G027082P06AtanP6 := by
  have hBridge1 : q11EdgeS002G027082P06AtanP6 = N3.frac (10842644970894888134711779238345575212349111881854223309657831734611780800347377770119565671590419158883234500535763800144195556640625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_cf610fffda8e79f2
  have hBridge2 : q11EdgeS002G027082P06AtanP5 = N3.frac (728807273037568793354455759775428126046224134927206465802153456171726830186516565649900258518755435943603515625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_57f7937c32ebb157
  have hBridge3 : q11EdgeS002G027082P06AtanDown = N3.frac (-121972315875) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-121972315875 : Int) * (-121972315875 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14877245839910777015625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G027082P06AtanDown * q11EdgeS002G027082P06AtanDown) = N3.frac (14877245839910777015625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G027082P06AtanDown ^ 2) = (q11EdgeS002G027082P06AtanDown * q11EdgeS002G027082P06AtanDown) := pow_two q11EdgeS002G027082P06AtanDown
  have hBridge10 : (q11EdgeS002G027082P06AtanDown ^ 2) = N3.frac (14877245839910777015625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (728807273037568793354455759775428126046224134927206465802153456171726830186516565649900258518755435943603515625 : Int) * (14877245839910777015625 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (10842644970894888134711779238345575212349111881854223309657831734611780800347377770119565671590419158883234500535763800144195556640625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G027082P06AtanP5 * (q11EdgeS002G027082P06AtanDown ^ 2)) = N3.frac (10842644970894888134711779238345575212349111881854223309657831734611780800347377770119565671590419158883234500535763800144195556640625) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (10842644970894888134711779238345575212349111881854223309657831734611780800347377770119565671590419158883234500535763800144195556640625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (10842644970894888134711779238345575212349111881854223309657831734611780800347377770119565671590419158883234500535763800144195556640625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G027082P06AtanP5 * (q11EdgeS002G027082P06AtanDown ^ 2)) = q11EdgeS002G027082P06AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G027082P06AtanDown ^ 2) 5 q11EdgeS002G027082P06AtanP5 q11EdgeS002G027082P06AtanP6 q11EdgeS002G027082P06AtanP5_exact hBridge19
def q11EdgeS002G027082P06AtanSeries : QI := ⟨((-379595621741664414300834038261605288297381651051330987806043155310243844710695873145343509045294653423325242783590058046156884389458072464867231802634346828375 : Rat) / (1001 * 2 ^ 520)), ((-379595621738335878614301917430535871848199907553796421789650216381274659153573619270850384136204060586864280220091343803730235269939029999800983597023707393449 : Rat) / (1001 * 2 ^ 520))⟩
def q11EdgeS002G027082P06AtanShifted : QI := ⟨((220351085397078589292971861512112860511100659422721805611412825835520569861629454474743564099647152091429946090981443244745504934066355932247435908603163615150501905061302461 : Rat) / (477313995361328125 * 2 ^ 520)), ((220351085398665758793992189694743474207141111520335636476738583655846723746481917146566042220294413970700330290028927762777065224985619201653471959208153523074384676705611587 : Rat) / (477313995361328125 * 2 ^ 520))⟩
def q11EdgeS002G027082P06AtanPositive : QI := ⟨((2353134801096945011203004324512523021007240312249878425510792785974444071162929377587723507524137513972263761487510304949470625381651280288024724927304618048423939737977278653 : Rat) / (477313995361328125 * 2 ^ 520)), ((2353134801098532180712216312691413729732988771563803323254540690514992994683463776908206560470287473925129529092603364620772279599599762635131327162415686152463777149914001219 : Rat) / (477313995361328125 * 2 ^ 520))⟩
def q11EdgeS002G027082P06AtanValue : QI := ⟨((1579227578239 : Rat) / 1099511627776), ((1579227578241 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_13ac4ceb4255467b : q11EdgeS002G027082P06AtanSeries.lo = N3.frac (-379595621741664414300834038261605288297381651051330987806043155310243844710695873145343509045294653423325242783590058046156884389458072464867231802634346828375) (((1001 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G027082P06AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_fb4409e83a904207 : q11EdgeS002G027082P06AtanSeries.hi = N3.frac (-379595621738335878614301917430535871848199907553796421789650216381274659153573619270850384136204060586864280220091343803730235269939029999800983597023707393449) (((1001 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G027082P06AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G027082P06AtanSeries_exact : atser q11EdgeS002G027082P06AtanRatio = q11EdgeS002G027082P06AtanSeries := by
  refine q11Atser082_exact q11EdgeS002G027082P06AtanRatio q11EdgeS002G027082P06AtanDown q11EdgeS002G027082P06AtanUp q11EdgeS002G027082P06AtanH0 q11EdgeS002G027082P06AtanP6 q11EdgeS002G027082P06AtanSeries
    q11EdgeS002G027082P06AtanDown_exact q11EdgeS002G027082P06AtanUp_exact q11EdgeS002G027082P06AtanH0_exact q11EdgeS002G027082P06AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G027082P06AtanDown = N3.frac (-121972315875) (1099511627776) := rfl
  have hBridge5 : q11EdgeS002G027082P06AtanUp = N3.frac (-60986157937) (549755813888) := rfl
  have hBridge6 : q11EdgeS002G027082P06AtanH0 = N3.frac (198023585334548974679268349814140172658198232136022408390486508188131800325906958423510601169870217206574807802839308380577) (((77 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_e78e358fdc7a5196
  have hBridge7 : q11EdgeS002G027082P06AtanP6 = N3.frac (10842644970894888134711779238345575212349111881854223309657831734611780800347377770119565671590419158883234500535763800144195556640625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_cf610fffda8e79f2
  have hInt8 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-121972315875 : Int) * 1 < (0 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 121972315874 rfl
  have hBridge11 : q11EdgeS002G027082P06AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((77 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt14 : (((77 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt15 : (-121972315875 : Int) * (198023585334548974679268349814140172658198232136022408390486508188131800325906958423510601169870217206574807802839308380577 : Int) * (((77 * 2 ^ 440 : Nat) : Int) : Int) = (-24153395301125625090237095977420302680992793178461501162282670721648585875483951478692927072302554665875202584145330843662272558759875 : Int) * 1099511627776 * ((77 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS002G027082P06AtanDown * q11EdgeS002G027082P06AtanH0) = N3.frac (-24153395301125625090237095977420302680992793178461501162282670721648585875483951478692927072302554665875202584145330843662272558759875) (((77 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS002G027082P06AtanDown) = N3.frac (121972315875) (1099511627776) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-121972315875) (1099511627776))
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (121972315875 : Int) * (10842644970894888134711779238345575212349111881854223309657831734611780800347377770119565671590419158883234500535763800144195556640625 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (1322502517310471476989854689342753412209216075229239006228372990501667298276230671104976800613033119270957690741046038965578190982341766357421875 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS002G027082P06AtanDown) * q11EdgeS002G027082P06AtanP6) = N3.frac (1322502517310471476989854689342753412209216075229239006228372990501667298276230671104976800613033119270957690741046038965578190982341766357421875) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1322502517310471476989854689342753412209216075229239006228372990501667298276230671104976800613033119270957690741046038965578190982341766357421875 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (1322502517310471476989854689342753412209216075229239006228372990501667298276230671104976800613033119270957690741046038965578190982341766357421875 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS002G027082P06AtanDown) * q11EdgeS002G027082P06AtanP6) / (13 : Rat)) = N3.frac (1322502517310471476989854689342753412209216075229239006228372990501667298276230671104976800613033119270957690741046038965578190982341766357421875) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((77 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt33 : ((-24153395301125625090237095977420302680992793178461501162282670721648585875483951478692927072302554665875202584145330843662272558759875 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (1322502517310471476989854689342753412209216075229239006228372990501667298276230671104976800613033119270957690741046038965578190982341766357421875 : Int) * ((77 * 2 ^ 440 : Nat) : Int)) * (((1001 * 2 ^ 520 : Nat) : Int) : Int) = (-379595621741664414300834038261605288297381651051330987806043155310243844710695873145343509045294653423325242783590058046156884389458072464867231802634346828375 : Int) * ((77 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS002G027082P06AtanDown * q11EdgeS002G027082P06AtanH0) - (((-q11EdgeS002G027082P06AtanDown) * q11EdgeS002G027082P06AtanP6) / (13 : Rat))) = N3.frac (-379595621741664414300834038261605288297381651051330987806043155310243844710695873145343509045294653423325242783590058046156884389458072464867231802634346828375) (((1001 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((77 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt36 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt38 : ((-24153395301125625090237095977420302680992793178461501162282670721648585875483951478692927072302554665875202584145330843662272558759875 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (1322502517310471476989854689342753412209216075229239006228372990501667298276230671104976800613033119270957690741046038965578190982341766357421875 : Int) * ((77 * 2 ^ 440 : Nat) : Int)) * (((1001 * 2 ^ 520 : Nat) : Int) : Int) = (-379595621741460748913168225654148850675222867025850768530457852503284675270158616381408969521944486996030835683222330561782763299457373423455951170615303859625 : Int) * ((77 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS002G027082P06AtanDown * q11EdgeS002G027082P06AtanH0) + (((-q11EdgeS002G027082P06AtanDown) * q11EdgeS002G027082P06AtanP6) / (13 : Rat))) = N3.frac (-379595621741460748913168225654148850675222867025850768530457852503284675270158616381408969521944486996030835683222330561782763299457373423455951170615303859625) (((1001 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-60986157937 : Int) * 1099511627776 - (-121972315875 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge44 : (q11EdgeS002G027082P06AtanUp - q11EdgeS002G027082P06AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt48 : ((-379595621741460748913168225654148850675222867025850768530457852503284675270158616381408969521944486996030835683222330561782763299457373423455951170615303859625 : Int) * 1099511627776 + (1 : Int) * ((1001 * 2 ^ 520 : Nat) : Int)) * (((1001 * 2 ^ 520 : Nat) : Int) : Int) = (-379595621738335878614301917430535871848199907553796421789650216381274659153573619270850384136204060586864280220091343803730235269939029999800983597023707393449 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS002G027082P06AtanDown * q11EdgeS002G027082P06AtanH0) + (((-q11EdgeS002G027082P06AtanDown) * q11EdgeS002G027082P06AtanP6) / (13 : Rat))) + (q11EdgeS002G027082P06AtanUp - q11EdgeS002G027082P06AtanDown)) = N3.frac (-379595621738335878614301917430535871848199907553796421789650216381274659153573619270850384136204060586864280220091343803730235269939029999800983597023707393449) (((1001 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS002G027082P06AtanSeries.lo = N3.frac (-379595621741664414300834038261605288297381651051330987806043155310243844710695873145343509045294653423325242783590058046156884389458072464867231802634346828375) (((1001 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_13ac4ceb4255467b
  have hBridge53 : q11EdgeS002G027082P06AtanSeries.hi = N3.frac (-379595621738335878614301917430535871848199907553796421789650216381274659153573619270850384136204060586864280220091343803730235269939029999800983597023707393449) (((1001 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_fb4409e83a904207
  have hInt54 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt55 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt56 : (-379595621741664414300834038261605288297381651051330987806043155310243844710695873145343509045294653423325242783590058046156884389458072464867231802634346828375 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) = (-379595621741664414300834038261605288297381651051330987806043155310243844710695873145343509045294653423325242783590058046156884389458072464867231802634346828375 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS002G027082P06AtanDown * q11EdgeS002G027082P06AtanH0) - (((-q11EdgeS002G027082P06AtanDown) * q11EdgeS002G027082P06AtanP6) / (13 : Rat))) = q11EdgeS002G027082P06AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt59 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt60 : (-379595621738335878614301917430535871848199907553796421789650216381274659153573619270850384136204060586864280220091343803730235269939029999800983597023707393449 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) = (-379595621738335878614301917430535871848199907553796421789650216381274659153573619270850384136204060586864280220091343803730235269939029999800983597023707393449 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS002G027082P06AtanDown * q11EdgeS002G027082P06AtanH0) + (((-q11EdgeS002G027082P06AtanDown) * q11EdgeS002G027082P06AtanP6) / (13 : Rat))) + (q11EdgeS002G027082P06AtanUp - q11EdgeS002G027082P06AtanDown)) = q11EdgeS002G027082P06AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_1caa9f35f654d8fa : q11EdgeS002G027082P06AtanShifted.lo = N3.frac (220351085397078589292971861512112860511100659422721805611412825835520569861629454474743564099647152091429946090981443244745504934066355932247435908603163615150501905061302461) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G027082P06AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_7fa1850ad0f3df67 : q11EdgeS002G027082P06AtanShifted.hi = N3.frac (220351085398665758793992189694743474207141111520335636476738583655846723746481917146566042220294413970700330290028927762777065224985619201653471959208153523074384676705611587) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G027082P06AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G027082P06AtanShifted_exact : atanS q11EdgeS002G027082P06AtanReduced = q11EdgeS002G027082P06AtanShifted := by
  refine q11AtanS082_exact q11EdgeS002G027082P06AtanReduced q11EdgeS002G027082P06AtanRatio q11EdgeS002G027082P06AtanIndex q11EdgeS002G027082P06AtanSeries q11EdgeS002G027082P06AtanShifted
    q11EdgeS002G027082P06AtanIndex_exact q11EdgeS002G027082P06AtanRatio_exact q11EdgeS002G027082P06AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS002G027082P06AtanSeries.lo = N3.frac (-379595621741664414300834038261605288297381651051330987806043155310243844710695873145343509045294653423325242783590058046156884389458072464867231802634346828375) (((1001 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_13ac4ceb4255467b
  have hBridge9 : q11EdgeS002G027082P06AtanSeries.hi = N3.frac (-379595621738335878614301917430535871848199907553796421789650216381274659153573619270850384136204060586864280220091343803730235269939029999800983597023707393449) (((1001 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_fb4409e83a904207
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt12 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt13 : ((244978663126864154172 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) + (-379595621741664414300834038261605288297381651051330987806043155310243844710695873145343509045294653423325242783590058046156884389458072464867231802634346828375 : Int) * 1000000000000000000000) * (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) = (220351085397078589292971861512112860511100659422721805611412825835520569861629454474743564099647152091429946090981443244745504934066355932247435908603163615150501905061302461 : Int) * 1000000000000000000000 * ((1001 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS002G027082P06AtanSeries.lo) = N3.frac (220351085397078589292971861512112860511100659422721805611412825835520569861629454474743564099647152091429946090981443244745504934066355932247435908603163615150501905061302461) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt17 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt18 : ((244978663126864154174 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) + (-379595621738335878614301917430535871848199907553796421789650216381274659153573619270850384136204060586864280220091343803730235269939029999800983597023707393449 : Int) * 1000000000000000000000) * (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) = (220351085398665758793992189694743474207141111520335636476738583655846723746481917146566042220294413970700330290028927762777065224985619201653471959208153523074384676705611587 : Int) * 1000000000000000000000 * ((1001 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS002G027082P06AtanSeries.hi) = N3.frac (220351085398665758793992189694743474207141111520335636476738583655846723746481917146566042220294413970700330290028927762777065224985619201653471959208153523074384676705611587) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS002G027082P06AtanShifted.lo = N3.frac (220351085397078589292971861512112860511100659422721805611412825835520569861629454474743564099647152091429946090981443244745504934066355932247435908603163615150501905061302461) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1caa9f35f654d8fa
  have hBridge21 : q11EdgeS002G027082P06AtanShifted.hi = N3.frac (220351085398665758793992189694743474207141111520335636476738583655846723746481917146566042220294413970700330290028927762777065224985619201653471959208153523074384676705611587) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7fa1850ad0f3df67
  have hInt22 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt23 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt24 : (220351085397078589292971861512112860511100659422721805611412825835520569861629454474743564099647152091429946090981443244745504934066355932247435908603163615150501905061302461 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (220351085397078589292971861512112860511100659422721805611412825835520569861629454474743564099647152091429946090981443244745504934066355932247435908603163615150501905061302461 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS002G027082P06AtanSeries.lo) = q11EdgeS002G027082P06AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt27 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt28 : (220351085398665758793992189694743474207141111520335636476738583655846723746481917146566042220294413970700330290028927762777065224985619201653471959208153523074384676705611587 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (220351085398665758793992189694743474207141111520335636476738583655846723746481917146566042220294413970700330290028927762777065224985619201653471959208153523074384676705611587 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS002G027082P06AtanSeries.hi) = q11EdgeS002G027082P06AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS002G027082P06AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_119a96ee2912ac7f : q11EdgeS002G027082P06AtanPositive.lo = N3.frac (2353134801096945011203004324512523021007240312249878425510792785974444071162929377587723507524137513972263761487510304949470625381651280288024724927304618048423939737977278653) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G027082P06AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_d7b019015e7b54a6 : q11EdgeS002G027082P06AtanPositive.hi = N3.frac (2353134801098532180712216312691413729732988771563803323254540690514992994683463776908206560470287473925129529092603364620772279599599762635131327162415686152463777149914001219) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G027082P06AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G027082P06AtanPositive_exact : atanP q11EdgeS002G027082P06AtanMagnitude = q11EdgeS002G027082P06AtanPositive := by
  refine q11AtanP082_exact q11EdgeS002G027082P06AtanMagnitude q11EdgeS002G027082P06AtanReduced q11EdgeS002G027082P06AtanShifted q11EdgeS002G027082P06AtanPositive
    q11EdgeS002G027082P06AtanReduced_exact q11EdgeS002G027082P06AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G027082P06AtanMagnitude = N3.frac (2330908472664244803163) (315404825850000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (315404825850000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 315404825849999999999 rfl
  have hInt7 : (1 : Int) * 315404825850000000000 < (2330908472664244803163 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2015503646814244803162 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS002G027082P06AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS002G027082P06AtanShifted.lo = N3.frac (220351085397078589292971861512112860511100659422721805611412825835520569861629454474743564099647152091429946090981443244745504934066355932247435908603163615150501905061302461) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1caa9f35f654d8fa
  have hBridge24 : q11EdgeS002G027082P06AtanShifted.hi = N3.frac (220351085398665758793992189694743474207141111520335636476738583655846723746481917146566042220294413970700330290028927762777065224985619201653471959208153523074384676705611587) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7fa1850ad0f3df67
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt32 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt33 : ((157079632679489661923 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) - (220351085398665758793992189694743474207141111520335636476738583655846723746481917146566042220294413970700330290028927762777065224985619201653471959208153523074384676705611587 : Int) * 100000000000000000000) * (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) = (2353134801096945011203004324512523021007240312249878425510792785974444071162929377587723507524137513972263761487510304949470625381651280288024724927304618048423939737977278653 : Int) * 100000000000000000000 * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G027082P06AtanShifted.hi) = N3.frac (2353134801096945011203004324512523021007240312249878425510792785974444071162929377587723507524137513972263761487510304949470625381651280288024724927304618048423939737977278653) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt42 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt43 : ((314159265358979323847 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) - (220351085397078589292971861512112860511100659422721805611412825835520569861629454474743564099647152091429946090981443244745504934066355932247435908603163615150501905061302461 : Int) * 200000000000000000000) * (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) = (2353134801098532180712216312691413729732988771563803323254540690514992994683463776908206560470287473925129529092603364620772279599599762635131327162415686152463777149914001219 : Int) * 200000000000000000000 * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G027082P06AtanShifted.lo) = N3.frac (2353134801098532180712216312691413729732988771563803323254540690514992994683463776908206560470287473925129529092603364620772279599599762635131327162415686152463777149914001219) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS002G027082P06AtanPositive.lo = N3.frac (2353134801096945011203004324512523021007240312249878425510792785974444071162929377587723507524137513972263761487510304949470625381651280288024724927304618048423939737977278653) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_119a96ee2912ac7f
  have hBridge46 : q11EdgeS002G027082P06AtanPositive.hi = N3.frac (2353134801098532180712216312691413729732988771563803323254540690514992994683463776908206560470287473925129529092603364620772279599599762635131327162415686152463777149914001219) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d7b019015e7b54a6
  have hInt47 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt48 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt49 : (2353134801096945011203004324512523021007240312249878425510792785974444071162929377587723507524137513972263761487510304949470625381651280288024724927304618048423939737977278653 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (2353134801096945011203004324512523021007240312249878425510792785974444071162929377587723507524137513972263761487510304949470625381651280288024724927304618048423939737977278653 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G027082P06AtanShifted.hi) = q11EdgeS002G027082P06AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt52 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt53 : (2353134801098532180712216312691413729732988771563803323254540690514992994683463776908206560470287473925129529092603364620772279599599762635131327162415686152463777149914001219 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (2353134801098532180712216312691413729732988771563803323254540690514992994683463776908206560470287473925129529092603364620772279599599762635131327162415686152463777149914001219 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G027082P06AtanShifted.lo) = q11EdgeS002G027082P06AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS002G027082P06AtanValue_exact : atanI q11EdgeS002G027082P06AtanArgument = q11EdgeS002G027082P06AtanValue := by
  refine q11AtanI082_exact q11EdgeS002G027082P06AtanArgument q11EdgeS002G027082P06AtanMagnitude q11EdgeS002G027082P06AtanPositive q11EdgeS002G027082P06AtanValue
    q11EdgeS002G027082P06AtanMagnitude_exact q11EdgeS002G027082P06AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G027082P06AtanArgument = N3.frac (2330908472664244803163) (315404825850000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (315404825850000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 315404825849999999999 rfl
  have hInt7 : (0 : Int) * 315404825850000000000 ≤ (2330908472664244803163 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2330908472664244803163 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS002G027082P06AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G027082P06AtanPositive.lo = N3.frac (2353134801096945011203004324512523021007240312249878425510792785974444071162929377587723507524137513972263761487510304949470625381651280288024724927304618048423939737977278653) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_119a96ee2912ac7f
  have hBridge10 : q11EdgeS002G027082P06AtanPositive.hi = N3.frac (2353134801098532180712216312691413729732988771563803323254540690514992994683463776908206560470287473925129529092603364620772279599599762635131327162415686152463777149914001219) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d7b019015e7b54a6
  have hInt11 : 0 < ((477313995361328125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt12 : (1579227578239 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) ≤ (2353134801096945011203004324512523021007240312249878425510792785974444071162929377587723507524137513972263761487510304949470625381651280288024724927304618048423939737977278653 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 230865464222441721999131383349396707282104822841913374667106061769682355118820412076453405989337339466108914878135871542037626728338900842854327477527940630328577462766665728 rfl
  have hInt13 : (2353134801096945011203004324512523021007240312249878425510792785974444071162929377587723507524137513972263761487510304949470625381651280288024724927304618048423939737977278653 : Int) * 1099511627776 < ((1579227578239 : Int)+1) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1407466535029577283942470059912816668402324521202640552469281267962432609981719202642623275219777691187909870527707943998075610172876738380336600580954747369671422537233334271 rfl
  have hBridge14 : (rdn q11EdgeS002G027082P06AtanPositive.lo) = N3.frac (1579227578239) 1099511627776 := root129_rdn_cert (1579227578239 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((477313995361328125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt16 : ((1579227578241 : Int)-1) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) < (2353134801098532180712216312691413729732988771563803323254540690514992994683463776908206560470287473925129529092603364620772279599599762635131327162415686152463777149914001219 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 337644795600530865682922973137158595775347980439967695898727028664877348284990640800711664752874684315689316625473397899956490603104528943193750645881006979257458715938258943 rfl
  have hInt17 : (2353134801098532180712216312691413729732988771563803323254540690514992994683463776908206560470287473925129529092603364620772279599599762635131327162415686152463777149914001219 : Int) * 1099511627776 ≤ (1579227578241 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1300687203651488140258678470125054779909081363604586231237660301067237616815548973918365016456240346338329468780370417640156746298111110279997177412601681020742541284061741056 rfl
  have hBridge18 : (rup q11EdgeS002G027082P06AtanPositive.hi) = N3.frac (1579227578241) 1099511627776 := root129_rup_cert (1579227578241 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS002G027082P06AtanValue.lo = N3.frac (1579227578239) (1099511627776) := rfl
  have hBridge20 : q11EdgeS002G027082P06AtanValue.hi = N3.frac (1579227578241) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1579227578239 : Int) * 1099511627776 = (1579227578239 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS002G027082P06AtanPositive.lo) = q11EdgeS002G027082P06AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1579227578241 : Int) * 1099511627776 = (1579227578241 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS002G027082P06AtanPositive.hi) = q11EdgeS002G027082P06AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS002G027082P06 : EV := ⟨⟨((-714693386393 : Rat) / 1099511627776), ((-357346693195 : Rat) / 549755813888)⟩, ⟨((742607207627 : Rat) / 2199023255552), ((742607207629 : Rat) / 2199023255552)⟩, ⟨((1579227578239 : Rat) / 1099511627776), ((1579227578241 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS002G027082P06AtU_exact : edge q11EdgeS002G027082P06U q11EdgeS002G027082Y = q11EdgeS002G027082P06 := by
  refine q11Edge082_exact q11EdgeS002G027082P06U q11EdgeS002G027082Y q11EdgeS002G027082P06LogArgument q11EdgeS002G027082P06AtanArgument q11EdgeS002G027082P06LogValue q11EdgeS002G027082P06AtanValue q11EdgeS002G027082P06
    q11EdgeS002G027082P06LogArgument_exact q11EdgeS002G027082P06AtanArgument_exact q11EdgeS002G027082P06LogValue_exact q11EdgeS002G027082P06AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G027082P06U = N3.frac (6992725417992734409489) (5034145872028573805000) := rfl
  have hBridge5 : q11EdgeS002G027082Y = N3.frac (189242895510000000) (1006829174405714761) := rfl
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
  have hInt17 : 0 < (5034145872028573805000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5034145872028573804999 rfl
  have hInt18 : (0 : Int) * 5034145872028573805000 ≤ (6992725417992734409489 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6992725417992734409489 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS002G027082P06U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1006829174405714761 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1006829174405714760 rfl
  have hInt22 : (0 : Int) * 1006829174405714761 ≤ (189242895510000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 189242895510000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS002G027082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS002G027082P06LogValue.lo = N3.frac (742607207627) (1099511627776) := rfl
  have hBridge25 : q11EdgeS002G027082P06LogValue.hi = N3.frac (742607207629) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (742607207627 : Int) * (2199023255552 : Int) = (742607207627 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G027082P06LogValue.lo) = N3.frac (742607207627) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (742607207629 : Int) * (2199023255552 : Int) = (742607207629 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G027082P06LogValue.hi) = N3.frac (742607207629) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS002G027082P06AtanValue.lo = N3.frac (1579227578239) (1099511627776) := rfl
  have hBridge37 : q11EdgeS002G027082P06AtanValue.hi = N3.frac (1579227578241) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((742607207627 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1456416047925 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G027082P06LogValue.lo) - (1 : Rat)) = N3.frac (-1456416047925) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5034145872028573805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (442808153777277453721544320614400 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (6992725417992734409489 : Int) * (-1456416047925 : Int) * (442808153777277453721544320614400 : Int) = (-407372700699906877401285119950413 : Int) * 5034145872028573805000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS002G027082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G027082P06LogValue.lo) - (1 : Rat))) = N3.frac (-407372700699906877401285119950413) (442808153777277453721544320614400) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1006829174405714761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (8648596753462450267998912512 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (189242895510000000 : Int) * (1579227578239 : Int) * (8648596753462450267998912512 : Int) = (2334824996681198646928828125 : Int) * 1006829174405714761 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS002G027082Y * q11EdgeS002G027082P06AtanValue.lo) = N3.frac (2334824996681198646928828125) (8648596753462450267998912512) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (442808153777277453721544320614400 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (8648596753462450267998912512 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (442808153777277453721544320614400 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-407372700699906877401285119950413 : Int) * 8648596753462450267998912512 + (2334824996681198646928828125 : Int) * 442808153777277453721544320614400) * (442808153777277453721544320614400 : Int) = (-287829660869829506678529119950413 : Int) * 442808153777277453721544320614400 * 8648596753462450267998912512 := rfl
  have hBridge57 : ((q11EdgeS002G027082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G027082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS002G027082Y * q11EdgeS002G027082P06AtanValue.lo)) = N3.frac (-287829660869829506678529119950413) (442808153777277453721544320614400) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((742607207629 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1456416047923 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G027082P06LogValue.hi) - (1 : Rat)) = N3.frac (-1456416047923) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5034145872028573805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (11070203844431936343038608015360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (6992725417992734409489 : Int) * (-1456416047923 : Int) * (11070203844431936343038608015360000 : Int) = (-10184317517483686484196142529941347 : Int) * 5034145872028573805000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS002G027082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G027082P06LogValue.hi) - (1 : Rat))) = N3.frac (-10184317517483686484196142529941347) (11070203844431936343038608015360000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1006829174405714761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (8648596753462450267998912512 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (189242895510000000 : Int) * (1579227578241 : Int) * (8648596753462450267998912512 : Int) = (2334824996684155567171171875 : Int) * 1006829174405714761 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS002G027082Y * q11EdgeS002G027082P06AtanValue.hi) = N3.frac (2334824996684155567171171875) (8648596753462450267998912512) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (11070203844431936343038608015360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (8648596753462450267998912512 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (11070203844431936343038608015360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-10184317517483686484196142529941347 : Int) * 8648596753462450267998912512 + (2334824996684155567171171875 : Int) * 11070203844431936343038608015360000) * (11070203844431936343038608015360000 : Int) = (-7195741521727967358217042529941347 : Int) * 11070203844431936343038608015360000 * 8648596753462450267998912512 := rfl
  have hBridge77 : ((q11EdgeS002G027082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G027082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS002G027082Y * q11EdgeS002G027082P06AtanValue.hi)) = N3.frac (-7195741521727967358217042529941347) (11070203844431936343038608015360000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (442808153777277453721544320614400 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-714693386393 : Int) * 442808153777277453721544320614400 ≤ (-287829660869829506678529119950413 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 314424760474235135446700326387712 rfl
  have hInt80 : (-287829660869829506678529119950413 : Int) * 1099511627776 < ((-714693386393 : Int)+1) * 442808153777277453721544320614400 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 128383393303042318274843994226687 rfl
  have hBridge81 : (rdn ((q11EdgeS002G027082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G027082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS002G027082Y * q11EdgeS002G027082P06AtanValue.lo))) = N3.frac (-714693386393) 1099511627776 := root129_rdn_cert (-714693386393 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (11070203844431936343038608015360000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-714693386390 : Int)-1) * 11070203844431936343038608015360000 < (-7195741521727967358217042529941347 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5258872418592480152042485189705727 rfl
  have hInt84 : (-7195741521727967358217042529941347 : Int) * 1099511627776 ≤ (-714693386390 : Int) * 11070203844431936343038608015360000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5811331425839456190996122825654272 rfl
  have hBridge85 : (rup ((q11EdgeS002G027082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G027082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS002G027082Y * q11EdgeS002G027082P06AtanValue.hi))) = N3.frac (-714693386390) 1099511627776 := root129_rup_cert (-714693386390 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS002G027082P06.g.lo = N3.frac (-714693386393) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-714693386393 : Int) * 1099511627776 = (-714693386393 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS002G027082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G027082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS002G027082Y * q11EdgeS002G027082P06AtanValue.lo))) = q11EdgeS002G027082P06.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS002G027082P06.g.hi = N3.frac (-357346693195) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-714693386390 : Int) * 549755813888 = (-357346693195 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS002G027082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G027082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS002G027082Y * q11EdgeS002G027082P06AtanValue.hi))) = q11EdgeS002G027082P06.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS002G027082P06.l.lo = N3.frac (742607207627) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (742607207627 : Int) * 2199023255552 = (742607207627 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G027082P06LogValue.lo) = q11EdgeS002G027082P06.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS002G027082P06.l.hi = N3.frac (742607207629) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (742607207629 : Int) * 2199023255552 = (742607207629 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G027082P06LogValue.hi) = q11EdgeS002G027082P06.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS002G027082P06.a.lo = N3.frac (1579227578239) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1579227578239 : Int) * 1099511627776 = (1579227578239 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS002G027082P06AtanValue.lo = q11EdgeS002G027082P06.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS002G027082P06.a.hi = N3.frac (1579227578241) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1579227578241 : Int) * 1099511627776 = (1579227578241 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS002G027082P06AtanValue.hi = q11EdgeS002G027082P06.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS002G027082P06_exact : edge (q11EdgeS002G027082X - pinnedEdge 6) q11EdgeS002G027082Y = q11EdgeS002G027082P06 := by
  rw [q11EdgeS002G027082P06U_exact]
  exact q11EdgeS002G027082P06AtU_exact

end Li2Lean.P0.Q11Data
end
