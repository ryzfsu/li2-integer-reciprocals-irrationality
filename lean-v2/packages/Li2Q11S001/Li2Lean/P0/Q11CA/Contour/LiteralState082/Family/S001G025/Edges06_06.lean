/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S001G025.Coordinates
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
def q11EdgeS001G025082P06U : Rat := ((1754365229545089526329 : Rat) / 1253160120374639605000)
def q11EdgeS001G025082P06LogArgument : Rat := ((3098512342707604105390102820395573584216241 : Rat) / 1570410287297381224857460033634556025000000)
def q11EdgeS001G025082P06AtanArgument : Rat := ((1754365229545089526329 : Rat) / 143927009525000000000)
theorem q11EdgeS001G025082P06U_exact : q11EdgeS001G025082X - pinnedEdge 6 = q11EdgeS001G025082P06U := by
  have hBridge1 : q11EdgeS001G025082X = N3.frac (3007525349919729131329) (1253160120374639605000) := rfl
  have hBridge2 : pinnedEdge 6 = N3.frac (32) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1253160120374639605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1253160120374639605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((3007525349919729131329 : Int) * 32 - (32 : Int) * 1253160120374639605000) * (1253160120374639605000 : Int) = (1754365229545089526329 : Int) * 1253160120374639605000 * 32 := rfl
  have hBridge7 : (q11EdgeS001G025082X - pinnedEdge 6) = N3.frac (1754365229545089526329) (1253160120374639605000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS001G025082P06U = N3.frac (1754365229545089526329) (1253160120374639605000) := rfl
  have hInt9 : (1253160120374639605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1253160120374639605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1754365229545089526329 : Int) * 1253160120374639605000 = (1754365229545089526329 : Int) * 1253160120374639605000 := rfl
  have hBridge12 : (q11EdgeS001G025082X - pinnedEdge 6) = q11EdgeS001G025082P06U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS001G025082P06LogArgument_exact : q11EdgeS001G025082P06U ^ 2 + q11EdgeS001G025082Y ^ 2 = q11EdgeS001G025082P06LogArgument := by
  have hBridge1 : q11EdgeS001G025082P06U = N3.frac (1754365229545089526329) (1253160120374639605000) := rfl
  have hInt2 : (1253160120374639605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1253160120374639605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1570410287297381224857460033634556025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1754365229545089526329 : Int) * (1754365229545089526329 : Int) * (1570410287297381224857460033634556025000000 : Int) = (3077797358636794664664477820395573584216241 : Int) * 1253160120374639605000 * 1253160120374639605000 := rfl
  have hBridge6 : (q11EdgeS001G025082P06U * q11EdgeS001G025082P06U) = N3.frac (3077797358636794664664477820395573584216241) (1570410287297381224857460033634556025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G025082P06U ^ 2) = (q11EdgeS001G025082P06U * q11EdgeS001G025082P06U) := pow_two q11EdgeS001G025082P06U
  have hBridge8 : (q11EdgeS001G025082P06U ^ 2) = N3.frac (3077797358636794664664477820395573584216241) (1570410287297381224857460033634556025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G025082Y = N3.frac (28785401905000000) (250632024074927921) := rfl
  have hInt10 : (250632024074927921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (250632024074927921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (62816411491895248994298401345382241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (28785401905000000 : Int) * (28785401905000000 : Int) * (62816411491895248994298401345382241 : Int) = (828599362832377629025000000000000 : Int) * 250632024074927921 * 250632024074927921 := rfl
  have hBridge14 : (q11EdgeS001G025082Y * q11EdgeS001G025082Y) = N3.frac (828599362832377629025000000000000) (62816411491895248994298401345382241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS001G025082Y ^ 2) = (q11EdgeS001G025082Y * q11EdgeS001G025082Y) := pow_two q11EdgeS001G025082Y
  have hBridge16 : (q11EdgeS001G025082Y ^ 2) = N3.frac (828599362832377629025000000000000) (62816411491895248994298401345382241) := hBridge15.trans hBridge14
  have hInt17 : (1570410287297381224857460033634556025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (62816411491895248994298401345382241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1570410287297381224857460033634556025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((3077797358636794664664477820395573584216241 : Int) * 62816411491895248994298401345382241 + (828599362832377629025000000000000 : Int) * 1570410287297381224857460033634556025000000) * (1570410287297381224857460033634556025000000 : Int) = (3098512342707604105390102820395573584216241 : Int) * 1570410287297381224857460033634556025000000 * 62816411491895248994298401345382241 := rfl
  have hBridge21 : ((q11EdgeS001G025082P06U ^ 2) + (q11EdgeS001G025082Y ^ 2)) = N3.frac (3098512342707604105390102820395573584216241) (1570410287297381224857460033634556025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS001G025082P06LogArgument = N3.frac (3098512342707604105390102820395573584216241) (1570410287297381224857460033634556025000000) := rfl
  have hInt23 : (1570410287297381224857460033634556025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1570410287297381224857460033634556025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3098512342707604105390102820395573584216241 : Int) * 1570410287297381224857460033634556025000000 = (3098512342707604105390102820395573584216241 : Int) * 1570410287297381224857460033634556025000000 := rfl
  have hBridge26 : ((q11EdgeS001G025082P06U ^ 2) + (q11EdgeS001G025082Y ^ 2)) = q11EdgeS001G025082P06LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS001G025082P06AtanArgument_exact : q11EdgeS001G025082P06U / q11EdgeS001G025082Y = q11EdgeS001G025082P06AtanArgument := by
  have hBridge1 : q11EdgeS001G025082P06U = N3.frac (1754365229545089526329) (1253160120374639605000) := rfl
  have hBridge2 : q11EdgeS001G025082Y = N3.frac (28785401905000000) (250632024074927921) := rfl
  have hInt3 : (1253160120374639605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (250632024074927921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (143927009525000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (28785401905000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1754365229545089526329 : Int) * 250632024074927921 * (143927009525000000000 : Int) = (1754365229545089526329 : Int) * 1253160120374639605000 * (28785401905000000 : Int) := rfl
  have hBridge8 : (q11EdgeS001G025082P06U / q11EdgeS001G025082Y) = N3.frac (1754365229545089526329) (143927009525000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS001G025082P06AtanArgument = N3.frac (1754365229545089526329) (143927009525000000000) := rfl
  have hInt10 : (143927009525000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (143927009525000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1754365229545089526329 : Int) * 143927009525000000000 = (1754365229545089526329 : Int) * 143927009525000000000 := rfl
  have hBridge13 : (q11EdgeS001G025082P06U / q11EdgeS001G025082Y) = q11EdgeS001G025082P06AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS001G025082P06LogK : Int := 1
def q11EdgeS001G025082P06LogDown : Rat := ((1084700723489 : Rat) / 1099511627776)
def q11EdgeS001G025082P06LogUp : Rat := ((542350361745 : Rat) / 549755813888)
def q11EdgeS001G025082P06LogY : Rat := ((-14810904287 : Rat) / 2184212351265)
theorem q11EdgeS001G025082P06LogK_exact : logRed q11EdgeS001G025082P06LogArgument = q11EdgeS001G025082P06LogK := by
  have hBridge1 : q11EdgeS001G025082P06LogArgument = N3.frac (3098512342707604105390102820395573584216241) (1570410287297381224857460033634556025000000) := rfl
  have hInt2 : (1570410287297381224857460033634556025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (750796542886301935756860176187771264257361 : Int) * 3098512342707604105390102820395573584216241 + (-1481365967742718397507975434801961839856084 : Int) * 1570410287297381224857460033634556025000000 = 1 := rfl
  have hBridge4 : q11EdgeS001G025082P06LogArgument.num = (3098512342707604105390102820395573584216241 : Int) ∧ q11EdgeS001G025082P06LogArgument.den = (1570410287297381224857460033634556025000000 : Nat) := N3.canonical hInt2 (750796542886301935756860176187771264257361) (-1481365967742718397507975434801961839856084) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 141 ≤ 3098512342707604105390102820395573584216241 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (3098512342707604105390102820395573584216241 : Nat) < 2 ^ (141 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 3098512342707604105390102820395573584216241 = 141 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 140 ≤ 1570410287297381224857460033634556025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (1570410287297381224857460033634556025000000 : Nat) < 2 ^ (140 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 1570410287297381224857460033634556025000000 = 140 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (1570410287297381224857460033634556025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (3140820574594762449714920067269112050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3098512342707604105390102820395573584216241 : Int) * 1 * (3140820574594762449714920067269112050000000 : Int) = (3098512342707604105390102820395573584216241 : Int) * 1570410287297381224857460033634556025000000 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS001G025082P06LogArgument / pow2z (1 : Int)) = N3.frac (3098512342707604105390102820395573584216241) (3140820574594762449714920067269112050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (3140820574594762449714920067269112050000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3140820574594762449714920067269112049999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (3098512342707604105390102820395573584216241 : Int) * 3 ≤ (4 : Int) * 3140820574594762449714920067269112050000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3267745270256237482689371807889727447351277 rfl
  have hBridge42 : (q11EdgeS001G025082P06LogArgument / pow2z (1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (3140820574594762449714920067269112050000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3140820574594762449714920067269112049999999 rfl
  have hInt45 : (2 : Int) * 3140820574594762449714920067269112050000000 ≤ (3098512342707604105390102820395573584216241 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3013895878933287416740468326648496652648723 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS001G025082P06LogArgument / pow2z (1 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (141 : Int) - 140 = 1 := rfl
  have he : (Nat.log2 q11EdgeS001G025082P06LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS001G025082P06LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 3098512342707604105390102820395573584216241 : Int) - (Nat.log2 1570410287297381224857460033634556025000000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS001G025082P06LogArgument (1) he hBridge42 hBridge46
theorem q11EdgeS001G025082P06LogDown_exact : rdn (q11EdgeS001G025082P06LogArgument / pow2z q11EdgeS001G025082P06LogK) = q11EdgeS001G025082P06LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G025082P06LogK = pow2z (1 : Int) := by simp only [q11EdgeS001G025082P06LogK]
  have hBridge8 : pow2z q11EdgeS001G025082P06LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G025082P06LogArgument = N3.frac (3098512342707604105390102820395573584216241) (1570410287297381224857460033634556025000000) := rfl
  have hInt10 : (1570410287297381224857460033634556025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3140820574594762449714920067269112050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3098512342707604105390102820395573584216241 : Int) * 1 * (3140820574594762449714920067269112050000000 : Int) = (3098512342707604105390102820395573584216241 : Int) * 1570410287297381224857460033634556025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS001G025082P06LogArgument / pow2z q11EdgeS001G025082P06LogK) = N3.frac (3098512342707604105390102820395573584216241) (3140820574594762449714920067269112050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (3140820574594762449714920067269112050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1084700723489 : Int) * 3140820574594762449714920067269112050000000 ≤ (3098512342707604105390102820395573584216241 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2389430934588428768535294709177820635910016 rfl
  have hInt18 : (3098512342707604105390102820395573584216241 : Int) * 1099511627776 < ((1084700723489 : Int)+1) * 3140820574594762449714920067269112050000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 751389640006333681179625358091291414089983 rfl
  have hBridge19 : (rdn (q11EdgeS001G025082P06LogArgument / pow2z q11EdgeS001G025082P06LogK)) = N3.frac (1084700723489) 1099511627776 := root129_rdn_cert (1084700723489 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G025082P06LogDown = N3.frac (1084700723489) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1084700723489 : Int) * 1099511627776 = (1084700723489 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS001G025082P06LogArgument / pow2z q11EdgeS001G025082P06LogK)) = q11EdgeS001G025082P06LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G025082P06LogUp_exact : rup (q11EdgeS001G025082P06LogArgument / pow2z q11EdgeS001G025082P06LogK) = q11EdgeS001G025082P06LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G025082P06LogK = pow2z (1 : Int) := by simp only [q11EdgeS001G025082P06LogK]
  have hBridge8 : pow2z q11EdgeS001G025082P06LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G025082P06LogArgument = N3.frac (3098512342707604105390102820395573584216241) (1570410287297381224857460033634556025000000) := rfl
  have hInt10 : (1570410287297381224857460033634556025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3140820574594762449714920067269112050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3098512342707604105390102820395573584216241 : Int) * 1 * (3140820574594762449714920067269112050000000 : Int) = (3098512342707604105390102820395573584216241 : Int) * 1570410287297381224857460033634556025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS001G025082P06LogArgument / pow2z q11EdgeS001G025082P06LogK) = N3.frac (3098512342707604105390102820395573584216241) (3140820574594762449714920067269112050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (3140820574594762449714920067269112050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1084700723490 : Int)-1) * 3140820574594762449714920067269112050000000 < (3098512342707604105390102820395573584216241 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2389430934588428768535294709177820635910015 rfl
  have hInt18 : (3098512342707604105390102820395573584216241 : Int) * 1099511627776 ≤ (1084700723490 : Int) * 3140820574594762449714920067269112050000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 751389640006333681179625358091291414089984 rfl
  have hBridge19 : (rup (q11EdgeS001G025082P06LogArgument / pow2z q11EdgeS001G025082P06LogK)) = N3.frac (1084700723490) 1099511627776 := root129_rup_cert (1084700723490 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G025082P06LogUp = N3.frac (542350361745) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1084700723490 : Int) * 549755813888 = (542350361745 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS001G025082P06LogArgument / pow2z q11EdgeS001G025082P06LogK)) = q11EdgeS001G025082P06LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G025082P06LogY_exact : logCoordinate q11EdgeS001G025082P06LogDown = q11EdgeS001G025082P06LogY := by
  have hBridge1 : q11EdgeS001G025082P06LogDown = N3.frac (1084700723489) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1084700723489 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-14810904287 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS001G025082P06LogDown - (1 : Rat)) = N3.frac (-14810904287) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1084700723489 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2184212351265 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS001G025082P06LogDown + (1 : Rat)) = N3.frac (2184212351265) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2184212351265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2184212351265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-14810904287 : Int) * 1099511627776 * (2184212351265 : Int) = (-14810904287 : Int) * 1099511627776 * (2184212351265 : Int) := rfl
  have hBridge19 : ((q11EdgeS001G025082P06LogDown - (1 : Rat)) / (q11EdgeS001G025082P06LogDown + (1 : Rat))) = N3.frac (-14810904287) (2184212351265) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS001G025082P06LogDown = ((q11EdgeS001G025082P06LogDown - (1 : Rat)) / (q11EdgeS001G025082P06LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS001G025082P06LogDown = N3.frac (-14810904287) (2184212351265) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS001G025082P06LogY = N3.frac (-14810904287) (2184212351265) := rfl
  have hInt23 : (2184212351265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2184212351265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-14810904287 : Int) * 2184212351265 = (-14810904287 : Int) * 2184212351265 := rfl
  have hBridge26 : logCoordinate q11EdgeS001G025082P06LogDown = q11EdgeS001G025082P06LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS001G025082P06LogH0 : Rat := ((9062054570809305152421458193511971867532155377225377426269936706752853919524419855786196462700379066360897027276266042033708 : Rat) / 9061915676588049427059647112930778174230133588450368221069849591140767155913591415479538102988552802202683145284731572265625)
def q11EdgeS001G025082P06LogH1 : Rat := ((633171015917426115039253445607090054298097911228860868412453071990446780394243194569317572165815507 : Rat) / 1899460643171967994371770289738458499535731353217178397433528264367435375323190661458137403147265625)
def q11EdgeS001G025082P06LogH2 : Rat := ((79631489954118279763168245370702663335412714761027882741113460081714789728 : Rat) / 398144372969680429075245823906293623783235530255752505557525661416354265625)
def q11EdgeS001G025082P06LogH3 : Rat := ((11922528155443083283793844308000711581910895186587 : Rat) / 83454712419155112957185782856434207170752715185625)
def q11EdgeS001G025082P06LogH4 : Rat := ((1943725696873206121959548 : Rat) / 17492873183201459072700825)
def q11EdgeS001G025082P06LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G025082P06LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G025082P06LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G025082P06LogP1 : Rat := ((219362885798674978369 : Rat) / 4770783595418579747100225)
def q11EdgeS001G025082P06LogP2 : Rat := ((48120075665922520502554590202722617900161 : Rat) / 22760376114315030806505213506300238319296195050625)
def q11EdgeS001G025082P06LogP3 : Rat := ((10555758662927360675507337109669714656733105100803138876617409 : Rat) / 108584828991731026111430679247170988304518780978841592424779725840823890625)
def q11EdgeS001G025082P06LogP4 : Rat := ((2315541682094108704996732456773793698394008944121107337620604386274677092963825921 : Rat) / 518034720865082180283210079019579590782472187241048653845507708463846011451779271306764746312890625)
def q11EdgeS001G025082P06LogP5 : Rat := ((507943905571281729890727291876637075204019578289113498460242746207330957692592302383685554554156502849 : Rat) / 2471431548160377116470812848981121320244581887759191333019049888492936497067343113312601300815059855146186312350381337890625)
def q11EdgeS001G025082P06LogP6 : Rat := ((111424040949966021211429487702377693487966763745017064066592132019283217162889200004032851437650626628506073716965761873281 : Rat) / 11790665087163470768676846431985662231036746845549097271054002955309052313443231980531703675455303133813296099105881867423257773219971295761962890625)
theorem q11EdgeS001G025082P06LogH6_exact : hsum (q11EdgeS001G025082P06LogY ^ 2) 6 0 = q11EdgeS001G025082P06LogH6 := by
  have hBridge1 : q11EdgeS001G025082P06LogY = N3.frac (-14810904287) (2184212351265) := rfl
  have hInt2 : (2184212351265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2184212351265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4770783595418579747100225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-14810904287 : Int) * (-14810904287 : Int) * (4770783595418579747100225 : Int) = (219362885798674978369 : Int) * 2184212351265 * 2184212351265 := rfl
  have hBridge6 : (q11EdgeS001G025082P06LogY * q11EdgeS001G025082P06LogY) = N3.frac (219362885798674978369) (4770783595418579747100225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G025082P06LogY ^ 2) = (q11EdgeS001G025082P06LogY * q11EdgeS001G025082P06LogY) := pow_two q11EdgeS001G025082P06LogY
  have hBridge8 : (q11EdgeS001G025082P06LogY ^ 2) = N3.frac (219362885798674978369) (4770783595418579747100225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G025082P06LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS001G025082P06LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS001G025082P06LogH5_exact : hsum (q11EdgeS001G025082P06LogY ^ 2) 5 1 = q11EdgeS001G025082P06LogH5 := by
  have hBridge1 : q11EdgeS001G025082P06LogY = N3.frac (-14810904287) (2184212351265) := rfl
  have hInt2 : (2184212351265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2184212351265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4770783595418579747100225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-14810904287 : Int) * (-14810904287 : Int) * (4770783595418579747100225 : Int) = (219362885798674978369 : Int) * 2184212351265 * 2184212351265 := rfl
  have hBridge6 : (q11EdgeS001G025082P06LogY * q11EdgeS001G025082P06LogY) = N3.frac (219362885798674978369) (4770783595418579747100225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G025082P06LogY ^ 2) = (q11EdgeS001G025082P06LogY * q11EdgeS001G025082P06LogY) := pow_two q11EdgeS001G025082P06LogY
  have hBridge8 : (q11EdgeS001G025082P06LogY ^ 2) = N3.frac (219362885798674978369) (4770783595418579747100225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G025082P06LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G025082P06LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (4770783595418579747100225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (219362885798674978369 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 4770783595418579747100225 * 1 := rfl
  have hBridge23 : ((q11EdgeS001G025082P06LogY ^ 2) * q11EdgeS001G025082P06LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G025082P06LogY ^ 2) * q11EdgeS001G025082P06LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G025082P06LogY ^ 2) * q11EdgeS001G025082P06LogH6)) = q11EdgeS001G025082P06LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G025082P06LogY ^ 2) 5 0 q11EdgeS001G025082P06LogH6 q11EdgeS001G025082P06LogH5 q11EdgeS001G025082P06LogH6_exact hBridge32
theorem q11EdgeS001G025082P06LogH4_exact : hsum (q11EdgeS001G025082P06LogY ^ 2) 4 2 = q11EdgeS001G025082P06LogH4 := by
  have hBridge1 : q11EdgeS001G025082P06LogY = N3.frac (-14810904287) (2184212351265) := rfl
  have hInt2 : (2184212351265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2184212351265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4770783595418579747100225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-14810904287 : Int) * (-14810904287 : Int) * (4770783595418579747100225 : Int) = (219362885798674978369 : Int) * 2184212351265 * 2184212351265 := rfl
  have hBridge6 : (q11EdgeS001G025082P06LogY * q11EdgeS001G025082P06LogY) = N3.frac (219362885798674978369) (4770783595418579747100225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G025082P06LogY ^ 2) = (q11EdgeS001G025082P06LogY * q11EdgeS001G025082P06LogY) := pow_two q11EdgeS001G025082P06LogY
  have hBridge8 : (q11EdgeS001G025082P06LogY ^ 2) = N3.frac (219362885798674978369) (4770783595418579747100225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G025082P06LogH4 = N3.frac (1943725696873206121959548) (17492873183201459072700825) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G025082P06LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (4770783595418579747100225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (52478619549604377218102475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (219362885798674978369 : Int) * (1 : Int) * (52478619549604377218102475 : Int) = (219362885798674978369 : Int) * 4770783595418579747100225 * 11 := rfl
  have hBridge23 : ((q11EdgeS001G025082P06LogY ^ 2) * q11EdgeS001G025082P06LogH5) = N3.frac (219362885798674978369) (52478619549604377218102475) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (52478619549604377218102475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (17492873183201459072700825 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 52478619549604377218102475 + (219362885798674978369 : Int) * 9) * (17492873183201459072700825 : Int) = (1943725696873206121959548 : Int) * 9 * 52478619549604377218102475 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G025082P06LogY ^ 2) * q11EdgeS001G025082P06LogH5)) = N3.frac (1943725696873206121959548) (17492873183201459072700825) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (17492873183201459072700825 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (17492873183201459072700825 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1943725696873206121959548 : Int) * 17492873183201459072700825 = (1943725696873206121959548 : Int) * 17492873183201459072700825 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G025082P06LogY ^ 2) * q11EdgeS001G025082P06LogH5)) = q11EdgeS001G025082P06LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G025082P06LogY ^ 2) 4 1 q11EdgeS001G025082P06LogH5 q11EdgeS001G025082P06LogH4 q11EdgeS001G025082P06LogH5_exact hBridge32
theorem q11EdgeS001G025082P06LogH3_exact : hsum (q11EdgeS001G025082P06LogY ^ 2) 3 3 = q11EdgeS001G025082P06LogH3 := by
  have hBridge1 : q11EdgeS001G025082P06LogY = N3.frac (-14810904287) (2184212351265) := rfl
  have hInt2 : (2184212351265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2184212351265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4770783595418579747100225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-14810904287 : Int) * (-14810904287 : Int) * (4770783595418579747100225 : Int) = (219362885798674978369 : Int) * 2184212351265 * 2184212351265 := rfl
  have hBridge6 : (q11EdgeS001G025082P06LogY * q11EdgeS001G025082P06LogY) = N3.frac (219362885798674978369) (4770783595418579747100225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G025082P06LogY ^ 2) = (q11EdgeS001G025082P06LogY * q11EdgeS001G025082P06LogY) := pow_two q11EdgeS001G025082P06LogY
  have hBridge8 : (q11EdgeS001G025082P06LogY ^ 2) = N3.frac (219362885798674978369) (4770783595418579747100225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G025082P06LogH3 = N3.frac (11922528155443083283793844308000711581910895186587) (83454712419155112957185782856434207170752715185625) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G025082P06LogH4 = N3.frac (1943725696873206121959548) (17492873183201459072700825) := rfl
  have hInt19 : (4770783595418579747100225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (17492873183201459072700825 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (83454712419155112957185782856434207170752715185625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (219362885798674978369 : Int) * (1943725696873206121959548 : Int) * (83454712419155112957185782856434207170752715185625 : Int) = (426381278067147053018185652967700374793017212 : Int) * 4770783595418579747100225 * 17492873183201459072700825 := rfl
  have hBridge23 : ((q11EdgeS001G025082P06LogY ^ 2) * q11EdgeS001G025082P06LogH4) = N3.frac (426381278067147053018185652967700374793017212) (83454712419155112957185782856434207170752715185625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (83454712419155112957185782856434207170752715185625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (83454712419155112957185782856434207170752715185625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 83454712419155112957185782856434207170752715185625 + (426381278067147053018185652967700374793017212 : Int) * 7) * (83454712419155112957185782856434207170752715185625 : Int) = (11922528155443083283793844308000711581910895186587 : Int) * 7 * 83454712419155112957185782856434207170752715185625 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G025082P06LogY ^ 2) * q11EdgeS001G025082P06LogH4)) = N3.frac (11922528155443083283793844308000711581910895186587) (83454712419155112957185782856434207170752715185625) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (83454712419155112957185782856434207170752715185625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (83454712419155112957185782856434207170752715185625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11922528155443083283793844308000711581910895186587 : Int) * 83454712419155112957185782856434207170752715185625 = (11922528155443083283793844308000711581910895186587 : Int) * 83454712419155112957185782856434207170752715185625 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G025082P06LogY ^ 2) * q11EdgeS001G025082P06LogH4)) = q11EdgeS001G025082P06LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G025082P06LogY ^ 2) 3 2 q11EdgeS001G025082P06LogH4 q11EdgeS001G025082P06LogH3 q11EdgeS001G025082P06LogH4_exact hBridge32
theorem q11EdgeS001G025082P06LogH2_exact : hsum (q11EdgeS001G025082P06LogY ^ 2) 2 4 = q11EdgeS001G025082P06LogH2 := by
  have hBridge1 : q11EdgeS001G025082P06LogY = N3.frac (-14810904287) (2184212351265) := rfl
  have hInt2 : (2184212351265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2184212351265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4770783595418579747100225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-14810904287 : Int) * (-14810904287 : Int) * (4770783595418579747100225 : Int) = (219362885798674978369 : Int) * 2184212351265 * 2184212351265 := rfl
  have hBridge6 : (q11EdgeS001G025082P06LogY * q11EdgeS001G025082P06LogY) = N3.frac (219362885798674978369) (4770783595418579747100225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G025082P06LogY ^ 2) = (q11EdgeS001G025082P06LogY * q11EdgeS001G025082P06LogY) := pow_two q11EdgeS001G025082P06LogY
  have hBridge8 : (q11EdgeS001G025082P06LogY ^ 2) = N3.frac (219362885798674978369) (4770783595418579747100225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G025082P06LogH2 = N3.frac (79631489954118279763168245370702663335412714761027882741113460081714789728) (398144372969680429075245823906293623783235530255752505557525661416354265625) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G025082P06LogH3 = N3.frac (11922528155443083283793844308000711581910895186587) (83454712419155112957185782856434207170752715185625) := rfl
  have hInt19 : (4770783595418579747100225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (83454712419155112957185782856434207170752715185625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (398144372969680429075245823906293623783235530255752505557525661416354265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (219362885798674978369 : Int) * (11922528155443083283793844308000711581910895186587 : Int) * (398144372969680429075245823906293623783235530255752505557525661416354265625 : Int) = (2615360182193948119080589443938578765608709877381629608327798443936603 : Int) * 4770783595418579747100225 * 83454712419155112957185782856434207170752715185625 := rfl
  have hBridge23 : ((q11EdgeS001G025082P06LogY ^ 2) * q11EdgeS001G025082P06LogH3) = N3.frac (2615360182193948119080589443938578765608709877381629608327798443936603) (398144372969680429075245823906293623783235530255752505557525661416354265625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (398144372969680429075245823906293623783235530255752505557525661416354265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (398144372969680429075245823906293623783235530255752505557525661416354265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 398144372969680429075245823906293623783235530255752505557525661416354265625 + (2615360182193948119080589443938578765608709877381629608327798443936603 : Int) * 5) * (398144372969680429075245823906293623783235530255752505557525661416354265625 : Int) = (79631489954118279763168245370702663335412714761027882741113460081714789728 : Int) * 5 * 398144372969680429075245823906293623783235530255752505557525661416354265625 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G025082P06LogY ^ 2) * q11EdgeS001G025082P06LogH3)) = N3.frac (79631489954118279763168245370702663335412714761027882741113460081714789728) (398144372969680429075245823906293623783235530255752505557525661416354265625) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (398144372969680429075245823906293623783235530255752505557525661416354265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (398144372969680429075245823906293623783235530255752505557525661416354265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (79631489954118279763168245370702663335412714761027882741113460081714789728 : Int) * 398144372969680429075245823906293623783235530255752505557525661416354265625 = (79631489954118279763168245370702663335412714761027882741113460081714789728 : Int) * 398144372969680429075245823906293623783235530255752505557525661416354265625 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G025082P06LogY ^ 2) * q11EdgeS001G025082P06LogH3)) = q11EdgeS001G025082P06LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G025082P06LogY ^ 2) 2 3 q11EdgeS001G025082P06LogH3 q11EdgeS001G025082P06LogH2 q11EdgeS001G025082P06LogH3_exact hBridge32
theorem q11EdgeS001G025082P06LogH1_exact : hsum (q11EdgeS001G025082P06LogY ^ 2) 1 5 = q11EdgeS001G025082P06LogH1 := by
  have hBridge1 : q11EdgeS001G025082P06LogY = N3.frac (-14810904287) (2184212351265) := rfl
  have hInt2 : (2184212351265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2184212351265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4770783595418579747100225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-14810904287 : Int) * (-14810904287 : Int) * (4770783595418579747100225 : Int) = (219362885798674978369 : Int) * 2184212351265 * 2184212351265 := rfl
  have hBridge6 : (q11EdgeS001G025082P06LogY * q11EdgeS001G025082P06LogY) = N3.frac (219362885798674978369) (4770783595418579747100225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G025082P06LogY ^ 2) = (q11EdgeS001G025082P06LogY * q11EdgeS001G025082P06LogY) := pow_two q11EdgeS001G025082P06LogY
  have hBridge8 : (q11EdgeS001G025082P06LogY ^ 2) = N3.frac (219362885798674978369) (4770783595418579747100225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G025082P06LogH1 = N3.frac (633171015917426115039253445607090054298097911228860868412453071990446780394243194569317572165815507) (1899460643171967994371770289738458499535731353217178397433528264367435375323190661458137403147265625) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G025082P06LogH2 = N3.frac (79631489954118279763168245370702663335412714761027882741113460081714789728) (398144372969680429075245823906293623783235530255752505557525661416354265625) := rfl
  have hInt19 : (4770783595418579747100225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (398144372969680429075245823906293623783235530255752505557525661416354265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1899460643171967994371770289738458499535731353217178397433528264367435375323190661458137403147265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (219362885798674978369 : Int) * (79631489954118279763168245370702663335412714761027882741113460081714789728 : Int) * (1899460643171967994371770289738458499535731353217178397433528264367435375323190661458137403147265625 : Int) = (17468193436783581996682360937221119520793489801402601276983867968321953179640749938437783393632 : Int) * 4770783595418579747100225 * 398144372969680429075245823906293623783235530255752505557525661416354265625 := rfl
  have hBridge23 : ((q11EdgeS001G025082P06LogY ^ 2) * q11EdgeS001G025082P06LogH2) = N3.frac (17468193436783581996682360937221119520793489801402601276983867968321953179640749938437783393632) (1899460643171967994371770289738458499535731353217178397433528264367435375323190661458137403147265625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1899460643171967994371770289738458499535731353217178397433528264367435375323190661458137403147265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1899460643171967994371770289738458499535731353217178397433528264367435375323190661458137403147265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1899460643171967994371770289738458499535731353217178397433528264367435375323190661458137403147265625 + (17468193436783581996682360937221119520793489801402601276983867968321953179640749938437783393632 : Int) * 3) * (1899460643171967994371770289738458499535731353217178397433528264367435375323190661458137403147265625 : Int) = (633171015917426115039253445607090054298097911228860868412453071990446780394243194569317572165815507 : Int) * 3 * 1899460643171967994371770289738458499535731353217178397433528264367435375323190661458137403147265625 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G025082P06LogY ^ 2) * q11EdgeS001G025082P06LogH2)) = N3.frac (633171015917426115039253445607090054298097911228860868412453071990446780394243194569317572165815507) (1899460643171967994371770289738458499535731353217178397433528264367435375323190661458137403147265625) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1899460643171967994371770289738458499535731353217178397433528264367435375323190661458137403147265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1899460643171967994371770289738458499535731353217178397433528264367435375323190661458137403147265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (633171015917426115039253445607090054298097911228860868412453071990446780394243194569317572165815507 : Int) * 1899460643171967994371770289738458499535731353217178397433528264367435375323190661458137403147265625 = (633171015917426115039253445607090054298097911228860868412453071990446780394243194569317572165815507 : Int) * 1899460643171967994371770289738458499535731353217178397433528264367435375323190661458137403147265625 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G025082P06LogY ^ 2) * q11EdgeS001G025082P06LogH2)) = q11EdgeS001G025082P06LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G025082P06LogY ^ 2) 1 4 q11EdgeS001G025082P06LogH2 q11EdgeS001G025082P06LogH1 q11EdgeS001G025082P06LogH2_exact hBridge32
theorem q11EdgeS001G025082P06LogH0_exact : hsum (q11EdgeS001G025082P06LogY ^ 2) 0 6 = q11EdgeS001G025082P06LogH0 := by
  have hBridge1 : q11EdgeS001G025082P06LogY = N3.frac (-14810904287) (2184212351265) := rfl
  have hInt2 : (2184212351265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2184212351265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4770783595418579747100225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-14810904287 : Int) * (-14810904287 : Int) * (4770783595418579747100225 : Int) = (219362885798674978369 : Int) * 2184212351265 * 2184212351265 := rfl
  have hBridge6 : (q11EdgeS001G025082P06LogY * q11EdgeS001G025082P06LogY) = N3.frac (219362885798674978369) (4770783595418579747100225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G025082P06LogY ^ 2) = (q11EdgeS001G025082P06LogY * q11EdgeS001G025082P06LogY) := pow_two q11EdgeS001G025082P06LogY
  have hBridge8 : (q11EdgeS001G025082P06LogY ^ 2) = N3.frac (219362885798674978369) (4770783595418579747100225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G025082P06LogH0 = N3.frac (9062054570809305152421458193511971867532155377225377426269936706752853919524419855786196462700379066360897027276266042033708) (9061915676588049427059647112930778174230133588450368221069849591140767155913591415479538102988552802202683145284731572265625) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G025082P06LogH1 = N3.frac (633171015917426115039253445607090054298097911228860868412453071990446780394243194569317572165815507) (1899460643171967994371770289738458499535731353217178397433528264367435375323190661458137403147265625) := rfl
  have hInt19 : (4770783595418579747100225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1899460643171967994371770289738458499535731353217178397433528264367435375323190661458137403147265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (9061915676588049427059647112930778174230133588450368221069849591140767155913591415479538102988552802202683145284731572265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (219362885798674978369 : Int) * (633171015917426115039253445607090054298097911228860868412453071990446780394243194569317572165815507 : Int) * (9061915676588049427059647112930778174230133588450368221069849591140767155913591415479538102988552802202683145284731572265625 : Int) = (138894221255725361811080581193693302021788775009205200087115612086763610828440306658359711826264158213881991534469768083 : Int) * 4770783595418579747100225 * 1899460643171967994371770289738458499535731353217178397433528264367435375323190661458137403147265625 := rfl
  have hBridge23 : ((q11EdgeS001G025082P06LogY ^ 2) * q11EdgeS001G025082P06LogH1) = N3.frac (138894221255725361811080581193693302021788775009205200087115612086763610828440306658359711826264158213881991534469768083) (9061915676588049427059647112930778174230133588450368221069849591140767155913591415479538102988552802202683145284731572265625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (9061915676588049427059647112930778174230133588450368221069849591140767155913591415479538102988552802202683145284731572265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (9061915676588049427059647112930778174230133588450368221069849591140767155913591415479538102988552802202683145284731572265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 9061915676588049427059647112930778174230133588450368221069849591140767155913591415479538102988552802202683145284731572265625 + (138894221255725361811080581193693302021788775009205200087115612086763610828440306658359711826264158213881991534469768083 : Int) * 1) * (9061915676588049427059647112930778174230133588450368221069849591140767155913591415479538102988552802202683145284731572265625 : Int) = (9062054570809305152421458193511971867532155377225377426269936706752853919524419855786196462700379066360897027276266042033708 : Int) * 1 * 9061915676588049427059647112930778174230133588450368221069849591140767155913591415479538102988552802202683145284731572265625 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G025082P06LogY ^ 2) * q11EdgeS001G025082P06LogH1)) = N3.frac (9062054570809305152421458193511971867532155377225377426269936706752853919524419855786196462700379066360897027276266042033708) (9061915676588049427059647112930778174230133588450368221069849591140767155913591415479538102988552802202683145284731572265625) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (9061915676588049427059647112930778174230133588450368221069849591140767155913591415479538102988552802202683145284731572265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (9061915676588049427059647112930778174230133588450368221069849591140767155913591415479538102988552802202683145284731572265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (9062054570809305152421458193511971867532155377225377426269936706752853919524419855786196462700379066360897027276266042033708 : Int) * 9061915676588049427059647112930778174230133588450368221069849591140767155913591415479538102988552802202683145284731572265625 = (9062054570809305152421458193511971867532155377225377426269936706752853919524419855786196462700379066360897027276266042033708 : Int) * 9061915676588049427059647112930778174230133588450368221069849591140767155913591415479538102988552802202683145284731572265625 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G025082P06LogY ^ 2) * q11EdgeS001G025082P06LogH1)) = q11EdgeS001G025082P06LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G025082P06LogY ^ 2) 0 5 q11EdgeS001G025082P06LogH1 q11EdgeS001G025082P06LogH0 q11EdgeS001G025082P06LogH1_exact hBridge32
theorem q11EdgeS001G025082P06LogP0_exact : (q11EdgeS001G025082P06LogY ^ 2) ^ (0 : Nat) = q11EdgeS001G025082P06LogP0 := by
  have hBridge1 : q11EdgeS001G025082P06LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G025082P06LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS001G025082P06LogP1_exact : (q11EdgeS001G025082P06LogY ^ 2) ^ (1 : Nat) = q11EdgeS001G025082P06LogP1 := by
  have hBridge1 : q11EdgeS001G025082P06LogP1 = N3.frac (219362885798674978369) (4770783595418579747100225) := rfl
  have hBridge2 : q11EdgeS001G025082P06LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G025082P06LogY = N3.frac (-14810904287) (2184212351265) := rfl
  have hInt4 : (2184212351265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2184212351265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4770783595418579747100225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-14810904287 : Int) * (-14810904287 : Int) * (4770783595418579747100225 : Int) = (219362885798674978369 : Int) * 2184212351265 * 2184212351265 := rfl
  have hBridge8 : (q11EdgeS001G025082P06LogY * q11EdgeS001G025082P06LogY) = N3.frac (219362885798674978369) (4770783595418579747100225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G025082P06LogY ^ 2) = (q11EdgeS001G025082P06LogY * q11EdgeS001G025082P06LogY) := pow_two q11EdgeS001G025082P06LogY
  have hBridge10 : (q11EdgeS001G025082P06LogY ^ 2) = N3.frac (219362885798674978369) (4770783595418579747100225) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4770783595418579747100225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4770783595418579747100225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (219362885798674978369 : Int) * (4770783595418579747100225 : Int) = (219362885798674978369 : Int) * 1 * 4770783595418579747100225 := rfl
  have hBridge15 : (q11EdgeS001G025082P06LogP0 * (q11EdgeS001G025082P06LogY ^ 2)) = N3.frac (219362885798674978369) (4770783595418579747100225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4770783595418579747100225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4770783595418579747100225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (219362885798674978369 : Int) * 4770783595418579747100225 = (219362885798674978369 : Int) * 4770783595418579747100225 := rfl
  have hBridge19 : (q11EdgeS001G025082P06LogP0 * (q11EdgeS001G025082P06LogY ^ 2)) = q11EdgeS001G025082P06LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G025082P06LogY ^ 2) 0 q11EdgeS001G025082P06LogP0 q11EdgeS001G025082P06LogP1 q11EdgeS001G025082P06LogP0_exact hBridge19
theorem q11EdgeS001G025082P06LogP2_exact : (q11EdgeS001G025082P06LogY ^ 2) ^ (2 : Nat) = q11EdgeS001G025082P06LogP2 := by
  have hBridge1 : q11EdgeS001G025082P06LogP2 = N3.frac (48120075665922520502554590202722617900161) (22760376114315030806505213506300238319296195050625) := rfl
  have hBridge2 : q11EdgeS001G025082P06LogP1 = N3.frac (219362885798674978369) (4770783595418579747100225) := rfl
  have hBridge3 : q11EdgeS001G025082P06LogY = N3.frac (-14810904287) (2184212351265) := rfl
  have hInt4 : (2184212351265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2184212351265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4770783595418579747100225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-14810904287 : Int) * (-14810904287 : Int) * (4770783595418579747100225 : Int) = (219362885798674978369 : Int) * 2184212351265 * 2184212351265 := rfl
  have hBridge8 : (q11EdgeS001G025082P06LogY * q11EdgeS001G025082P06LogY) = N3.frac (219362885798674978369) (4770783595418579747100225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G025082P06LogY ^ 2) = (q11EdgeS001G025082P06LogY * q11EdgeS001G025082P06LogY) := pow_two q11EdgeS001G025082P06LogY
  have hBridge10 : (q11EdgeS001G025082P06LogY ^ 2) = N3.frac (219362885798674978369) (4770783595418579747100225) := hBridge9.trans hBridge8
  have hInt11 : (4770783595418579747100225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4770783595418579747100225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (22760376114315030806505213506300238319296195050625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (219362885798674978369 : Int) * (219362885798674978369 : Int) * (22760376114315030806505213506300238319296195050625 : Int) = (48120075665922520502554590202722617900161 : Int) * 4770783595418579747100225 * 4770783595418579747100225 := rfl
  have hBridge15 : (q11EdgeS001G025082P06LogP1 * (q11EdgeS001G025082P06LogY ^ 2)) = N3.frac (48120075665922520502554590202722617900161) (22760376114315030806505213506300238319296195050625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (22760376114315030806505213506300238319296195050625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (22760376114315030806505213506300238319296195050625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (48120075665922520502554590202722617900161 : Int) * 22760376114315030806505213506300238319296195050625 = (48120075665922520502554590202722617900161 : Int) * 22760376114315030806505213506300238319296195050625 := rfl
  have hBridge19 : (q11EdgeS001G025082P06LogP1 * (q11EdgeS001G025082P06LogY ^ 2)) = q11EdgeS001G025082P06LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G025082P06LogY ^ 2) 1 q11EdgeS001G025082P06LogP1 q11EdgeS001G025082P06LogP2 q11EdgeS001G025082P06LogP1_exact hBridge19
theorem q11EdgeS001G025082P06LogP3_exact : (q11EdgeS001G025082P06LogY ^ 2) ^ (3 : Nat) = q11EdgeS001G025082P06LogP3 := by
  have hBridge1 : q11EdgeS001G025082P06LogP3 = N3.frac (10555758662927360675507337109669714656733105100803138876617409) (108584828991731026111430679247170988304518780978841592424779725840823890625) := rfl
  have hBridge2 : q11EdgeS001G025082P06LogP2 = N3.frac (48120075665922520502554590202722617900161) (22760376114315030806505213506300238319296195050625) := rfl
  have hBridge3 : q11EdgeS001G025082P06LogY = N3.frac (-14810904287) (2184212351265) := rfl
  have hInt4 : (2184212351265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2184212351265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4770783595418579747100225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-14810904287 : Int) * (-14810904287 : Int) * (4770783595418579747100225 : Int) = (219362885798674978369 : Int) * 2184212351265 * 2184212351265 := rfl
  have hBridge8 : (q11EdgeS001G025082P06LogY * q11EdgeS001G025082P06LogY) = N3.frac (219362885798674978369) (4770783595418579747100225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G025082P06LogY ^ 2) = (q11EdgeS001G025082P06LogY * q11EdgeS001G025082P06LogY) := pow_two q11EdgeS001G025082P06LogY
  have hBridge10 : (q11EdgeS001G025082P06LogY ^ 2) = N3.frac (219362885798674978369) (4770783595418579747100225) := hBridge9.trans hBridge8
  have hInt11 : (22760376114315030806505213506300238319296195050625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4770783595418579747100225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (108584828991731026111430679247170988304518780978841592424779725840823890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (48120075665922520502554590202722617900161 : Int) * (219362885798674978369 : Int) * (108584828991731026111430679247170988304518780978841592424779725840823890625 : Int) = (10555758662927360675507337109669714656733105100803138876617409 : Int) * 22760376114315030806505213506300238319296195050625 * 4770783595418579747100225 := rfl
  have hBridge15 : (q11EdgeS001G025082P06LogP2 * (q11EdgeS001G025082P06LogY ^ 2)) = N3.frac (10555758662927360675507337109669714656733105100803138876617409) (108584828991731026111430679247170988304518780978841592424779725840823890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (108584828991731026111430679247170988304518780978841592424779725840823890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (108584828991731026111430679247170988304518780978841592424779725840823890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (10555758662927360675507337109669714656733105100803138876617409 : Int) * 108584828991731026111430679247170988304518780978841592424779725840823890625 = (10555758662927360675507337109669714656733105100803138876617409 : Int) * 108584828991731026111430679247170988304518780978841592424779725840823890625 := rfl
  have hBridge19 : (q11EdgeS001G025082P06LogP2 * (q11EdgeS001G025082P06LogY ^ 2)) = q11EdgeS001G025082P06LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G025082P06LogY ^ 2) 2 q11EdgeS001G025082P06LogP2 q11EdgeS001G025082P06LogP3 q11EdgeS001G025082P06LogP2_exact hBridge19
theorem q11EdgeS001G025082P06LogP4_exact : (q11EdgeS001G025082P06LogY ^ 2) ^ (4 : Nat) = q11EdgeS001G025082P06LogP4 := by
  have hBridge1 : q11EdgeS001G025082P06LogP4 = N3.frac (2315541682094108704996732456773793698394008944121107337620604386274677092963825921) (518034720865082180283210079019579590782472187241048653845507708463846011451779271306764746312890625) := rfl
  have hBridge2 : q11EdgeS001G025082P06LogP3 = N3.frac (10555758662927360675507337109669714656733105100803138876617409) (108584828991731026111430679247170988304518780978841592424779725840823890625) := rfl
  have hBridge3 : q11EdgeS001G025082P06LogY = N3.frac (-14810904287) (2184212351265) := rfl
  have hInt4 : (2184212351265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2184212351265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4770783595418579747100225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-14810904287 : Int) * (-14810904287 : Int) * (4770783595418579747100225 : Int) = (219362885798674978369 : Int) * 2184212351265 * 2184212351265 := rfl
  have hBridge8 : (q11EdgeS001G025082P06LogY * q11EdgeS001G025082P06LogY) = N3.frac (219362885798674978369) (4770783595418579747100225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G025082P06LogY ^ 2) = (q11EdgeS001G025082P06LogY * q11EdgeS001G025082P06LogY) := pow_two q11EdgeS001G025082P06LogY
  have hBridge10 : (q11EdgeS001G025082P06LogY ^ 2) = N3.frac (219362885798674978369) (4770783595418579747100225) := hBridge9.trans hBridge8
  have hInt11 : (108584828991731026111430679247170988304518780978841592424779725840823890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4770783595418579747100225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (518034720865082180283210079019579590782472187241048653845507708463846011451779271306764746312890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (10555758662927360675507337109669714656733105100803138876617409 : Int) * (219362885798674978369 : Int) * (518034720865082180283210079019579590782472187241048653845507708463846011451779271306764746312890625 : Int) = (2315541682094108704996732456773793698394008944121107337620604386274677092963825921 : Int) * 108584828991731026111430679247170988304518780978841592424779725840823890625 * 4770783595418579747100225 := rfl
  have hBridge15 : (q11EdgeS001G025082P06LogP3 * (q11EdgeS001G025082P06LogY ^ 2)) = N3.frac (2315541682094108704996732456773793698394008944121107337620604386274677092963825921) (518034720865082180283210079019579590782472187241048653845507708463846011451779271306764746312890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (518034720865082180283210079019579590782472187241048653845507708463846011451779271306764746312890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (518034720865082180283210079019579590782472187241048653845507708463846011451779271306764746312890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2315541682094108704996732456773793698394008944121107337620604386274677092963825921 : Int) * 518034720865082180283210079019579590782472187241048653845507708463846011451779271306764746312890625 = (2315541682094108704996732456773793698394008944121107337620604386274677092963825921 : Int) * 518034720865082180283210079019579590782472187241048653845507708463846011451779271306764746312890625 := rfl
  have hBridge19 : (q11EdgeS001G025082P06LogP3 * (q11EdgeS001G025082P06LogY ^ 2)) = q11EdgeS001G025082P06LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G025082P06LogY ^ 2) 3 q11EdgeS001G025082P06LogP3 q11EdgeS001G025082P06LogP4 q11EdgeS001G025082P06LogP3_exact hBridge19
theorem q11EdgeS001G025082P06LogP5_exact : (q11EdgeS001G025082P06LogY ^ 2) ^ (5 : Nat) = q11EdgeS001G025082P06LogP5 := by
  have hBridge1 : q11EdgeS001G025082P06LogP5 = N3.frac (507943905571281729890727291876637075204019578289113498460242746207330957692592302383685554554156502849) (2471431548160377116470812848981121320244581887759191333019049888492936497067343113312601300815059855146186312350381337890625) := rfl
  have hBridge2 : q11EdgeS001G025082P06LogP4 = N3.frac (2315541682094108704996732456773793698394008944121107337620604386274677092963825921) (518034720865082180283210079019579590782472187241048653845507708463846011451779271306764746312890625) := rfl
  have hBridge3 : q11EdgeS001G025082P06LogY = N3.frac (-14810904287) (2184212351265) := rfl
  have hInt4 : (2184212351265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2184212351265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4770783595418579747100225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-14810904287 : Int) * (-14810904287 : Int) * (4770783595418579747100225 : Int) = (219362885798674978369 : Int) * 2184212351265 * 2184212351265 := rfl
  have hBridge8 : (q11EdgeS001G025082P06LogY * q11EdgeS001G025082P06LogY) = N3.frac (219362885798674978369) (4770783595418579747100225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G025082P06LogY ^ 2) = (q11EdgeS001G025082P06LogY * q11EdgeS001G025082P06LogY) := pow_two q11EdgeS001G025082P06LogY
  have hBridge10 : (q11EdgeS001G025082P06LogY ^ 2) = N3.frac (219362885798674978369) (4770783595418579747100225) := hBridge9.trans hBridge8
  have hInt11 : (518034720865082180283210079019579590782472187241048653845507708463846011451779271306764746312890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4770783595418579747100225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2471431548160377116470812848981121320244581887759191333019049888492936497067343113312601300815059855146186312350381337890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2315541682094108704996732456773793698394008944121107337620604386274677092963825921 : Int) * (219362885798674978369 : Int) * (2471431548160377116470812848981121320244581887759191333019049888492936497067343113312601300815059855146186312350381337890625 : Int) = (507943905571281729890727291876637075204019578289113498460242746207330957692592302383685554554156502849 : Int) * 518034720865082180283210079019579590782472187241048653845507708463846011451779271306764746312890625 * 4770783595418579747100225 := rfl
  have hBridge15 : (q11EdgeS001G025082P06LogP4 * (q11EdgeS001G025082P06LogY ^ 2)) = N3.frac (507943905571281729890727291876637075204019578289113498460242746207330957692592302383685554554156502849) (2471431548160377116470812848981121320244581887759191333019049888492936497067343113312601300815059855146186312350381337890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2471431548160377116470812848981121320244581887759191333019049888492936497067343113312601300815059855146186312350381337890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2471431548160377116470812848981121320244581887759191333019049888492936497067343113312601300815059855146186312350381337890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (507943905571281729890727291876637075204019578289113498460242746207330957692592302383685554554156502849 : Int) * 2471431548160377116470812848981121320244581887759191333019049888492936497067343113312601300815059855146186312350381337890625 = (507943905571281729890727291876637075204019578289113498460242746207330957692592302383685554554156502849 : Int) * 2471431548160377116470812848981121320244581887759191333019049888492936497067343113312601300815059855146186312350381337890625 := rfl
  have hBridge19 : (q11EdgeS001G025082P06LogP4 * (q11EdgeS001G025082P06LogY ^ 2)) = q11EdgeS001G025082P06LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G025082P06LogY ^ 2) 4 q11EdgeS001G025082P06LogP4 q11EdgeS001G025082P06LogP5 q11EdgeS001G025082P06LogP4_exact hBridge19
theorem q11EdgeS001G025082P06LogP6_exact : (q11EdgeS001G025082P06LogY ^ 2) ^ (6 : Nat) = q11EdgeS001G025082P06LogP6 := by
  have hBridge1 : q11EdgeS001G025082P06LogP6 = N3.frac (111424040949966021211429487702377693487966763745017064066592132019283217162889200004032851437650626628506073716965761873281) (11790665087163470768676846431985662231036746845549097271054002955309052313443231980531703675455303133813296099105881867423257773219971295761962890625) := rfl
  have hBridge2 : q11EdgeS001G025082P06LogP5 = N3.frac (507943905571281729890727291876637075204019578289113498460242746207330957692592302383685554554156502849) (2471431548160377116470812848981121320244581887759191333019049888492936497067343113312601300815059855146186312350381337890625) := rfl
  have hBridge3 : q11EdgeS001G025082P06LogY = N3.frac (-14810904287) (2184212351265) := rfl
  have hInt4 : (2184212351265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2184212351265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4770783595418579747100225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-14810904287 : Int) * (-14810904287 : Int) * (4770783595418579747100225 : Int) = (219362885798674978369 : Int) * 2184212351265 * 2184212351265 := rfl
  have hBridge8 : (q11EdgeS001G025082P06LogY * q11EdgeS001G025082P06LogY) = N3.frac (219362885798674978369) (4770783595418579747100225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G025082P06LogY ^ 2) = (q11EdgeS001G025082P06LogY * q11EdgeS001G025082P06LogY) := pow_two q11EdgeS001G025082P06LogY
  have hBridge10 : (q11EdgeS001G025082P06LogY ^ 2) = N3.frac (219362885798674978369) (4770783595418579747100225) := hBridge9.trans hBridge8
  have hInt11 : (2471431548160377116470812848981121320244581887759191333019049888492936497067343113312601300815059855146186312350381337890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4770783595418579747100225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (11790665087163470768676846431985662231036746845549097271054002955309052313443231980531703675455303133813296099105881867423257773219971295761962890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (507943905571281729890727291876637075204019578289113498460242746207330957692592302383685554554156502849 : Int) * (219362885798674978369 : Int) * (11790665087163470768676846431985662231036746845549097271054002955309052313443231980531703675455303133813296099105881867423257773219971295761962890625 : Int) = (111424040949966021211429487702377693487966763745017064066592132019283217162889200004032851437650626628506073716965761873281 : Int) * 2471431548160377116470812848981121320244581887759191333019049888492936497067343113312601300815059855146186312350381337890625 * 4770783595418579747100225 := rfl
  have hBridge15 : (q11EdgeS001G025082P06LogP5 * (q11EdgeS001G025082P06LogY ^ 2)) = N3.frac (111424040949966021211429487702377693487966763745017064066592132019283217162889200004032851437650626628506073716965761873281) (11790665087163470768676846431985662231036746845549097271054002955309052313443231980531703675455303133813296099105881867423257773219971295761962890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (11790665087163470768676846431985662231036746845549097271054002955309052313443231980531703675455303133813296099105881867423257773219971295761962890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (11790665087163470768676846431985662231036746845549097271054002955309052313443231980531703675455303133813296099105881867423257773219971295761962890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (111424040949966021211429487702377693487966763745017064066592132019283217162889200004032851437650626628506073716965761873281 : Int) * 11790665087163470768676846431985662231036746845549097271054002955309052313443231980531703675455303133813296099105881867423257773219971295761962890625 = (111424040949966021211429487702377693487966763745017064066592132019283217162889200004032851437650626628506073716965761873281 : Int) * 11790665087163470768676846431985662231036746845549097271054002955309052313443231980531703675455303133813296099105881867423257773219971295761962890625 := rfl
  have hBridge19 : (q11EdgeS001G025082P06LogP5 * (q11EdgeS001G025082P06LogY ^ 2)) = q11EdgeS001G025082P06LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G025082P06LogY ^ 2) 5 q11EdgeS001G025082P06LogP5 q11EdgeS001G025082P06LogP6 q11EdgeS001G025082P06LogP5_exact hBridge19
def q11EdgeS001G025082P06LogPositive : QI := ⟨((23350369401 : Rat) / 34359738368), ((373605910417 : Rat) / 549755813888)⟩
theorem q11EdgeS001G025082P06LogPositive_exact : logPos q11EdgeS001G025082P06LogArgument q11EdgeS001G025082P06LogK = q11EdgeS001G025082P06LogPositive := by
  refine q11LogPos082_exact q11EdgeS001G025082P06LogArgument q11EdgeS001G025082P06LogK q11EdgeS001G025082P06LogDown q11EdgeS001G025082P06LogUp q11EdgeS001G025082P06LogY q11EdgeS001G025082P06LogH0 q11EdgeS001G025082P06LogP6 q11EdgeS001G025082P06LogPositive
    q11EdgeS001G025082P06LogDown_exact q11EdgeS001G025082P06LogUp_exact q11EdgeS001G025082P06LogY_exact q11EdgeS001G025082P06LogH0_exact q11EdgeS001G025082P06LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G025082P06LogDown = N3.frac (1084700723489) (1099511627776) := rfl
  have hBridge5 : q11EdgeS001G025082P06LogUp = N3.frac (542350361745) (549755813888) := rfl
  have hBridge6 : q11EdgeS001G025082P06LogY = N3.frac (-14810904287) (2184212351265) := rfl
  have hBridge7 : q11EdgeS001G025082P06LogH0 = N3.frac (9062054570809305152421458193511971867532155377225377426269936706752853919524419855786196462700379066360897027276266042033708) (9061915676588049427059647112930778174230133588450368221069849591140767155913591415479538102988552802202683145284731572265625) := rfl
  have hBridge8 : q11EdgeS001G025082P06LogP6 = N3.frac (111424040949966021211429487702377693487966763745017064066592132019283217162889200004032851437650626628506073716965761873281) (11790665087163470768676846431985662231036746845549097271054002955309052313443231980531703675455303133813296099105881867423257773219971295761962890625) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1084700723489 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1084700723488 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS001G025082P06LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (2184212351265 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2184212351264 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-14810904287 : Int) * 1 < (0 : Int) * 2184212351265 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 14810904286 rfl
  have hBridge16 : q11EdgeS001G025082P06LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS001G025082P06LogY) = N3.frac (14810904287) (2184212351265) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-14810904287) (2184212351265))
  have hInt18 : (2184212351265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (9061915676588049427059647112930778174230133588450368221069849591140767155913591415479538102988552802202683145284731572265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (19793148146925546751877987935935703981121343916444230619898011489265473943213912354775081437424784639478727023854149145362681044384765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-14810904287 : Int) * (9062054570809305152421458193511971867532155377225377426269936706752853919524419855786196462700379066360897027276266042033708 : Int) * (19793148146925546751877987935935703981121343916444230619898011489265473943213912354775081437424784639478727023854149145362681044384765625 : Int) = (-134217222891827482741490163589077739718655396186897444687934431989264505966168983043251698944833279910489667270451604655309568015706196 : Int) * 2184212351265 * 9061915676588049427059647112930778174230133588450368221069849591140767155913591415479538102988552802202683145284731572265625 := rfl
  have hBridge22 : (q11EdgeS001G025082P06LogY * q11EdgeS001G025082P06LogH0) = N3.frac (-134217222891827482741490163589077739718655396186897444687934431989264505966168983043251698944833279910489667270451604655309568015706196) (19793148146925546751877987935935703981121343916444230619898011489265473943213912354775081437424784639478727023854149145362681044384765625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (19793148146925546751877987935935703981121343916444230619898011489265473943213912354775081437424784639478727023854149145362681044384765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (19793148146925546751877987935935703981121343916444230619898011489265473943213912354775081437424784639478727023854149145362681044384765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-134217222891827482741490163589077739718655396186897444687934431989264505966168983043251698944833279910489667270451604655309568015706196 : Int) * (19793148146925546751877987935935703981121343916444230619898011489265473943213912354775081437424784639478727023854149145362681044384765625 : Int) = (-268434445783654965482980327178155479437310792373794889375868863978529011932337966086503397889666559820979334540903209310619136031412392 : Int) * 1 * 19793148146925546751877987935935703981121343916444230619898011489265473943213912354775081437424784639478727023854149145362681044384765625 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS001G025082P06LogY * q11EdgeS001G025082P06LogH0)) = N3.frac (-268434445783654965482980327178155479437310792373794889375868863978529011932337966086503397889666559820979334540903209310619136031412392) (19793148146925546751877987935935703981121343916444230619898011489265473943213912354775081437424784639478727023854149145362681044384765625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2184212351265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (11790665087163470768676846431985662231036746845549097271054002955309052313443231980531703675455303133813296099105881867423257773219971295761962890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (25753316313011470657069751658172729204420878486133365550407058819805843868284729492297995189842470127319662398147710697835882867790981653972045695083707275390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (14810904287 : Int) * (111424040949966021211429487702377693487966763745017064066592132019283217162889200004032851437650626628506073716965761873281 : Int) * (25753316313011470657069751658172729204420878486133365550407058819805843868284729492297995189842470127319662398147710697835882867790981653972045695083707275390625 : Int) = (1650290805780715296064693932809359560574098924064589409072043061604871767744987629645730576646733779140376963620146227161198713655647 : Int) * 2184212351265 * 11790665087163470768676846431985662231036746845549097271054002955309052313443231980531703675455303133813296099105881867423257773219971295761962890625 := rfl
  have hBridge32 : ((-q11EdgeS001G025082P06LogY) * q11EdgeS001G025082P06LogP6) = N3.frac (1650290805780715296064693932809359560574098924064589409072043061604871767744987629645730576646733779140376963620146227161198713655647) (25753316313011470657069751658172729204420878486133365550407058819805843868284729492297995189842470127319662398147710697835882867790981653972045695083707275390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (2184212351265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (2184212351265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (4770783595418579747100225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-14810904287 : Int) * (-14810904287 : Int) * (4770783595418579747100225 : Int) = (219362885798674978369 : Int) * 2184212351265 * 2184212351265 := rfl
  have hBridge37 : (q11EdgeS001G025082P06LogY * q11EdgeS001G025082P06LogY) = N3.frac (219362885798674978369) (4770783595418579747100225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS001G025082P06LogY ^ 2) = (q11EdgeS001G025082P06LogY * q11EdgeS001G025082P06LogY) := pow_two q11EdgeS001G025082P06LogY
  have hBridge39 : (q11EdgeS001G025082P06LogY ^ 2) = N3.frac (219362885798674978369) (4770783595418579747100225) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (4770783595418579747100225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (4770783595418579747100225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 4770783595418579747100225 - (219362885798674978369 : Int) * 1) * (4770783595418579747100225 : Int) = (4770564232532781072121856 : Int) * 1 * 4770783595418579747100225 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS001G025082P06LogY ^ 2)) = N3.frac (4770564232532781072121856) (4770783595418579747100225) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (25753316313011470657069751658172729204420878486133365550407058819805843868284729492297995189842470127319662398147710697835882867790981653972045695083707275390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (4770783595418579747100225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (25752132163348775125074171337785220558577787907532051382614181600213173783007751961607929141667602864296958254941779716269075755863459519147318601318400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (4770564232532781072121856 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1650290805780715296064693932809359560574098924064589409072043061604871767744987629645730576646733779140376963620146227161198713655647 : Int) * 4770783595418579747100225 * (25752132163348775125074171337785220558577787907532051382614181600213173783007751961607929141667602864296958254941779716269075755863459519147318601318400000000000 : Int) = (1650290805780715296064693932809359560574098924064589409072043061604871767744987629645730576646733779140376963620146227161198713655647 : Int) * 25753316313011470657069751658172729204420878486133365550407058819805843868284729492297995189842470127319662398147710697835882867790981653972045695083707275390625 * (4770564232532781072121856 : Int) := rfl
  have hBridge50 : (((-q11EdgeS001G025082P06LogY) * q11EdgeS001G025082P06LogP6) / ((1 : Rat) - (q11EdgeS001G025082P06LogY ^ 2))) = N3.frac (1650290805780715296064693932809359560574098924064589409072043061604871767744987629645730576646733779140376963620146227161198713655647) (25752132163348775125074171337785220558577787907532051382614181600213173783007751961607929141667602864296958254941779716269075755863459519147318601318400000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (25752132163348775125074171337785220558577787907532051382614181600213173783007751961607929141667602864296958254941779716269075755863459519147318601318400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (12876066081674387562537085668892610279288893953766025691307090800106586891503875980803964570833801432148479127470889858134537877931729759573659300659200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (1650290805780715296064693932809359560574098924064589409072043061604871767744987629645730576646733779140376963620146227161198713655647 : Int) * (12876066081674387562537085668892610279288893953766025691307090800106586891503875980803964570833801432148479127470889858134537877931729759573659300659200000000000 : Int) = (1650290805780715296064693932809359560574098924064589409072043061604871767744987629645730576646733779140376963620146227161198713655647 : Int) * 1 * 25752132163348775125074171337785220558577787907532051382614181600213173783007751961607929141667602864296958254941779716269075755863459519147318601318400000000000 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS001G025082P06LogY) * q11EdgeS001G025082P06LogP6) / ((1 : Rat) - (q11EdgeS001G025082P06LogY ^ 2)))) = N3.frac (1650290805780715296064693932809359560574098924064589409072043061604871767744987629645730576646733779140376963620146227161198713655647) (12876066081674387562537085668892610279288893953766025691307090800106586891503875980803964570833801432148479127470889858134537877931729759573659300659200000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge61 : (q11EdgeS001G025082P06LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS001G025082P06LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge62 : (q11EdgeS001G025082P06LogK : Rat) = N3.frac (1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS001G025082P06LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((542350361745 : Int) * 1099511627776 - (1084700723489 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS001G025082P06LogUp - q11EdgeS001G025082P06LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1084700723489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1084700723489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (1084700723489 : Int) = (1 : Int) * 1099511627776 * (1084700723489 : Int) := rfl
  have hBridge77 : ((q11EdgeS001G025082P06LogUp - q11EdgeS001G025082P06LogDown) / q11EdgeS001G025082P06LogDown) = N3.frac (1) (1084700723489) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (19793148146925546751877987935935703981121343916444230619898011489265473943213912354775081437424784639478727023854149145362681044384765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (12876066081674387562537085668892610279288893953766025691307090800106586891503875980803964570833801432148479127470889858134537877931729759573659300659200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (28327345379683652637581588471563742614435566698285256520875599760234491161308527157768722055834363150726654080435957687895983331449805471062050461450240000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-268434445783654965482980327178155479437310792373794889375868863978529011932337966086503397889666559820979334540903209310619136031412392 : Int) * 12876066081674387562537085668892610279288893953766025691307090800106586891503875980803964570833801432148479127470889858134537877931729759573659300659200000000000 - (1650290805780715296064693932809359560574098924064589409072043061604871767744987629645730576646733779140376963620146227161198713655647 : Int) * 19793148146925546751877987935935703981121343916444230619898011489265473943213912354775081437424784639478727023854149145362681044384765625) * (28327345379683652637581588471563742614435566698285256520875599760234491161308527157768722055834363150726654080435957687895983331449805471062050461450240000000000 : Int) = (-384175129750579314114405745833437074081942295671899648646983918124140141328217135977679207201158330921929299847370777894217311795059339405035940551863573774289 : Int) * 19793148146925546751877987935935703981121343916444230619898011489265473943213912354775081437424784639478727023854149145362681044384765625 * 12876066081674387562537085668892610279288893953766025691307090800106586891503875980803964570833801432148479127470889858134537877931729759573659300659200000000000 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS001G025082P06LogY * q11EdgeS001G025082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS001G025082P06LogY) * q11EdgeS001G025082P06LogP6) / ((1 : Rat) - (q11EdgeS001G025082P06LogY ^ 2))))) = N3.frac (-384175129750579314114405745833437074081942295671899648646983918124140141328217135977679207201158330921929299847370777894217311795059339405035940551863573774289) (28327345379683652637581588471563742614435566698285256520875599760234491161308527157768722055834363150726654080435957687895983331449805471062050461450240000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS001G025082P06LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (28327345379683652637581588471563742614435566698285256520875599760234491161308527157768722055834363150726654080435957687895983331449805471062050461450240000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (1383171161117365851444413499588073369845486655189709791058378894542699763735767927625425881632537263219074906271286996479296061105947532766701682688000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-384175129750579314114405745833437074081942295671899648646983918124140141328217135977679207201158330921929299847370777894217311795059339405035940551863573774289 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 28327345379683652637581588471563742614435566698285256520875599760234491161308527157768722055834363150726654080435957687895983331449805471062050461450240000000000) * (1383171161117365851444413499588073369845486655189709791058378894542699763735767927625425881632537263219074906271286996479296061105947532766701682688000000000000000000000 : Int) = (939982639302975487173536257074162696711524317237554134280059972285252840496956383748905296677811898485303259344584267164503984449610104328629479175701576064069007194771 : Int) * 28327345379683652637581588471563742614435566698285256520875599760234491161308527157768722055834363150726654080435957687895983331449805471062050461450240000000000 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS001G025082P06LogY * q11EdgeS001G025082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS001G025082P06LogY) * q11EdgeS001G025082P06LogP6) / ((1 : Rat) - (q11EdgeS001G025082P06LogY ^ 2))))) + ((q11EdgeS001G025082P06LogK : Rat) * L2.lo)) = N3.frac (939982639302975487173536257074162696711524317237554134280059972285252840496956383748905296677811898485303259344584267164503984449610104328629479175701576064069007194771) (1383171161117365851444413499588073369845486655189709791058378894542699763735767927625425881632537263219074906271286996479296061105947532766701682688000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (19793148146925546751877987935935703981121343916444230619898011489265473943213912354775081437424784639478727023854149145362681044384765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (12876066081674387562537085668892610279288893953766025691307090800106586891503875980803964570833801432148479127470889858134537877931729759573659300659200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (141636726898418263187907942357818713072177833491426282604377998801172455806542635788843610279171815753633270402179788439479916657249027355310252307251200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-268434445783654965482980327178155479437310792373794889375868863978529011932337966086503397889666559820979334540903209310619136031412392 : Int) * 12876066081674387562537085668892610279288893953766025691307090800106586891503875980803964570833801432148479127470889858134537877931729759573659300659200000000000 + (1650290805780715296064693932809359560574098924064589409072043061604871767744987629645730576646733779140376963620146227161198713655647 : Int) * 19793148146925546751877987935935703981121343916444230619898011489265473943213912354775081437424784639478727023854149145362681044384765625) * (141636726898418263187907942357818713072177833491426282604377998801172455806542635788843610279171815753633270402179788439479916657249027355310252307251200000000000 : Int) = (-1920875648752896570572028692860787643233974964936231721429009257990524377220118680303448680698612764219918647030781203242943417887003497381962705212946168447211 : Int) * 19793148146925546751877987935935703981121343916444230619898011489265473943213912354775081437424784639478727023854149145362681044384765625 * 12876066081674387562537085668892610279288893953766025691307090800106586891503875980803964570833801432148479127470889858134537877931729759573659300659200000000000 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS001G025082P06LogY * q11EdgeS001G025082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS001G025082P06LogY) * q11EdgeS001G025082P06LogP6) / ((1 : Rat) - (q11EdgeS001G025082P06LogY ^ 2))))) = N3.frac (-1920875648752896570572028692860787643233974964936231721429009257990524377220118680303448680698612764219918647030781203242943417887003497381962705212946168447211) (141636726898418263187907942357818713072177833491426282604377998801172455806542635788843610279171815753633270402179788439479916657249027355310252307251200000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (141636726898418263187907942357818713072177833491426282604377998801172455806542635788843610279171815753633270402179788439479916657249027355310252307251200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1084700723489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (141636726898418263187907942357818713072177833491426282604377998801172455806542635788843610279171815753633270402179788439479916657249027355310252307251200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-1920875648752896570572028692860787643233974964936231721429009257990524377220118680303448680698612764219918647030781203242943417887003497381962705212946168447211 : Int) * 1084700723489 + (1 : Int) * 141636726898418263187907942357818713072177833491426282604377998801172455806542635788843610279171815753633270402179788439479916657249027355310252307251200000000000) * (141636726898418263187907942357818713072177833491426282604377998801172455806542635788843610279171815753633270402179788439479916657249027355310252307251200000000000 : Int) = (-1920875648622319791345002937346570706631668827196476446888931392333676352334111693068053227725603882234163325963664224470210004838828293319992745072146168447211 : Int) * 141636726898418263187907942357818713072177833491426282604377998801172455806542635788843610279171815753633270402179788439479916657249027355310252307251200000000000 * 1084700723489 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS001G025082P06LogY * q11EdgeS001G025082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS001G025082P06LogY) * q11EdgeS001G025082P06LogP6) / ((1 : Rat) - (q11EdgeS001G025082P06LogY ^ 2))))) + ((q11EdgeS001G025082P06LogUp - q11EdgeS001G025082P06LogDown) / q11EdgeS001G025082P06LogDown)) = N3.frac (-1920875648622319791345002937346570706631668827196476446888931392333676352334111693068053227725603882234163325963664224470210004838828293319992745072146168447211) (141636726898418263187907942357818713072177833491426282604377998801172455806542635788843610279171815753633270402179788439479916657249027355310252307251200000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS001G025082P06LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (141636726898418263187907942357818713072177833491426282604377998801172455806542635788843610279171815753633270402179788439479916657249027355310252307251200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (1383171161117365851444413499588073369845486655189709791058378894542699763735767927625425881632537263219074906271286996479296061105947532766701682688000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-1920875648622319791345002937346570706631668827196476446888931392333676352334111693068053227725603882234163325963664224470210004838828293319992745072146168447211 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 141636726898418263187907942357818713072177833491426282604377998801172455806542635788843610279171815753633270402179788439479916657249027355310252307251200000000000) * (1383171161117365851444413499588073369845486655189709791058378894542699763735767927625425881632537263219074906271286996479296061105947532766701682688000000000000000000000 : Int) = (939982639304250651034558351983528252638926178502406092379846749939339272498043805483490406678658875127533013090212797249997244454870340580042241620471309733791119033709 : Int) * 141636726898418263187907942357818713072177833491426282604377998801172455806542635788843610279171815753633270402179788439479916657249027355310252307251200000000000 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS001G025082P06LogY * q11EdgeS001G025082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS001G025082P06LogY) * q11EdgeS001G025082P06LogP6) / ((1 : Rat) - (q11EdgeS001G025082P06LogY ^ 2))))) + ((q11EdgeS001G025082P06LogUp - q11EdgeS001G025082P06LogDown) / q11EdgeS001G025082P06LogDown)) + ((q11EdgeS001G025082P06LogK : Rat) * L2.hi)) = N3.frac (939982639304250651034558351983528252638926178502406092379846749939339272498043805483490406678658875127533013090212797249997244454870340580042241620471309733791119033709) (1383171161117365851444413499588073369845486655189709791058378894542699763735767927625425881632537263219074906271286996479296061105947532766701682688000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (1383171161117365851444413499588073369845486655189709791058378894542699763735767927625425881632537263219074906271286996479296061105947532766701682688000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (747211820832 : Int) * 1383171161117365851444413499588073369845486655189709791058378894542699763735767927625425881632537263219074906271286996479296061105947532766701682688000000000000000000000 ≤ (939982639302975487173536257074162696711524317237554134280059972285252840496956383748905296677811898485303259344584267164503984449610104328629479175701576064069007194771 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 376674429123231144241437180489658222609766492797655784849798820436850542651708934182092339501633065394038080704660701248005635643435307395962448597193366714917685559296 rfl
  have hInt115 : (939982639302975487173536257074162696711524317237554134280059972285252840496956383748905296677811898485303259344584267164503984449610104328629479175701576064069007194771 : Int) * 1099511627776 < ((747211820832 : Int)+1) * 1383171161117365851444413499588073369845486655189709791058378894542699763735767927625425881632537263219074906271286996479296061105947532766701682688000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1006496731994134707202976319098415147235720162392054006208580074105849221084058993443333542130904197825036825566626295231290425462512225370739234090806633285082314440703 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS001G025082P06LogY * q11EdgeS001G025082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS001G025082P06LogY) * q11EdgeS001G025082P06LogP6) / ((1 : Rat) - (q11EdgeS001G025082P06LogY ^ 2))))) + ((q11EdgeS001G025082P06LogK : Rat) * L2.lo))) = N3.frac (747211820832) 1099511627776 := root129_rdn_cert (747211820832 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (1383171161117365851444413499588073369845486655189709791058378894542699763735767927625425881632537263219074906271286996479296061105947532766701682688000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((747211820834 : Int)-1) * 1383171161117365851444413499588073369845486655189709791058378894542699763735767927625425881632537263219074906271286996479296061105947532766701682688000000000000000000000 < (939982639304250651034558351983528252638926178502406092379846749939339272498043805483490406678658875127533013090212797249997244454870340580042241620471309733791119033709 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 395560760519397905695109266066370614573778543565453730757775433605718852388616739599942484455383125210621332960256457029190257814658589938831930603346520325958804701183 rfl
  have hInt119 : (939982639304250651034558351983528252638926178502406092379846749939339272498043805483490406678658875127533013090212797249997244454870340580042241620471309733791119033709 : Int) * 1099511627776 ≤ (747211820834 : Int) * 1383171161117365851444413499588073369845486655189709791058378894542699763735767927625425881632537263219074906271286996479296061105947532766701682688000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 987610400597967945749304233521702755271708111624256060300603460936980911347151188025483397177154138008453573311030539450105803291288942827869752084653479674041195298816 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS001G025082P06LogY * q11EdgeS001G025082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS001G025082P06LogY) * q11EdgeS001G025082P06LogP6) / ((1 : Rat) - (q11EdgeS001G025082P06LogY ^ 2))))) + ((q11EdgeS001G025082P06LogUp - q11EdgeS001G025082P06LogDown) / q11EdgeS001G025082P06LogDown)) + ((q11EdgeS001G025082P06LogK : Rat) * L2.hi))) = N3.frac (747211820834) 1099511627776 := root129_rup_cert (747211820834 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS001G025082P06LogPositive.lo = N3.frac (23350369401) (34359738368) := rfl
  have hBridge122 : q11EdgeS001G025082P06LogPositive.hi = N3.frac (373605910417) (549755813888) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (747211820832 : Int) * 34359738368 = (23350369401 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS001G025082P06LogY * q11EdgeS001G025082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS001G025082P06LogY) * q11EdgeS001G025082P06LogP6) / ((1 : Rat) - (q11EdgeS001G025082P06LogY ^ 2))))) + ((q11EdgeS001G025082P06LogK : Rat) * L2.lo))) = q11EdgeS001G025082P06LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (747211820834 : Int) * 549755813888 = (373605910417 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS001G025082P06LogY * q11EdgeS001G025082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS001G025082P06LogY) * q11EdgeS001G025082P06LogP6) / ((1 : Rat) - (q11EdgeS001G025082P06LogY ^ 2))))) + ((q11EdgeS001G025082P06LogUp - q11EdgeS001G025082P06LogDown) / q11EdgeS001G025082P06LogDown)) + ((q11EdgeS001G025082P06LogK : Rat) * L2.hi))) = q11EdgeS001G025082P06LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS001G025082P06LogValue : QI := ⟨((23350369401 : Rat) / 34359738368), ((373605910417 : Rat) / 549755813888)⟩
theorem q11EdgeS001G025082P06LogValue_exact : logI q11EdgeS001G025082P06LogArgument = q11EdgeS001G025082P06LogValue := by
  refine q11LogI082_exact q11EdgeS001G025082P06LogArgument q11EdgeS001G025082P06LogK q11EdgeS001G025082P06LogPositive q11EdgeS001G025082P06LogValue q11EdgeS001G025082P06LogK_exact q11EdgeS001G025082P06LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G025082P06LogArgument = N3.frac (3098512342707604105390102820395573584216241) (1570410287297381224857460033634556025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1570410287297381224857460033634556025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1570410287297381224857460033634556024999999 rfl
  have hInt7 : (0 : Int) * 1570410287297381224857460033634556025000000 < (3098512342707604105390102820395573584216241 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3098512342707604105390102820395573584216240 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS001G025082P06LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G025082P06LogPositive.lo = N3.frac (23350369401) (34359738368) := rfl
  have hBridge10 : q11EdgeS001G025082P06LogPositive.hi = N3.frac (373605910417) (549755813888) := rfl
  have hBridge11 : q11EdgeS001G025082P06LogValue.lo = N3.frac (23350369401) (34359738368) := rfl
  have hBridge12 : q11EdgeS001G025082P06LogValue.hi = N3.frac (373605910417) (549755813888) := rfl
  have hInt13 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (23350369401 : Int) * 34359738368 = (23350369401 : Int) * 34359738368 := rfl
  have hBridge16 : q11EdgeS001G025082P06LogPositive.lo = q11EdgeS001G025082P06LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (373605910417 : Int) * 549755813888 = (373605910417 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS001G025082P06LogPositive.hi = q11EdgeS001G025082P06LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS001G025082P06AtanMagnitude : Rat := ((1754365229545089526329 : Rat) / 143927009525000000000)
def q11EdgeS001G025082P06AtanReduced : Rat := ((143927009525000000000 : Rat) / 1754365229545089526329)
def q11EdgeS001G025082P06AtanRatio : Rat := ((143927009525000000000 : Rat) / 1754365229545089526329)
def q11EdgeS001G025082P06AtanDown : Rat := ((5637702239 : Rat) / 68719476736)
def q11EdgeS001G025082P06AtanUp : Rat := ((90203235825 : Rat) / 1099511627776)
def q11EdgeS001G025082P06AtanIndex : Nat := 0
theorem q11EdgeS001G025082P06AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS001G025082P06AtanArgument = q11EdgeS001G025082P06AtanMagnitude := by
  have hBridge1 : q11EdgeS001G025082P06AtanArgument = N3.frac (1754365229545089526329) (143927009525000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (143927009525000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 143927009524999999999 rfl
  have hInt5 : (0 : Int) * 143927009525000000000 ≤ (1754365229545089526329 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1754365229545089526329 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS001G025082P06AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS001G025082P06AtanMagnitude = N3.frac (1754365229545089526329) (143927009525000000000) := rfl
  have hInt8 : (143927009525000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (143927009525000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1754365229545089526329 : Int) * 143927009525000000000 = (1754365229545089526329 : Int) * 143927009525000000000 := rfl
  have hBridge11 : q11EdgeS001G025082P06AtanArgument = q11EdgeS001G025082P06AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS001G025082P06AtanReduced_exact : q11AtanPArg082 q11EdgeS001G025082P06AtanMagnitude = q11EdgeS001G025082P06AtanReduced := by
  have hBridge1 : q11EdgeS001G025082P06AtanMagnitude = N3.frac (1754365229545089526329) (143927009525000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (143927009525000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 143927009524999999999 rfl
  have hInt5 : (1 : Int) * 143927009525000000000 < (1754365229545089526329 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1610438220020089526328 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS001G025082P06AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (143927009525000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (1754365229545089526329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1754365229545089526329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 143927009525000000000 * (1754365229545089526329 : Int) = (143927009525000000000 : Int) * 1 * (1754365229545089526329 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS001G025082P06AtanMagnitude) = N3.frac (143927009525000000000) (1754365229545089526329) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS001G025082P06AtanReduced = N3.frac (143927009525000000000) (1754365229545089526329) := rfl
  have hInt14 : (1754365229545089526329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1754365229545089526329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (143927009525000000000 : Int) * 1754365229545089526329 = (143927009525000000000 : Int) * 1754365229545089526329 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS001G025082P06AtanMagnitude) = q11EdgeS001G025082P06AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS001G025082P06AtanIndex_exact : atIdx q11EdgeS001G025082P06AtanReduced = q11EdgeS001G025082P06AtanIndex := by
  have hBridge1 : q11EdgeS001G025082P06AtanReduced = N3.frac (143927009525000000000) (1754365229545089526329) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (1754365229545089526329 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1754365229545089526328 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (143927009525000000000 : Int) * 8 < (1 : Int) * 1754365229545089526329 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 602949153345089526328 rfl
  have hBridge13 : q11EdgeS001G025082P06AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS001G025082P06AtanIndex]
theorem q11EdgeS001G025082P06AtanRatio_exact : (q11EdgeS001G025082P06AtanReduced - (q11EdgeS001G025082P06AtanIndex : Rat) / 4) / (1 + q11EdgeS001G025082P06AtanReduced * ((q11EdgeS001G025082P06AtanIndex : Rat) / 4)) = q11EdgeS001G025082P06AtanRatio := by
  have hBridge1 : q11EdgeS001G025082P06AtanReduced = N3.frac (143927009525000000000) (1754365229545089526329) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS001G025082P06AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS001G025082P06AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS001G025082P06AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS001G025082P06AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (1754365229545089526329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1754365229545089526329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((143927009525000000000 : Int) * 1 - (0 : Int) * 1754365229545089526329) * (1754365229545089526329 : Int) = (143927009525000000000 : Int) * 1754365229545089526329 * 1 := rfl
  have hBridge16 : (q11EdgeS001G025082P06AtanReduced - ((q11EdgeS001G025082P06AtanIndex : Rat) / (4 : Rat))) = N3.frac (143927009525000000000) (1754365229545089526329) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (1754365229545089526329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (143927009525000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1754365229545089526329 * 1 := rfl
  have hBridge22 : (q11EdgeS001G025082P06AtanReduced * ((q11EdgeS001G025082P06AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS001G025082P06AtanReduced * ((q11EdgeS001G025082P06AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1754365229545089526329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1754365229545089526329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (143927009525000000000 : Int) * 1 * (1754365229545089526329 : Int) = (143927009525000000000 : Int) * 1754365229545089526329 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS001G025082P06AtanReduced - ((q11EdgeS001G025082P06AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G025082P06AtanReduced * ((q11EdgeS001G025082P06AtanIndex : Rat) / (4 : Rat))))) = N3.frac (143927009525000000000) (1754365229545089526329) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS001G025082P06AtanRatio = N3.frac (143927009525000000000) (1754365229545089526329) := rfl
  have hInt35 : (1754365229545089526329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (1754365229545089526329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (143927009525000000000 : Int) * 1754365229545089526329 = (143927009525000000000 : Int) * 1754365229545089526329 := rfl
  have hBridge38 : ((q11EdgeS001G025082P06AtanReduced - ((q11EdgeS001G025082P06AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G025082P06AtanReduced * ((q11EdgeS001G025082P06AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS001G025082P06AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS001G025082P06AtanDown_exact : rdn q11EdgeS001G025082P06AtanRatio = q11EdgeS001G025082P06AtanDown := by
  have hBridge1 : q11EdgeS001G025082P06AtanRatio = N3.frac (143927009525000000000) (1754365229545089526329) := rfl
  have hInt2 : 0 < (1754365229545089526329 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (90203235824 : Int) * 1754365229545089526329 ≤ (143927009525000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1683003781752755989904 rfl
  have hInt4 : (143927009525000000000 : Int) * 1099511627776 < ((90203235824 : Int)+1) * 1754365229545089526329 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 71361447792333536424 rfl
  have hBridge5 : (rdn q11EdgeS001G025082P06AtanRatio) = N3.frac (90203235824) 1099511627776 := root129_rdn_cert (90203235824 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G025082P06AtanDown = N3.frac (5637702239) (68719476736) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (90203235824 : Int) * 68719476736 = (5637702239 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS001G025082P06AtanRatio) = q11EdgeS001G025082P06AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS001G025082P06AtanUp_exact : rup q11EdgeS001G025082P06AtanRatio = q11EdgeS001G025082P06AtanUp := by
  have hBridge1 : q11EdgeS001G025082P06AtanRatio = N3.frac (143927009525000000000) (1754365229545089526329) := rfl
  have hInt2 : 0 < (1754365229545089526329 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((90203235825 : Int)-1) * 1754365229545089526329 < (143927009525000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1683003781752755989903 rfl
  have hInt4 : (143927009525000000000 : Int) * 1099511627776 ≤ (90203235825 : Int) * 1754365229545089526329 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 71361447792333536425 rfl
  have hBridge5 : (rup q11EdgeS001G025082P06AtanRatio) = N3.frac (90203235825) 1099511627776 := root129_rup_cert (90203235825 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G025082P06AtanUp = N3.frac (90203235825) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (90203235825 : Int) * 1099511627776 = (90203235825 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS001G025082P06AtanRatio) = q11EdgeS001G025082P06AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS001G025082P06AtanH0 : Rat := ((8119516608188557902290230200971817871785426754746791195985733711426466602412474809799214256975031949850197122053 : Rat) / (3465 * 2 ^ 360))
def q11EdgeS001G025082P06AtanH1 : Rat := ((572099812977730753261707892161263730104552441686807156452395807740253721339935519048921147 : Rat) / (3465 * 2 ^ 288))
def q11EdgeS001G025082P06AtanH2 : Rat := ((72632388725116737071500914717465832950257664349526087980977129296773 : Rat) / (3465 * 2 ^ 216))
def q11EdgeS001G025082P06AtanH3 : Rat := ((2196280162794672501133743336483864304514879935 : Rat) / (693 * 2 ^ 144))
def q11EdgeS001G025082P06AtanH4 : Rat := ((51659978132745466832567 : Rat) / (99 * 2 ^ 72))
def q11EdgeS001G025082P06AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G025082P06AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G025082P06AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G025082P06AtanP1 : Rat := ((31783686535625613121 : Rat) / (1 * 2 ^ 72))
def q11EdgeS001G025082P06AtanP2 : Rat := ((1010202729794908888885485443247167360641 : Rat) / (1 * 2 ^ 144))
def q11EdgeS001G025082P06AtanP3 : Rat := ((32107966901234685045851127479359790677046769415834948570561 : Rat) / (1 * 2 ^ 216))
def q11EdgeS001G025082P06AtanP4 : Rat := ((1020509555285085699348830468145283221326201080374697003141765002092238155930881 : Rat) / (1 * 2 ^ 288))
def q11EdgeS001G025082P06AtanP5 : Rat := ((32435555811791860596606705727509074242303263838530528310428555034698183113081069472994538122689601 : Rat) / (1 * 2 ^ 360))
def q11EdgeS001G025082P06AtanP6 : Rat := ((1030921538530782063169750414032377585265125101743803221965113888605909165562976963802620191257691587499111857195854721 : Rat) / (1 * 2 ^ 432))
theorem q11EdgeS001G025082P06AtanH6_exact : hsum (-q11EdgeS001G025082P06AtanDown ^ 2) 6 0 = q11EdgeS001G025082P06AtanH6 := by
  have hBridge1 : q11EdgeS001G025082P06AtanDown = N3.frac (5637702239) (68719476736) := rfl
  have hInt2 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (5637702239 : Int) * (5637702239 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (31783686535625613121 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS001G025082P06AtanDown * q11EdgeS001G025082P06AtanDown) = N3.frac (31783686535625613121) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G025082P06AtanDown ^ 2) = (q11EdgeS001G025082P06AtanDown * q11EdgeS001G025082P06AtanDown) := pow_two q11EdgeS001G025082P06AtanDown
  have hBridge8 : (q11EdgeS001G025082P06AtanDown ^ 2) = N3.frac (31783686535625613121) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G025082P06AtanDown ^ 2)) = N3.frac (-31783686535625613121) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (31783686535625613121) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G025082P06AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS001G025082P06AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS001G025082P06AtanH5_exact : hsum (-q11EdgeS001G025082P06AtanDown ^ 2) 5 1 = q11EdgeS001G025082P06AtanH5 := by
  have hBridge1 : q11EdgeS001G025082P06AtanDown = N3.frac (5637702239) (68719476736) := rfl
  have hInt2 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (5637702239 : Int) * (5637702239 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (31783686535625613121 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS001G025082P06AtanDown * q11EdgeS001G025082P06AtanDown) = N3.frac (31783686535625613121) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G025082P06AtanDown ^ 2) = (q11EdgeS001G025082P06AtanDown * q11EdgeS001G025082P06AtanDown) := pow_two q11EdgeS001G025082P06AtanDown
  have hBridge8 : (q11EdgeS001G025082P06AtanDown ^ 2) = N3.frac (31783686535625613121) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G025082P06AtanDown ^ 2)) = N3.frac (-31783686535625613121) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (31783686535625613121) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G025082P06AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G025082P06AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-31783686535625613121 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS001G025082P06AtanDown ^ 2)) * q11EdgeS001G025082P06AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G025082P06AtanDown ^ 2)) * q11EdgeS001G025082P06AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G025082P06AtanDown ^ 2)) * q11EdgeS001G025082P06AtanH6)) = q11EdgeS001G025082P06AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G025082P06AtanDown ^ 2) 5 0 q11EdgeS001G025082P06AtanH6 q11EdgeS001G025082P06AtanH5 q11EdgeS001G025082P06AtanH6_exact hBridge33
private theorem root158SharedFracBridge_78d672903ac810d3 : q11EdgeS001G025082P06AtanH4 = N3.frac (51659978132745466832567) (((99 * 2 ^ 72 : Nat) : Int)) := by simp only [q11EdgeS001G025082P06AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G025082P06AtanH4_exact : hsum (-q11EdgeS001G025082P06AtanDown ^ 2) 4 2 = q11EdgeS001G025082P06AtanH4 := by
  have hBridge1 : q11EdgeS001G025082P06AtanDown = N3.frac (5637702239) (68719476736) := rfl
  have hInt2 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (5637702239 : Int) * (5637702239 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (31783686535625613121 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS001G025082P06AtanDown * q11EdgeS001G025082P06AtanDown) = N3.frac (31783686535625613121) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G025082P06AtanDown ^ 2) = (q11EdgeS001G025082P06AtanDown * q11EdgeS001G025082P06AtanDown) := pow_two q11EdgeS001G025082P06AtanDown
  have hBridge8 : (q11EdgeS001G025082P06AtanDown ^ 2) = N3.frac (31783686535625613121) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G025082P06AtanDown ^ 2)) = N3.frac (-31783686535625613121) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (31783686535625613121) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G025082P06AtanH4 = N3.frac (51659978132745466832567) (((99 * 2 ^ 72 : Nat) : Int)) := root158SharedFracBridge_78d672903ac810d3
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G025082P06AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-31783686535625613121 : Int) * (1 : Int) * (((11 * 2 ^ 72 : Nat) : Int) : Int) = (-31783686535625613121 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS001G025082P06AtanDown ^ 2)) * q11EdgeS001G025082P06AtanH5) = N3.frac (-31783686535625613121) (((11 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 72 : Nat) : Int) + (-31783686535625613121 : Int) * 9) * (((99 * 2 ^ 72 : Nat) : Int) : Int) = (51659978132745466832567 : Int) * 9 * ((11 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G025082P06AtanDown ^ 2)) * q11EdgeS001G025082P06AtanH5)) = N3.frac (51659978132745466832567) (((99 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (51659978132745466832567 : Int) * ((99 * 2 ^ 72 : Nat) : Int) = (51659978132745466832567 : Int) * ((99 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G025082P06AtanDown ^ 2)) * q11EdgeS001G025082P06AtanH5)) = q11EdgeS001G025082P06AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G025082P06AtanDown ^ 2) 4 1 q11EdgeS001G025082P06AtanH5 q11EdgeS001G025082P06AtanH4 q11EdgeS001G025082P06AtanH5_exact hBridge33
private theorem root158SharedFracBridge_9157234fa9ea4eb9 : q11EdgeS001G025082P06AtanH3 = N3.frac (2196280162794672501133743336483864304514879935) (((693 * 2 ^ 144 : Nat) : Int)) := by simp only [q11EdgeS001G025082P06AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G025082P06AtanH3_exact : hsum (-q11EdgeS001G025082P06AtanDown ^ 2) 3 3 = q11EdgeS001G025082P06AtanH3 := by
  have hBridge1 : q11EdgeS001G025082P06AtanDown = N3.frac (5637702239) (68719476736) := rfl
  have hInt2 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (5637702239 : Int) * (5637702239 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (31783686535625613121 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS001G025082P06AtanDown * q11EdgeS001G025082P06AtanDown) = N3.frac (31783686535625613121) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G025082P06AtanDown ^ 2) = (q11EdgeS001G025082P06AtanDown * q11EdgeS001G025082P06AtanDown) := pow_two q11EdgeS001G025082P06AtanDown
  have hBridge8 : (q11EdgeS001G025082P06AtanDown ^ 2) = N3.frac (31783686535625613121) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G025082P06AtanDown ^ 2)) = N3.frac (-31783686535625613121) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (31783686535625613121) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G025082P06AtanH3 = N3.frac (2196280162794672501133743336483864304514879935) (((693 * 2 ^ 144 : Nat) : Int)) := root158SharedFracBridge_9157234fa9ea4eb9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G025082P06AtanH4 = N3.frac (51659978132745466832567) (((99 * 2 ^ 72 : Nat) : Int)) := root158SharedFracBridge_78d672903ac810d3
  have hInt20 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-31783686535625613121 : Int) * (51659978132745466832567 : Int) * (((99 * 2 ^ 144 : Nat) : Int) : Int) = (-1641944551408455696898967501189069225311607 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * ((99 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G025082P06AtanDown ^ 2)) * q11EdgeS001G025082P06AtanH4) = N3.frac (-1641944551408455696898967501189069225311607) (((99 * 2 ^ 144 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 144 : Nat) : Int) + (-1641944551408455696898967501189069225311607 : Int) * 7) * (((693 * 2 ^ 144 : Nat) : Int) : Int) = (2196280162794672501133743336483864304514879935 : Int) * 7 * ((99 * 2 ^ 144 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G025082P06AtanDown ^ 2)) * q11EdgeS001G025082P06AtanH4)) = N3.frac (2196280162794672501133743336483864304514879935) (((693 * 2 ^ 144 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (2196280162794672501133743336483864304514879935 : Int) * ((693 * 2 ^ 144 : Nat) : Int) = (2196280162794672501133743336483864304514879935 : Int) * ((693 * 2 ^ 144 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G025082P06AtanDown ^ 2)) * q11EdgeS001G025082P06AtanH4)) = q11EdgeS001G025082P06AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G025082P06AtanDown ^ 2) 3 2 q11EdgeS001G025082P06AtanH4 q11EdgeS001G025082P06AtanH3 q11EdgeS001G025082P06AtanH4_exact hBridge33
private theorem root158SharedFracBridge_47939ae8074e3cc3 : q11EdgeS001G025082P06AtanH2 = N3.frac (72632388725116737071500914717465832950257664349526087980977129296773) (((3465 * 2 ^ 216 : Nat) : Int)) := by simp only [q11EdgeS001G025082P06AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G025082P06AtanH2_exact : hsum (-q11EdgeS001G025082P06AtanDown ^ 2) 2 4 = q11EdgeS001G025082P06AtanH2 := by
  have hBridge1 : q11EdgeS001G025082P06AtanDown = N3.frac (5637702239) (68719476736) := rfl
  have hInt2 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (5637702239 : Int) * (5637702239 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (31783686535625613121 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS001G025082P06AtanDown * q11EdgeS001G025082P06AtanDown) = N3.frac (31783686535625613121) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G025082P06AtanDown ^ 2) = (q11EdgeS001G025082P06AtanDown * q11EdgeS001G025082P06AtanDown) := pow_two q11EdgeS001G025082P06AtanDown
  have hBridge8 : (q11EdgeS001G025082P06AtanDown ^ 2) = N3.frac (31783686535625613121) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G025082P06AtanDown ^ 2)) = N3.frac (-31783686535625613121) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (31783686535625613121) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G025082P06AtanH2 = N3.frac (72632388725116737071500914717465832950257664349526087980977129296773) (((3465 * 2 ^ 216 : Nat) : Int)) := root158SharedFracBridge_47939ae8074e3cc3
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G025082P06AtanH3 = N3.frac (2196280162794672501133743336483864304514879935) (((693 * 2 ^ 144 : Nat) : Int)) := root158SharedFracBridge_9157234fa9ea4eb9
  have hInt20 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-31783686535625613121 : Int) * (2196280162794672501133743336483864304514879935 : Int) * (((693 * 2 ^ 216 : Nat) : Int) : Int) = (-69805880238678662031255693463555329347327352610889223652075627135 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * ((693 * 2 ^ 144 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G025082P06AtanDown ^ 2)) * q11EdgeS001G025082P06AtanH3) = N3.frac (-69805880238678662031255693463555329347327352610889223652075627135) (((693 * 2 ^ 216 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 216 : Nat) : Int) + (-69805880238678662031255693463555329347327352610889223652075627135 : Int) * 5) * (((3465 * 2 ^ 216 : Nat) : Int) : Int) = (72632388725116737071500914717465832950257664349526087980977129296773 : Int) * 5 * ((693 * 2 ^ 216 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G025082P06AtanDown ^ 2)) * q11EdgeS001G025082P06AtanH3)) = N3.frac (72632388725116737071500914717465832950257664349526087980977129296773) (((3465 * 2 ^ 216 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (72632388725116737071500914717465832950257664349526087980977129296773 : Int) * ((3465 * 2 ^ 216 : Nat) : Int) = (72632388725116737071500914717465832950257664349526087980977129296773 : Int) * ((3465 * 2 ^ 216 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G025082P06AtanDown ^ 2)) * q11EdgeS001G025082P06AtanH3)) = q11EdgeS001G025082P06AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G025082P06AtanDown ^ 2) 2 3 q11EdgeS001G025082P06AtanH3 q11EdgeS001G025082P06AtanH2 q11EdgeS001G025082P06AtanH3_exact hBridge33
private theorem root158SharedFracBridge_28afb2792e61b9f6 : q11EdgeS001G025082P06AtanH1 = N3.frac (572099812977730753261707892161263730104552441686807156452395807740253721339935519048921147) (((3465 * 2 ^ 288 : Nat) : Int)) := by simp only [q11EdgeS001G025082P06AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G025082P06AtanH1_exact : hsum (-q11EdgeS001G025082P06AtanDown ^ 2) 1 5 = q11EdgeS001G025082P06AtanH1 := by
  have hBridge1 : q11EdgeS001G025082P06AtanDown = N3.frac (5637702239) (68719476736) := rfl
  have hInt2 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (5637702239 : Int) * (5637702239 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (31783686535625613121 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS001G025082P06AtanDown * q11EdgeS001G025082P06AtanDown) = N3.frac (31783686535625613121) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G025082P06AtanDown ^ 2) = (q11EdgeS001G025082P06AtanDown * q11EdgeS001G025082P06AtanDown) := pow_two q11EdgeS001G025082P06AtanDown
  have hBridge8 : (q11EdgeS001G025082P06AtanDown ^ 2) = N3.frac (31783686535625613121) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G025082P06AtanDown ^ 2)) = N3.frac (-31783686535625613121) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (31783686535625613121) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G025082P06AtanH1 = N3.frac (572099812977730753261707892161263730104552441686807156452395807740253721339935519048921147) (((3465 * 2 ^ 288 : Nat) : Int)) := root158SharedFracBridge_28afb2792e61b9f6
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G025082P06AtanH2 = N3.frac (72632388725116737071500914717465832950257664349526087980977129296773) (((3465 * 2 ^ 216 : Nat) : Int)) := root158SharedFracBridge_47939ae8074e3cc3
  have hInt20 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-31783686535625613121 : Int) * (72632388725116737071500914717465832950257664349526087980977129296773 : Int) * (((3465 * 2 ^ 288 : Nat) : Int) : Int) = (-2308525075572818427758604448314340211474412484129457191340085571345497709540529691758533 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * ((3465 * 2 ^ 216 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G025082P06AtanDown ^ 2)) * q11EdgeS001G025082P06AtanH2) = N3.frac (-2308525075572818427758604448314340211474412484129457191340085571345497709540529691758533) (((3465 * 2 ^ 288 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 288 : Nat) : Int) + (-2308525075572818427758604448314340211474412484129457191340085571345497709540529691758533 : Int) * 3) * (((3465 * 2 ^ 288 : Nat) : Int) : Int) = (572099812977730753261707892161263730104552441686807156452395807740253721339935519048921147 : Int) * 3 * ((3465 * 2 ^ 288 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G025082P06AtanDown ^ 2)) * q11EdgeS001G025082P06AtanH2)) = N3.frac (572099812977730753261707892161263730104552441686807156452395807740253721339935519048921147) (((3465 * 2 ^ 288 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (572099812977730753261707892161263730104552441686807156452395807740253721339935519048921147 : Int) * ((3465 * 2 ^ 288 : Nat) : Int) = (572099812977730753261707892161263730104552441686807156452395807740253721339935519048921147 : Int) * ((3465 * 2 ^ 288 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G025082P06AtanDown ^ 2)) * q11EdgeS001G025082P06AtanH2)) = q11EdgeS001G025082P06AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G025082P06AtanDown ^ 2) 1 4 q11EdgeS001G025082P06AtanH2 q11EdgeS001G025082P06AtanH1 q11EdgeS001G025082P06AtanH2_exact hBridge33
private theorem root158SharedFracBridge_8ae2444457738231 : q11EdgeS001G025082P06AtanH0 = N3.frac (8119516608188557902290230200971817871785426754746791195985733711426466602412474809799214256975031949850197122053) (((3465 * 2 ^ 360 : Nat) : Int)) := by simp only [q11EdgeS001G025082P06AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G025082P06AtanH0_exact : hsum (-q11EdgeS001G025082P06AtanDown ^ 2) 0 6 = q11EdgeS001G025082P06AtanH0 := by
  have hBridge1 : q11EdgeS001G025082P06AtanDown = N3.frac (5637702239) (68719476736) := rfl
  have hInt2 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (5637702239 : Int) * (5637702239 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (31783686535625613121 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS001G025082P06AtanDown * q11EdgeS001G025082P06AtanDown) = N3.frac (31783686535625613121) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G025082P06AtanDown ^ 2) = (q11EdgeS001G025082P06AtanDown * q11EdgeS001G025082P06AtanDown) := pow_two q11EdgeS001G025082P06AtanDown
  have hBridge8 : (q11EdgeS001G025082P06AtanDown ^ 2) = N3.frac (31783686535625613121) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G025082P06AtanDown ^ 2)) = N3.frac (-31783686535625613121) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (31783686535625613121) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G025082P06AtanH0 = N3.frac (8119516608188557902290230200971817871785426754746791195985733711426466602412474809799214256975031949850197122053) (((3465 * 2 ^ 360 : Nat) : Int)) := root158SharedFracBridge_8ae2444457738231
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G025082P06AtanH1 = N3.frac (572099812977730753261707892161263730104552441686807156452395807740253721339935519048921147) (((3465 * 2 ^ 288 : Nat) : Int)) := root158SharedFracBridge_28afb2792e61b9f6
  have hInt20 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-31783686535625613121 : Int) * (572099812977730753261707892161263730104552441686807156452395807740253721339935519048921147 : Int) * (((3465 * 2 ^ 360 : Nat) : Int) : Int) = (-18183441122774232346820066903234928071313277220537156015029504932637669609643446802502772428191606155457569787 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * ((3465 * 2 ^ 288 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G025082P06AtanDown ^ 2)) * q11EdgeS001G025082P06AtanH1) = N3.frac (-18183441122774232346820066903234928071313277220537156015029504932637669609643446802502772428191606155457569787) (((3465 * 2 ^ 360 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 360 : Nat) : Int) + (-18183441122774232346820066903234928071313277220537156015029504932637669609643446802502772428191606155457569787 : Int) * 1) * (((3465 * 2 ^ 360 : Nat) : Int) : Int) = (8119516608188557902290230200971817871785426754746791195985733711426466602412474809799214256975031949850197122053 : Int) * 1 * ((3465 * 2 ^ 360 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G025082P06AtanDown ^ 2)) * q11EdgeS001G025082P06AtanH1)) = N3.frac (8119516608188557902290230200971817871785426754746791195985733711426466602412474809799214256975031949850197122053) (((3465 * 2 ^ 360 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8119516608188557902290230200971817871785426754746791195985733711426466602412474809799214256975031949850197122053 : Int) * ((3465 * 2 ^ 360 : Nat) : Int) = (8119516608188557902290230200971817871785426754746791195985733711426466602412474809799214256975031949850197122053 : Int) * ((3465 * 2 ^ 360 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G025082P06AtanDown ^ 2)) * q11EdgeS001G025082P06AtanH1)) = q11EdgeS001G025082P06AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G025082P06AtanDown ^ 2) 0 5 q11EdgeS001G025082P06AtanH1 q11EdgeS001G025082P06AtanH0 q11EdgeS001G025082P06AtanH1_exact hBridge33
theorem q11EdgeS001G025082P06AtanP0_exact : (q11EdgeS001G025082P06AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS001G025082P06AtanP0 := by
  have hBridge1 : q11EdgeS001G025082P06AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G025082P06AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_08111f9dee2b9599 : q11EdgeS001G025082P06AtanP1 = N3.frac (31783686535625613121) (((1 * 2 ^ 72 : Nat) : Int)) := by simp only [q11EdgeS001G025082P06AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G025082P06AtanP1_exact : (q11EdgeS001G025082P06AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS001G025082P06AtanP1 := by
  have hBridge1 : q11EdgeS001G025082P06AtanP1 = N3.frac (31783686535625613121) (((1 * 2 ^ 72 : Nat) : Int)) := root158SharedFracBridge_08111f9dee2b9599
  have hBridge2 : q11EdgeS001G025082P06AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G025082P06AtanDown = N3.frac (5637702239) (68719476736) := rfl
  have hInt4 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (5637702239 : Int) * (5637702239 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (31783686535625613121 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge8 : (q11EdgeS001G025082P06AtanDown * q11EdgeS001G025082P06AtanDown) = N3.frac (31783686535625613121) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G025082P06AtanDown ^ 2) = (q11EdgeS001G025082P06AtanDown * q11EdgeS001G025082P06AtanDown) := pow_two q11EdgeS001G025082P06AtanDown
  have hBridge10 : (q11EdgeS001G025082P06AtanDown ^ 2) = N3.frac (31783686535625613121) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (31783686535625613121 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (31783686535625613121 : Int) * 1 * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G025082P06AtanP0 * (q11EdgeS001G025082P06AtanDown ^ 2)) = N3.frac (31783686535625613121) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (31783686535625613121 : Int) * ((1 * 2 ^ 72 : Nat) : Int) = (31783686535625613121 : Int) * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G025082P06AtanP0 * (q11EdgeS001G025082P06AtanDown ^ 2)) = q11EdgeS001G025082P06AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G025082P06AtanDown ^ 2) 0 q11EdgeS001G025082P06AtanP0 q11EdgeS001G025082P06AtanP1 q11EdgeS001G025082P06AtanP0_exact hBridge19
private theorem root158SharedFracBridge_87bc3a4d9f387b27 : q11EdgeS001G025082P06AtanP2 = N3.frac (1010202729794908888885485443247167360641) (((1 * 2 ^ 144 : Nat) : Int)) := by simp only [q11EdgeS001G025082P06AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G025082P06AtanP2_exact : (q11EdgeS001G025082P06AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS001G025082P06AtanP2 := by
  have hBridge1 : q11EdgeS001G025082P06AtanP2 = N3.frac (1010202729794908888885485443247167360641) (((1 * 2 ^ 144 : Nat) : Int)) := root158SharedFracBridge_87bc3a4d9f387b27
  have hBridge2 : q11EdgeS001G025082P06AtanP1 = N3.frac (31783686535625613121) (((1 * 2 ^ 72 : Nat) : Int)) := root158SharedFracBridge_08111f9dee2b9599
  have hBridge3 : q11EdgeS001G025082P06AtanDown = N3.frac (5637702239) (68719476736) := rfl
  have hInt4 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (5637702239 : Int) * (5637702239 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (31783686535625613121 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge8 : (q11EdgeS001G025082P06AtanDown * q11EdgeS001G025082P06AtanDown) = N3.frac (31783686535625613121) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G025082P06AtanDown ^ 2) = (q11EdgeS001G025082P06AtanDown * q11EdgeS001G025082P06AtanDown) := pow_two q11EdgeS001G025082P06AtanDown
  have hBridge10 : (q11EdgeS001G025082P06AtanDown ^ 2) = N3.frac (31783686535625613121) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (31783686535625613121 : Int) * (31783686535625613121 : Int) * (((1 * 2 ^ 144 : Nat) : Int) : Int) = (1010202729794908888885485443247167360641 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G025082P06AtanP1 * (q11EdgeS001G025082P06AtanDown ^ 2)) = N3.frac (1010202729794908888885485443247167360641) (((1 * 2 ^ 144 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1010202729794908888885485443247167360641 : Int) * ((1 * 2 ^ 144 : Nat) : Int) = (1010202729794908888885485443247167360641 : Int) * ((1 * 2 ^ 144 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G025082P06AtanP1 * (q11EdgeS001G025082P06AtanDown ^ 2)) = q11EdgeS001G025082P06AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G025082P06AtanDown ^ 2) 1 q11EdgeS001G025082P06AtanP1 q11EdgeS001G025082P06AtanP2 q11EdgeS001G025082P06AtanP1_exact hBridge19
private theorem root158SharedFracBridge_e314c3db62a8a28c : q11EdgeS001G025082P06AtanP3 = N3.frac (32107966901234685045851127479359790677046769415834948570561) (((1 * 2 ^ 216 : Nat) : Int)) := by simp only [q11EdgeS001G025082P06AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G025082P06AtanP3_exact : (q11EdgeS001G025082P06AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS001G025082P06AtanP3 := by
  have hBridge1 : q11EdgeS001G025082P06AtanP3 = N3.frac (32107966901234685045851127479359790677046769415834948570561) (((1 * 2 ^ 216 : Nat) : Int)) := root158SharedFracBridge_e314c3db62a8a28c
  have hBridge2 : q11EdgeS001G025082P06AtanP2 = N3.frac (1010202729794908888885485443247167360641) (((1 * 2 ^ 144 : Nat) : Int)) := root158SharedFracBridge_87bc3a4d9f387b27
  have hBridge3 : q11EdgeS001G025082P06AtanDown = N3.frac (5637702239) (68719476736) := rfl
  have hInt4 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (5637702239 : Int) * (5637702239 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (31783686535625613121 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge8 : (q11EdgeS001G025082P06AtanDown * q11EdgeS001G025082P06AtanDown) = N3.frac (31783686535625613121) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G025082P06AtanDown ^ 2) = (q11EdgeS001G025082P06AtanDown * q11EdgeS001G025082P06AtanDown) := pow_two q11EdgeS001G025082P06AtanDown
  have hBridge10 : (q11EdgeS001G025082P06AtanDown ^ 2) = N3.frac (31783686535625613121) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1010202729794908888885485443247167360641 : Int) * (31783686535625613121 : Int) * (((1 * 2 ^ 216 : Nat) : Int) : Int) = (32107966901234685045851127479359790677046769415834948570561 : Int) * ((1 * 2 ^ 144 : Nat) : Int) * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G025082P06AtanP2 * (q11EdgeS001G025082P06AtanDown ^ 2)) = N3.frac (32107966901234685045851127479359790677046769415834948570561) (((1 * 2 ^ 216 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (32107966901234685045851127479359790677046769415834948570561 : Int) * ((1 * 2 ^ 216 : Nat) : Int) = (32107966901234685045851127479359790677046769415834948570561 : Int) * ((1 * 2 ^ 216 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G025082P06AtanP2 * (q11EdgeS001G025082P06AtanDown ^ 2)) = q11EdgeS001G025082P06AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G025082P06AtanDown ^ 2) 2 q11EdgeS001G025082P06AtanP2 q11EdgeS001G025082P06AtanP3 q11EdgeS001G025082P06AtanP2_exact hBridge19
private theorem root158SharedFracBridge_4089a9888f279de9 : q11EdgeS001G025082P06AtanP4 = N3.frac (1020509555285085699348830468145283221326201080374697003141765002092238155930881) (((1 * 2 ^ 288 : Nat) : Int)) := by simp only [q11EdgeS001G025082P06AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G025082P06AtanP4_exact : (q11EdgeS001G025082P06AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS001G025082P06AtanP4 := by
  have hBridge1 : q11EdgeS001G025082P06AtanP4 = N3.frac (1020509555285085699348830468145283221326201080374697003141765002092238155930881) (((1 * 2 ^ 288 : Nat) : Int)) := root158SharedFracBridge_4089a9888f279de9
  have hBridge2 : q11EdgeS001G025082P06AtanP3 = N3.frac (32107966901234685045851127479359790677046769415834948570561) (((1 * 2 ^ 216 : Nat) : Int)) := root158SharedFracBridge_e314c3db62a8a28c
  have hBridge3 : q11EdgeS001G025082P06AtanDown = N3.frac (5637702239) (68719476736) := rfl
  have hInt4 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (5637702239 : Int) * (5637702239 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (31783686535625613121 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge8 : (q11EdgeS001G025082P06AtanDown * q11EdgeS001G025082P06AtanDown) = N3.frac (31783686535625613121) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G025082P06AtanDown ^ 2) = (q11EdgeS001G025082P06AtanDown * q11EdgeS001G025082P06AtanDown) := pow_two q11EdgeS001G025082P06AtanDown
  have hBridge10 : (q11EdgeS001G025082P06AtanDown ^ 2) = N3.frac (31783686535625613121) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (32107966901234685045851127479359790677046769415834948570561 : Int) * (31783686535625613121 : Int) * (((1 * 2 ^ 288 : Nat) : Int) : Int) = (1020509555285085699348830468145283221326201080374697003141765002092238155930881 : Int) * ((1 * 2 ^ 216 : Nat) : Int) * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G025082P06AtanP3 * (q11EdgeS001G025082P06AtanDown ^ 2)) = N3.frac (1020509555285085699348830468145283221326201080374697003141765002092238155930881) (((1 * 2 ^ 288 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1020509555285085699348830468145283221326201080374697003141765002092238155930881 : Int) * ((1 * 2 ^ 288 : Nat) : Int) = (1020509555285085699348830468145283221326201080374697003141765002092238155930881 : Int) * ((1 * 2 ^ 288 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G025082P06AtanP3 * (q11EdgeS001G025082P06AtanDown ^ 2)) = q11EdgeS001G025082P06AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G025082P06AtanDown ^ 2) 3 q11EdgeS001G025082P06AtanP3 q11EdgeS001G025082P06AtanP4 q11EdgeS001G025082P06AtanP3_exact hBridge19
private theorem root158SharedFracBridge_fb42631b45f1f98f : q11EdgeS001G025082P06AtanP5 = N3.frac (32435555811791860596606705727509074242303263838530528310428555034698183113081069472994538122689601) (((1 * 2 ^ 360 : Nat) : Int)) := by simp only [q11EdgeS001G025082P06AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G025082P06AtanP5_exact : (q11EdgeS001G025082P06AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS001G025082P06AtanP5 := by
  have hBridge1 : q11EdgeS001G025082P06AtanP5 = N3.frac (32435555811791860596606705727509074242303263838530528310428555034698183113081069472994538122689601) (((1 * 2 ^ 360 : Nat) : Int)) := root158SharedFracBridge_fb42631b45f1f98f
  have hBridge2 : q11EdgeS001G025082P06AtanP4 = N3.frac (1020509555285085699348830468145283221326201080374697003141765002092238155930881) (((1 * 2 ^ 288 : Nat) : Int)) := root158SharedFracBridge_4089a9888f279de9
  have hBridge3 : q11EdgeS001G025082P06AtanDown = N3.frac (5637702239) (68719476736) := rfl
  have hInt4 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (5637702239 : Int) * (5637702239 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (31783686535625613121 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge8 : (q11EdgeS001G025082P06AtanDown * q11EdgeS001G025082P06AtanDown) = N3.frac (31783686535625613121) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G025082P06AtanDown ^ 2) = (q11EdgeS001G025082P06AtanDown * q11EdgeS001G025082P06AtanDown) := pow_two q11EdgeS001G025082P06AtanDown
  have hBridge10 : (q11EdgeS001G025082P06AtanDown ^ 2) = N3.frac (31783686535625613121) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1020509555285085699348830468145283221326201080374697003141765002092238155930881 : Int) * (31783686535625613121 : Int) * (((1 * 2 ^ 360 : Nat) : Int) : Int) = (32435555811791860596606705727509074242303263838530528310428555034698183113081069472994538122689601 : Int) * ((1 * 2 ^ 288 : Nat) : Int) * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G025082P06AtanP4 * (q11EdgeS001G025082P06AtanDown ^ 2)) = N3.frac (32435555811791860596606705727509074242303263838530528310428555034698183113081069472994538122689601) (((1 * 2 ^ 360 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (32435555811791860596606705727509074242303263838530528310428555034698183113081069472994538122689601 : Int) * ((1 * 2 ^ 360 : Nat) : Int) = (32435555811791860596606705727509074242303263838530528310428555034698183113081069472994538122689601 : Int) * ((1 * 2 ^ 360 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G025082P06AtanP4 * (q11EdgeS001G025082P06AtanDown ^ 2)) = q11EdgeS001G025082P06AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G025082P06AtanDown ^ 2) 4 q11EdgeS001G025082P06AtanP4 q11EdgeS001G025082P06AtanP5 q11EdgeS001G025082P06AtanP4_exact hBridge19
private theorem root158SharedFracBridge_c3ead171ce7a77bb : q11EdgeS001G025082P06AtanP6 = N3.frac (1030921538530782063169750414032377585265125101743803221965113888605909165562976963802620191257691587499111857195854721) (((1 * 2 ^ 432 : Nat) : Int)) := by simp only [q11EdgeS001G025082P06AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G025082P06AtanP6_exact : (q11EdgeS001G025082P06AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS001G025082P06AtanP6 := by
  have hBridge1 : q11EdgeS001G025082P06AtanP6 = N3.frac (1030921538530782063169750414032377585265125101743803221965113888605909165562976963802620191257691587499111857195854721) (((1 * 2 ^ 432 : Nat) : Int)) := root158SharedFracBridge_c3ead171ce7a77bb
  have hBridge2 : q11EdgeS001G025082P06AtanP5 = N3.frac (32435555811791860596606705727509074242303263838530528310428555034698183113081069472994538122689601) (((1 * 2 ^ 360 : Nat) : Int)) := root158SharedFracBridge_fb42631b45f1f98f
  have hBridge3 : q11EdgeS001G025082P06AtanDown = N3.frac (5637702239) (68719476736) := rfl
  have hInt4 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (5637702239 : Int) * (5637702239 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (31783686535625613121 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge8 : (q11EdgeS001G025082P06AtanDown * q11EdgeS001G025082P06AtanDown) = N3.frac (31783686535625613121) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G025082P06AtanDown ^ 2) = (q11EdgeS001G025082P06AtanDown * q11EdgeS001G025082P06AtanDown) := pow_two q11EdgeS001G025082P06AtanDown
  have hBridge10 : (q11EdgeS001G025082P06AtanDown ^ 2) = N3.frac (31783686535625613121) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 432 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 432 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (32435555811791860596606705727509074242303263838530528310428555034698183113081069472994538122689601 : Int) * (31783686535625613121 : Int) * (((1 * 2 ^ 432 : Nat) : Int) : Int) = (1030921538530782063169750414032377585265125101743803221965113888605909165562976963802620191257691587499111857195854721 : Int) * ((1 * 2 ^ 360 : Nat) : Int) * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G025082P06AtanP5 * (q11EdgeS001G025082P06AtanDown ^ 2)) = N3.frac (1030921538530782063169750414032377585265125101743803221965113888605909165562976963802620191257691587499111857195854721) (((1 * 2 ^ 432 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 432 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 432 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 432 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 432 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1030921538530782063169750414032377585265125101743803221965113888605909165562976963802620191257691587499111857195854721 : Int) * ((1 * 2 ^ 432 : Nat) : Int) = (1030921538530782063169750414032377585265125101743803221965113888605909165562976963802620191257691587499111857195854721 : Int) * ((1 * 2 ^ 432 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G025082P06AtanP5 * (q11EdgeS001G025082P06AtanDown ^ 2)) = q11EdgeS001G025082P06AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G025082P06AtanDown ^ 2) 5 q11EdgeS001G025082P06AtanP5 q11EdgeS001G025082P06AtanP6 q11EdgeS001G025082P06AtanP5_exact hBridge19
def q11EdgeS001G025082P06AtanSeries : QI := ⟨((216168294798757446270967508721819932132527346750431632044222407829533861966759235535826160878718144686488027585769501273020264142226710063815437 : Rat) / (3465 * 2 ^ 468)), ((216168294801162369651857775180208126901812800106923248143975892235132668179335059464304390410621572107689415284980634823883412594990109382862067 : Rat) / (3465 * 2 ^ 468))⟩
def q11EdgeS001G025082P06AtanShifted : QI := ⟨((216168294798757446270967508721819932132527346750431632044222407829533861966759235535826160878718144686488027585769501273020264142226710063815437 : Rat) / (3465 * 2 ^ 468)), ((216168294801162369651857775180208126901812800106923248143975892235132668179335059464304390410621572107689415284980634823883412594990109382862067 : Rat) / (3465 * 2 ^ 468))⟩
def q11EdgeS001G025082P06AtanPositive : QI := ⟨((74997807946436807546511848927084853315379103875692942751423482812921996082023034303762838678577736673089183950003491369045884687579340501936541801032902102809 : Rat) / (66089630126953125 * 2 ^ 468)), ((74997807946482677819989297194238236600110310308396621553971853765393171012409956947918666930722494694947822043118991550142860647622586676877747372711572549863 : Rat) / (66089630126953125 * 2 ^ 468))⟩
def q11EdgeS001G025082P06AtanValue : QI := ⟨((1637107146717 : Rat) / 1099511627776), ((1637107146719 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_a746f7d52e8ceb74 : q11EdgeS001G025082P06AtanSeries.lo = N3.frac (216168294798757446270967508721819932132527346750431632044222407829533861966759235535826160878718144686488027585769501273020264142226710063815437) (((3465 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS001G025082P06AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_0d02f3736eefd04c : q11EdgeS001G025082P06AtanSeries.hi = N3.frac (216168294801162369651857775180208126901812800106923248143975892235132668179335059464304390410621572107689415284980634823883412594990109382862067) (((3465 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS001G025082P06AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G025082P06AtanSeries_exact : atser q11EdgeS001G025082P06AtanRatio = q11EdgeS001G025082P06AtanSeries := by
  refine q11Atser082_exact q11EdgeS001G025082P06AtanRatio q11EdgeS001G025082P06AtanDown q11EdgeS001G025082P06AtanUp q11EdgeS001G025082P06AtanH0 q11EdgeS001G025082P06AtanP6 q11EdgeS001G025082P06AtanSeries
    q11EdgeS001G025082P06AtanDown_exact q11EdgeS001G025082P06AtanUp_exact q11EdgeS001G025082P06AtanH0_exact q11EdgeS001G025082P06AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G025082P06AtanDown = N3.frac (5637702239) (68719476736) := rfl
  have hBridge5 : q11EdgeS001G025082P06AtanUp = N3.frac (90203235825) (1099511627776) := rfl
  have hBridge6 : q11EdgeS001G025082P06AtanH0 = N3.frac (8119516608188557902290230200971817871785426754746791195985733711426466602412474809799214256975031949850197122053) (((3465 * 2 ^ 360 : Nat) : Int)) := root158SharedFracBridge_8ae2444457738231
  have hBridge7 : q11EdgeS001G025082P06AtanP6 = N3.frac (1030921538530782063169750414032377585265125101743803221965113888605909165562976963802620191257691587499111857195854721) (((1 * 2 ^ 432 : Nat) : Int)) := root158SharedFracBridge_c3ead171ce7a77bb
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (68719476736 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 68719476735 rfl
  have hInt10 : (0 : Int) * 68719476736 ≤ (5637702239 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5637702239 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS001G025082P06AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 396 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 396 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (5637702239 : Int) * (8119516608188557902290230200971817871785426754746791195985733711426466602412474809799214256975031949850197122053 : Int) * (((3465 * 2 ^ 396 : Nat) : Int) : Int) = (45775416961582318619922774031844237591664915342806488603674258756966770648279532036736129356988858990766992029589554376667 : Int) * 68719476736 * ((3465 * 2 ^ 360 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS001G025082P06AtanDown * q11EdgeS001G025082P06AtanH0) = N3.frac (45775416961582318619922774031844237591664915342806488603674258756966770648279532036736129356988858990766992029589554376667) (((3465 * 2 ^ 396 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 432 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 432 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (5637702239 : Int) * (1030921538530782063169750414032377585265125101743803221965113888605909165562976963802620191257691587499111857195854721 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (5812028666008314807953141346261512130942609194716142228848136549683530691325016924335453806320096088815207327824518422100420319 : Int) * 68719476736 * ((1 * 2 ^ 432 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS001G025082P06AtanDown * q11EdgeS001G025082P06AtanP6) = N3.frac (5812028666008314807953141346261512130942609194716142228848136549683530691325016924335453806320096088815207327824518422100420319) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (5812028666008314807953141346261512130942609194716142228848136549683530691325016924335453806320096088815207327824518422100420319 : Int) * 1 * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (447079128154485754457933949712424010072508399593549402219087426898733130101924378795034908178468929908862102140347570930801563 : Int) * ((1 * 2 ^ 468 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS001G025082P06AtanDown * q11EdgeS001G025082P06AtanP6) / (13 : Rat)) = N3.frac (447079128154485754457933949712424010072508399593549402219087426898733130101924378795034908178468929908862102140347570930801563) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 396 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 396 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt31 : (((3465 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : ((45775416961582318619922774031844237591664915342806488603674258756966770648279532036736129356988858990766992029589554376667 : Int) * ((1 * 2 ^ 468 : Nat) : Int) - (447079128154485754457933949712424010072508399593549402219087426898733130101924378795034908178468929908862102140347570930801563 : Int) * ((3465 * 2 ^ 396 : Nat) : Int)) * (((3465 * 2 ^ 468 : Nat) : Int) : Int) = (216168294798757446270967508721819932132527346750431632044222407829533861966759235535826160878718144686488027585769501273020264142226710063815437 : Int) * ((3465 * 2 ^ 396 : Nat) : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS001G025082P06AtanDown * q11EdgeS001G025082P06AtanH0) - ((q11EdgeS001G025082P06AtanDown * q11EdgeS001G025082P06AtanP6) / (13 : Rat))) = N3.frac (216168294798757446270967508721819932132527346750431632044222407829533861966759235535826160878718144686488027585769501273020264142226710063815437) (((3465 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 396 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 396 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt36 : (((3465 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt37 : ((45775416961582318619922774031844237591664915342806488603674258756966770648279532036736129356988858990766992029589554376667 : Int) * ((1 * 2 ^ 468 : Nat) : Int) + (447079128154485754457933949712424010072508399593549402219087426898733130101924378795034908178468929908862102140347570930801563 : Int) * ((3465 * 2 ^ 396 : Nat) : Int)) * (((3465 * 2 ^ 468 : Nat) : Int) : Int) = (216168294798760544529325619308098325614798853848821434527431591126891240242627643756417767214663194278401704375453769687388096750893260518647027 : Int) * ((3465 * 2 ^ 396 : Nat) : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS001G025082P06AtanDown * q11EdgeS001G025082P06AtanH0) + ((q11EdgeS001G025082P06AtanDown * q11EdgeS001G025082P06AtanP6) / (13 : Rat))) = N3.frac (216168294798760544529325619308098325614798853848821434527431591126891240242627643756417767214663194278401704375453769687388096750893260518647027) (((3465 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((90203235825 : Int) * 68719476736 - (5637702239 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 68719476736 := rfl
  have hBridge43 : (q11EdgeS001G025082P06AtanUp - q11EdgeS001G025082P06AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((3465 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((3465 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt47 : ((216168294798760544529325619308098325614798853848821434527431591126891240242627643756417767214663194278401704375453769687388096750893260518647027 : Int) * 1099511627776 + (1 : Int) * ((3465 * 2 ^ 468 : Nat) : Int)) * (((3465 * 2 ^ 468 : Nat) : Int) : Int) = (216168294801162369651857775180208126901812800106923248143975892235132668179335059464304390410621572107689415284980634823883412594990109382862067 : Int) * ((3465 * 2 ^ 468 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS001G025082P06AtanDown * q11EdgeS001G025082P06AtanH0) + ((q11EdgeS001G025082P06AtanDown * q11EdgeS001G025082P06AtanP6) / (13 : Rat))) + (q11EdgeS001G025082P06AtanUp - q11EdgeS001G025082P06AtanDown)) = N3.frac (216168294801162369651857775180208126901812800106923248143975892235132668179335059464304390410621572107689415284980634823883412594990109382862067) (((3465 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS001G025082P06AtanSeries.lo = N3.frac (216168294798757446270967508721819932132527346750431632044222407829533861966759235535826160878718144686488027585769501273020264142226710063815437) (((3465 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_a746f7d52e8ceb74
  have hBridge52 : q11EdgeS001G025082P06AtanSeries.hi = N3.frac (216168294801162369651857775180208126901812800106923248143975892235132668179335059464304390410621572107689415284980634823883412594990109382862067) (((3465 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_0d02f3736eefd04c
  have hInt53 : (((3465 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt54 : (((3465 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt55 : (216168294798757446270967508721819932132527346750431632044222407829533861966759235535826160878718144686488027585769501273020264142226710063815437 : Int) * ((3465 * 2 ^ 468 : Nat) : Int) = (216168294798757446270967508721819932132527346750431632044222407829533861966759235535826160878718144686488027585769501273020264142226710063815437 : Int) * ((3465 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS001G025082P06AtanDown * q11EdgeS001G025082P06AtanH0) - ((q11EdgeS001G025082P06AtanDown * q11EdgeS001G025082P06AtanP6) / (13 : Rat))) = q11EdgeS001G025082P06AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((3465 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt58 : (((3465 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt59 : (216168294801162369651857775180208126901812800106923248143975892235132668179335059464304390410621572107689415284980634823883412594990109382862067 : Int) * ((3465 * 2 ^ 468 : Nat) : Int) = (216168294801162369651857775180208126901812800106923248143975892235132668179335059464304390410621572107689415284980634823883412594990109382862067 : Int) * ((3465 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS001G025082P06AtanDown * q11EdgeS001G025082P06AtanH0) + ((q11EdgeS001G025082P06AtanDown * q11EdgeS001G025082P06AtanP6) / (13 : Rat))) + (q11EdgeS001G025082P06AtanUp - q11EdgeS001G025082P06AtanDown)) = q11EdgeS001G025082P06AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_06c085722c9d6fd2 : q11EdgeS001G025082P06AtanShifted.lo = N3.frac (216168294798757446270967508721819932132527346750431632044222407829533861966759235535826160878718144686488027585769501273020264142226710063815437) (((3465 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS001G025082P06AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_dcb75a14eb3eb13a : q11EdgeS001G025082P06AtanShifted.hi = N3.frac (216168294801162369651857775180208126901812800106923248143975892235132668179335059464304390410621572107689415284980634823883412594990109382862067) (((3465 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS001G025082P06AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G025082P06AtanShifted_exact : atanS q11EdgeS001G025082P06AtanReduced = q11EdgeS001G025082P06AtanShifted := by
  refine q11AtanS082_exact q11EdgeS001G025082P06AtanReduced q11EdgeS001G025082P06AtanRatio q11EdgeS001G025082P06AtanIndex q11EdgeS001G025082P06AtanSeries q11EdgeS001G025082P06AtanShifted
    q11EdgeS001G025082P06AtanIndex_exact q11EdgeS001G025082P06AtanRatio_exact q11EdgeS001G025082P06AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G025082P06AtanSeries.lo = N3.frac (216168294798757446270967508721819932132527346750431632044222407829533861966759235535826160878718144686488027585769501273020264142226710063815437) (((3465 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_a746f7d52e8ceb74
  have hBridge5 : q11EdgeS001G025082P06AtanSeries.hi = N3.frac (216168294801162369651857775180208126901812800106923248143975892235132668179335059464304390410621572107689415284980634823883412594990109382862067) (((3465 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_0d02f3736eefd04c
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((3465 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt8 : (((3465 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt9 : ((0 : Int) * ((3465 * 2 ^ 468 : Nat) : Int) + (216168294798757446270967508721819932132527346750431632044222407829533861966759235535826160878718144686488027585769501273020264142226710063815437 : Int) * 1) * (((3465 * 2 ^ 468 : Nat) : Int) : Int) = (216168294798757446270967508721819932132527346750431632044222407829533861966759235535826160878718144686488027585769501273020264142226710063815437 : Int) * 1 * ((3465 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS001G025082P06AtanSeries.lo) = N3.frac (216168294798757446270967508721819932132527346750431632044222407829533861966759235535826160878718144686488027585769501273020264142226710063815437) (((3465 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((3465 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt13 : (((3465 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : ((0 : Int) * ((3465 * 2 ^ 468 : Nat) : Int) + (216168294801162369651857775180208126901812800106923248143975892235132668179335059464304390410621572107689415284980634823883412594990109382862067 : Int) * 1) * (((3465 * 2 ^ 468 : Nat) : Int) : Int) = (216168294801162369651857775180208126901812800106923248143975892235132668179335059464304390410621572107689415284980634823883412594990109382862067 : Int) * 1 * ((3465 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS001G025082P06AtanSeries.hi) = N3.frac (216168294801162369651857775180208126901812800106923248143975892235132668179335059464304390410621572107689415284980634823883412594990109382862067) (((3465 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS001G025082P06AtanShifted.lo = N3.frac (216168294798757446270967508721819932132527346750431632044222407829533861966759235535826160878718144686488027585769501273020264142226710063815437) (((3465 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_06c085722c9d6fd2
  have hBridge17 : q11EdgeS001G025082P06AtanShifted.hi = N3.frac (216168294801162369651857775180208126901812800106923248143975892235132668179335059464304390410621572107689415284980634823883412594990109382862067) (((3465 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_dcb75a14eb3eb13a
  have hInt18 : (((3465 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt19 : (((3465 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt20 : (216168294798757446270967508721819932132527346750431632044222407829533861966759235535826160878718144686488027585769501273020264142226710063815437 : Int) * ((3465 * 2 ^ 468 : Nat) : Int) = (216168294798757446270967508721819932132527346750431632044222407829533861966759235535826160878718144686488027585769501273020264142226710063815437 : Int) * ((3465 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS001G025082P06AtanSeries.lo) = q11EdgeS001G025082P06AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((3465 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (((3465 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt24 : (216168294801162369651857775180208126901812800106923248143975892235132668179335059464304390410621572107689415284980634823883412594990109382862067 : Int) * ((3465 * 2 ^ 468 : Nat) : Int) = (216168294801162369651857775180208126901812800106923248143975892235132668179335059464304390410621572107689415284980634823883412594990109382862067 : Int) * ((3465 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS001G025082P06AtanSeries.hi) = q11EdgeS001G025082P06AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS001G025082P06AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_dd6dda4003b19842 : q11EdgeS001G025082P06AtanPositive.lo = N3.frac (74997807946436807546511848927084853315379103875692942751423482812921996082023034303762838678577736673089183950003491369045884687579340501936541801032902102809) (((66089630126953125 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS001G025082P06AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_2bb57f94f16fe46b : q11EdgeS001G025082P06AtanPositive.hi = N3.frac (74997807946482677819989297194238236600110310308396621553971853765393171012409956947918666930722494694947822043118991550142860647622586676877747372711572549863) (((66089630126953125 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS001G025082P06AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G025082P06AtanPositive_exact : atanP q11EdgeS001G025082P06AtanMagnitude = q11EdgeS001G025082P06AtanPositive := by
  refine q11AtanP082_exact q11EdgeS001G025082P06AtanMagnitude q11EdgeS001G025082P06AtanReduced q11EdgeS001G025082P06AtanShifted q11EdgeS001G025082P06AtanPositive
    q11EdgeS001G025082P06AtanReduced_exact q11EdgeS001G025082P06AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G025082P06AtanMagnitude = N3.frac (1754365229545089526329) (143927009525000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (143927009525000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 143927009524999999999 rfl
  have hInt7 : (1 : Int) * 143927009525000000000 < (1754365229545089526329 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1610438220020089526328 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS001G025082P06AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS001G025082P06AtanShifted.lo = N3.frac (216168294798757446270967508721819932132527346750431632044222407829533861966759235535826160878718144686488027585769501273020264142226710063815437) (((3465 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_06c085722c9d6fd2
  have hBridge24 : q11EdgeS001G025082P06AtanShifted.hi = N3.frac (216168294801162369651857775180208126901812800106923248143975892235132668179335059464304390410621572107689415284980634823883412594990109382862067) (((3465 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_dcb75a14eb3eb13a
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((3465 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (((66089630126953125 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 66089630126953125 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt33 : ((157079632679489661923 : Int) * ((3465 * 2 ^ 468 : Nat) : Int) - (216168294801162369651857775180208126901812800106923248143975892235132668179335059464304390410621572107689415284980634823883412594990109382862067 : Int) * 100000000000000000000) * (((66089630126953125 * 2 ^ 468 : Nat) : Int) : Int) = (74997807946436807546511848927084853315379103875692942751423482812921996082023034303762838678577736673089183950003491369045884687579340501936541801032902102809 : Int) * 100000000000000000000 * ((3465 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G025082P06AtanShifted.hi) = N3.frac (74997807946436807546511848927084853315379103875692942751423482812921996082023034303762838678577736673089183950003491369045884687579340501936541801032902102809) (((66089630126953125 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((3465 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt42 : (((66089630126953125 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 66089630126953125 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt43 : ((314159265358979323847 : Int) * ((3465 * 2 ^ 468 : Nat) : Int) - (216168294798757446270967508721819932132527346750431632044222407829533861966759235535826160878718144686488027585769501273020264142226710063815437 : Int) * 200000000000000000000) * (((66089630126953125 * 2 ^ 468 : Nat) : Int) : Int) = (74997807946482677819989297194238236600110310308396621553971853765393171012409956947918666930722494694947822043118991550142860647622586676877747372711572549863 : Int) * 200000000000000000000 * ((3465 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G025082P06AtanShifted.lo) = N3.frac (74997807946482677819989297194238236600110310308396621553971853765393171012409956947918666930722494694947822043118991550142860647622586676877747372711572549863) (((66089630126953125 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS001G025082P06AtanPositive.lo = N3.frac (74997807946436807546511848927084853315379103875692942751423482812921996082023034303762838678577736673089183950003491369045884687579340501936541801032902102809) (((66089630126953125 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_dd6dda4003b19842
  have hBridge46 : q11EdgeS001G025082P06AtanPositive.hi = N3.frac (74997807946482677819989297194238236600110310308396621553971853765393171012409956947918666930722494694947822043118991550142860647622586676877747372711572549863) (((66089630126953125 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_2bb57f94f16fe46b
  have hInt47 : (((66089630126953125 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 66089630126953125 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt48 : (((66089630126953125 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 66089630126953125 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt49 : (74997807946436807546511848927084853315379103875692942751423482812921996082023034303762838678577736673089183950003491369045884687579340501936541801032902102809 : Int) * ((66089630126953125 * 2 ^ 468 : Nat) : Int) = (74997807946436807546511848927084853315379103875692942751423482812921996082023034303762838678577736673089183950003491369045884687579340501936541801032902102809 : Int) * ((66089630126953125 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G025082P06AtanShifted.hi) = q11EdgeS001G025082P06AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((66089630126953125 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 66089630126953125 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt52 : (((66089630126953125 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 66089630126953125 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt53 : (74997807946482677819989297194238236600110310308396621553971853765393171012409956947918666930722494694947822043118991550142860647622586676877747372711572549863 : Int) * ((66089630126953125 * 2 ^ 468 : Nat) : Int) = (74997807946482677819989297194238236600110310308396621553971853765393171012409956947918666930722494694947822043118991550142860647622586676877747372711572549863 : Int) * ((66089630126953125 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G025082P06AtanShifted.lo) = q11EdgeS001G025082P06AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS001G025082P06AtanValue_exact : atanI q11EdgeS001G025082P06AtanArgument = q11EdgeS001G025082P06AtanValue := by
  refine q11AtanI082_exact q11EdgeS001G025082P06AtanArgument q11EdgeS001G025082P06AtanMagnitude q11EdgeS001G025082P06AtanPositive q11EdgeS001G025082P06AtanValue
    q11EdgeS001G025082P06AtanMagnitude_exact q11EdgeS001G025082P06AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G025082P06AtanArgument = N3.frac (1754365229545089526329) (143927009525000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (143927009525000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 143927009524999999999 rfl
  have hInt7 : (0 : Int) * 143927009525000000000 ≤ (1754365229545089526329 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1754365229545089526329 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS001G025082P06AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G025082P06AtanPositive.lo = N3.frac (74997807946436807546511848927084853315379103875692942751423482812921996082023034303762838678577736673089183950003491369045884687579340501936541801032902102809) (((66089630126953125 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_dd6dda4003b19842
  have hBridge10 : q11EdgeS001G025082P06AtanPositive.hi = N3.frac (74997807946482677819989297194238236600110310308396621553971853765393171012409956947918666930722494694947822043118991550142860647622586676877747372711572549863) (((66089630126953125 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_2bb57f94f16fe46b
  have hInt11 : 0 < ((66089630126953125 * 2 ^ 468) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 66089630126953125 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt12 : (1637107146717 : Int) * ((66089630126953125 * 2 ^ 468 : Nat) : Int) ≤ (74997807946436807546511848927084853315379103875692942751423482812921996082023034303762838678577736673089183950003491369045884687579340501936541801032902102809 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 6700183001484621042740917203821438207800093930819318768466940230113562462123398044160715247931179137683297912870188137440649987371990316352909192776892022784 rfl
  have hInt13 : (74997807946436807546511848927084853315379103875692942751423482812921996082023034303762838678577736673089183950003491369045884687579340501936541801032902102809 : Int) * 1099511627776 < ((1637107146717 : Int)+1) * ((66089630126953125 * 2 ^ 468 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 43669740592200936472327222682817276022907252364811822809040330573104740204135078042344324566532635955677544834444057993353297905491005344447090807223107977215 rfl
  have hBridge14 : (rdn q11EdgeS001G025082P06AtanPositive.lo) = N3.frac (1637107146717) 1099511627776 := root129_rdn_cert (1637107146717 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((66089630126953125 * 2 ^ 468) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 66089630126953125 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt16 : ((1637107146719 : Int)-1) * ((66089630126953125 * 2 ^ 468 : Nat) : Int) < (74997807946482677819989297194238236600110310308396621553971853765393171012409956947918666930722494694947822043118991550142860647622586676877747372711572549863 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 6765158465518487772319746577621195423396828488614020119616746855864061775033656870827531232892322772226718459914765144936639259199593867808497252586055794687 rfl
  have hInt17 : (74997807946482677819989297194238236600110310308396621553971853765393171012409956947918666930722494694947822043118991550142860647622586676877747372711572549863 : Int) * 1099511627776 ≤ (1637107146719 : Int) * ((66089630126953125 * 2 ^ 468 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 43604765128167069742748393309017518807310517807017121457890523947354240891224819215677508581571492321134124287399480985857308633663401792991502747413944205312 rfl
  have hBridge18 : (rup q11EdgeS001G025082P06AtanPositive.hi) = N3.frac (1637107146719) 1099511627776 := root129_rup_cert (1637107146719 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS001G025082P06AtanValue.lo = N3.frac (1637107146717) (1099511627776) := rfl
  have hBridge20 : q11EdgeS001G025082P06AtanValue.hi = N3.frac (1637107146719) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1637107146717 : Int) * 1099511627776 = (1637107146717 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS001G025082P06AtanPositive.lo) = q11EdgeS001G025082P06AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1637107146719 : Int) * 1099511627776 = (1637107146719 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS001G025082P06AtanPositive.hi) = q11EdgeS001G025082P06AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS001G025082P06 : EV := ⟨⟨((-828210056873 : Rat) / 1099511627776), ((-414105028435 : Rat) / 549755813888)⟩, ⟨((23350369401 : Rat) / 68719476736), ((373605910417 : Rat) / 1099511627776)⟩, ⟨((1637107146717 : Rat) / 1099511627776), ((1637107146719 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS001G025082P06AtU_exact : edge q11EdgeS001G025082P06U q11EdgeS001G025082Y = q11EdgeS001G025082P06 := by
  refine q11Edge082_exact q11EdgeS001G025082P06U q11EdgeS001G025082Y q11EdgeS001G025082P06LogArgument q11EdgeS001G025082P06AtanArgument q11EdgeS001G025082P06LogValue q11EdgeS001G025082P06AtanValue q11EdgeS001G025082P06
    q11EdgeS001G025082P06LogArgument_exact q11EdgeS001G025082P06AtanArgument_exact q11EdgeS001G025082P06LogValue_exact q11EdgeS001G025082P06AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G025082P06U = N3.frac (1754365229545089526329) (1253160120374639605000) := rfl
  have hBridge5 : q11EdgeS001G025082Y = N3.frac (28785401905000000) (250632024074927921) := rfl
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
  have hInt17 : 0 < (1253160120374639605000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1253160120374639604999 rfl
  have hInt18 : (0 : Int) * 1253160120374639605000 ≤ (1754365229545089526329 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1754365229545089526329 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS001G025082P06U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (250632024074927921 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 250632024074927920 rfl
  have hInt22 : (0 : Int) * 250632024074927921 ≤ (28785401905000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 28785401905000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS001G025082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS001G025082P06LogValue.lo = N3.frac (23350369401) (34359738368) := rfl
  have hBridge25 : q11EdgeS001G025082P06LogValue.hi = N3.frac (373605910417) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (23350369401 : Int) * (68719476736 : Int) = (23350369401 : Int) * 2 * 34359738368 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G025082P06LogValue.lo) = N3.frac (23350369401) (68719476736) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (373605910417 : Int) * (1099511627776 : Int) = (373605910417 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G025082P06LogValue.hi) = N3.frac (373605910417) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS001G025082P06AtanValue.lo = N3.frac (1637107146717) (1099511627776) := rfl
  have hBridge37 : q11EdgeS001G025082P06AtanValue.hi = N3.frac (1637107146719) (1099511627776) := rfl
  have hInt38 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((23350369401 : Int) * 1 - (1 : Int) * 68719476736) * (68719476736 : Int) = (-45369107335 : Int) * 68719476736 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G025082P06LogValue.lo) - (1 : Rat)) = N3.frac (-45369107335) (68719476736) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (1253160120374639605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (17223301547713601188036345856000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (1754365229545089526329 : Int) * (-45369107335 : Int) * (17223301547713601188036345856000 : Int) = (-15918796880804615988440941904643 : Int) * 1253160120374639605000 * 68719476736 := rfl
  have hBridge47 : (q11EdgeS001G025082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G025082P06LogValue.lo) - (1 : Rat))) = N3.frac (-15918796880804615988440941904643) (17223301547713601188036345856000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (250632024074927921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (4305825386928400297009086464 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (28785401905000000 : Int) * (1637107146717 : Int) * (4305825386928400297009086464 : Int) = (736324799684322598373203125 : Int) * 250632024074927921 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS001G025082Y * q11EdgeS001G025082P06AtanValue.lo) = N3.frac (736324799684322598373203125) (4305825386928400297009086464) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (17223301547713601188036345856000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (4305825386928400297009086464 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (17223301547713601188036345856000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-15918796880804615988440941904643 : Int) * 4305825386928400297009086464 + (736324799684322598373203125 : Int) * 17223301547713601188036345856000) * (17223301547713601188036345856000 : Int) = (-12973497682067325594948129404643 : Int) * 17223301547713601188036345856000 * 4305825386928400297009086464 := rfl
  have hBridge57 : ((q11EdgeS001G025082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G025082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS001G025082Y * q11EdgeS001G025082P06AtanValue.lo)) = N3.frac (-12973497682067325594948129404643) (17223301547713601188036345856000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((373605910417 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-725905717359 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G025082P06LogValue.hi) - (1 : Rat)) = N3.frac (-725905717359) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (1253160120374639605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (1377864123817088095042907668480000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (1754365229545089526329 : Int) * (-725905717359 : Int) * (1377864123817088095042907668480000 : Int) = (-1273503750462614913845730262845111 : Int) * 1253160120374639605000 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS001G025082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G025082P06LogValue.hi) - (1 : Rat))) = N3.frac (-1273503750462614913845730262845111) (1377864123817088095042907668480000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (250632024074927921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (4305825386928400297009086464 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (28785401905000000 : Int) * (1637107146719 : Int) * (4305825386928400297009086464 : Int) = (736324799685222142182734375 : Int) * 250632024074927921 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS001G025082Y * q11EdgeS001G025082P06AtanValue.hi) = N3.frac (736324799685222142182734375) (4305825386928400297009086464) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (1377864123817088095042907668480000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (4305825386928400297009086464 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1377864123817088095042907668480000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-1273503750462614913845730262845111 : Int) * 4305825386928400297009086464 + (736324799685222142182734375 : Int) * 1377864123817088095042907668480000) * (1377864123817088095042907668480000 : Int) = (-1037879814563343828347255262845111 : Int) * 1377864123817088095042907668480000 * 4305825386928400297009086464 := rfl
  have hBridge77 : ((q11EdgeS001G025082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G025082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS001G025082Y * q11EdgeS001G025082P06AtanValue.hi)) = N3.frac (-1037879814563343828347255262845111) (1377864123817088095042907668480000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (17223301547713601188036345856000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-828210056873 : Int) * 17223301547713601188036345856000 ≤ (-12973497682067325594948129404643 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 14702473334816964603543166124032 rfl
  have hInt80 : (-12973497682067325594948129404643 : Int) * 1099511627776 < ((-828210056873 : Int)+1) * 17223301547713601188036345856000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2520828212896636584493179731967 rfl
  have hBridge81 : (rdn ((q11EdgeS001G025082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G025082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS001G025082Y * q11EdgeS001G025082P06AtanValue.lo))) = N3.frac (-828210056873) 1099511627776 := root129_rdn_cert (-828210056873 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (1377864123817088095042907668480000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-828210056870 : Int)-1) * 1377864123817088095042907668480000 < (-1037879814563343828347255262845111 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 665913429449447464412085552676863 rfl
  have hInt84 : (-1037879814563343828347255262845111 : Int) * 1099511627776 ≤ (-828210056870 : Int) * 1377864123817088095042907668480000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 711950694367640630630822115803136 rfl
  have hBridge85 : (rup ((q11EdgeS001G025082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G025082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS001G025082Y * q11EdgeS001G025082P06AtanValue.hi))) = N3.frac (-828210056870) 1099511627776 := root129_rup_cert (-828210056870 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS001G025082P06.g.lo = N3.frac (-828210056873) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-828210056873 : Int) * 1099511627776 = (-828210056873 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS001G025082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G025082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS001G025082Y * q11EdgeS001G025082P06AtanValue.lo))) = q11EdgeS001G025082P06.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS001G025082P06.g.hi = N3.frac (-414105028435) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-828210056870 : Int) * 549755813888 = (-414105028435 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS001G025082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G025082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS001G025082Y * q11EdgeS001G025082P06AtanValue.hi))) = q11EdgeS001G025082P06.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS001G025082P06.l.lo = N3.frac (23350369401) (68719476736) := rfl
  have hInt97 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (23350369401 : Int) * 68719476736 = (23350369401 : Int) * 68719476736 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G025082P06LogValue.lo) = q11EdgeS001G025082P06.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS001G025082P06.l.hi = N3.frac (373605910417) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (373605910417 : Int) * 1099511627776 = (373605910417 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G025082P06LogValue.hi) = q11EdgeS001G025082P06.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS001G025082P06.a.lo = N3.frac (1637107146717) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1637107146717 : Int) * 1099511627776 = (1637107146717 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS001G025082P06AtanValue.lo = q11EdgeS001G025082P06.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS001G025082P06.a.hi = N3.frac (1637107146719) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1637107146719 : Int) * 1099511627776 = (1637107146719 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS001G025082P06AtanValue.hi = q11EdgeS001G025082P06.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS001G025082P06_exact : edge (q11EdgeS001G025082X - pinnedEdge 6) q11EdgeS001G025082Y = q11EdgeS001G025082P06 := by
  rw [q11EdgeS001G025082P06U_exact]
  exact q11EdgeS001G025082P06AtU_exact

end Li2Lean.P0.Q11Data
end
