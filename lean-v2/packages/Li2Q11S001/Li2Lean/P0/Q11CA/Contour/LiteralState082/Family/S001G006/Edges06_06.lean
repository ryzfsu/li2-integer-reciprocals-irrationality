/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S001G006.Coordinates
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
def q11EdgeS001G006082P06U : Rat := ((7024678543035788524761 : Rat) / 5006365377294567445000)
def q11EdgeS001G006082P06LogArgument : Rat := ((49513012008339614304572222624950568710107121 : Rat) / 25063694290973776644765473509653828025000000)
def q11EdgeS001G006082P06AtanArgument : Rat := ((7024678543035788524761 : Rat) / 408538095350000000000)
theorem q11EdgeS001G006082P06U_exact : q11EdgeS001G006082X - pinnedEdge 6 = q11EdgeS001G006082P06U := by
  have hBridge1 : q11EdgeS001G006082X = N3.frac (12031043920330355969761) (5006365377294567445000) := rfl
  have hBridge2 : pinnedEdge 6 = N3.frac (32) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5006365377294567445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5006365377294567445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12031043920330355969761 : Int) * 32 - (32 : Int) * 5006365377294567445000) * (5006365377294567445000 : Int) = (7024678543035788524761 : Int) * 5006365377294567445000 * 32 := rfl
  have hBridge7 : (q11EdgeS001G006082X - pinnedEdge 6) = N3.frac (7024678543035788524761) (5006365377294567445000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS001G006082P06U = N3.frac (7024678543035788524761) (5006365377294567445000) := rfl
  have hInt9 : (5006365377294567445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5006365377294567445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (7024678543035788524761 : Int) * 5006365377294567445000 = (7024678543035788524761 : Int) * 5006365377294567445000 := rfl
  have hBridge12 : (q11EdgeS001G006082X - pinnedEdge 6) = q11EdgeS001G006082P06U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS001G006082P06LogArgument_exact : q11EdgeS001G006082P06U ^ 2 + q11EdgeS001G006082Y ^ 2 = q11EdgeS001G006082P06LogArgument := by
  have hBridge1 : q11EdgeS001G006082P06U = N3.frac (7024678543035788524761) (5006365377294567445000) := rfl
  have hInt2 : (5006365377294567445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5006365377294567445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (25063694290973776644765473509653828025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (7024678543035788524761 : Int) * (7024678543035788524761 : Int) * (25063694290973776644765473509653828025000000 : Int) = (49346108632987408612949722624950568710107121 : Int) * 5006365377294567445000 * 5006365377294567445000 := rfl
  have hBridge6 : (q11EdgeS001G006082P06U * q11EdgeS001G006082P06U) = N3.frac (49346108632987408612949722624950568710107121) (25063694290973776644765473509653828025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G006082P06U ^ 2) = (q11EdgeS001G006082P06U * q11EdgeS001G006082P06U) := pow_two q11EdgeS001G006082P06U
  have hBridge8 : (q11EdgeS001G006082P06U ^ 2) = N3.frac (49346108632987408612949722624950568710107121) (25063694290973776644765473509653828025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G006082Y = N3.frac (81707619070000000) (1001273075458913489) := rfl
  have hInt10 : (1001273075458913489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1001273075458913489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1002547771638951065790618940386153121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (81707619070000000 : Int) * (81707619070000000 : Int) * (1002547771638951065790618940386153121 : Int) = (6676135014088227664900000000000000 : Int) * 1001273075458913489 * 1001273075458913489 := rfl
  have hBridge14 : (q11EdgeS001G006082Y * q11EdgeS001G006082Y) = N3.frac (6676135014088227664900000000000000) (1002547771638951065790618940386153121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS001G006082Y ^ 2) = (q11EdgeS001G006082Y * q11EdgeS001G006082Y) := pow_two q11EdgeS001G006082Y
  have hBridge16 : (q11EdgeS001G006082Y ^ 2) = N3.frac (6676135014088227664900000000000000) (1002547771638951065790618940386153121) := hBridge15.trans hBridge14
  have hInt17 : (25063694290973776644765473509653828025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1002547771638951065790618940386153121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (25063694290973776644765473509653828025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((49346108632987408612949722624950568710107121 : Int) * 1002547771638951065790618940386153121 + (6676135014088227664900000000000000 : Int) * 25063694290973776644765473509653828025000000) * (25063694290973776644765473509653828025000000 : Int) = (49513012008339614304572222624950568710107121 : Int) * 25063694290973776644765473509653828025000000 * 1002547771638951065790618940386153121 := rfl
  have hBridge21 : ((q11EdgeS001G006082P06U ^ 2) + (q11EdgeS001G006082Y ^ 2)) = N3.frac (49513012008339614304572222624950568710107121) (25063694290973776644765473509653828025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS001G006082P06LogArgument = N3.frac (49513012008339614304572222624950568710107121) (25063694290973776644765473509653828025000000) := rfl
  have hInt23 : (25063694290973776644765473509653828025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (25063694290973776644765473509653828025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (49513012008339614304572222624950568710107121 : Int) * 25063694290973776644765473509653828025000000 = (49513012008339614304572222624950568710107121 : Int) * 25063694290973776644765473509653828025000000 := rfl
  have hBridge26 : ((q11EdgeS001G006082P06U ^ 2) + (q11EdgeS001G006082Y ^ 2)) = q11EdgeS001G006082P06LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS001G006082P06AtanArgument_exact : q11EdgeS001G006082P06U / q11EdgeS001G006082Y = q11EdgeS001G006082P06AtanArgument := by
  have hBridge1 : q11EdgeS001G006082P06U = N3.frac (7024678543035788524761) (5006365377294567445000) := rfl
  have hBridge2 : q11EdgeS001G006082Y = N3.frac (81707619070000000) (1001273075458913489) := rfl
  have hInt3 : (5006365377294567445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1001273075458913489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (408538095350000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (81707619070000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (7024678543035788524761 : Int) * 1001273075458913489 * (408538095350000000000 : Int) = (7024678543035788524761 : Int) * 5006365377294567445000 * (81707619070000000 : Int) := rfl
  have hBridge8 : (q11EdgeS001G006082P06U / q11EdgeS001G006082Y) = N3.frac (7024678543035788524761) (408538095350000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS001G006082P06AtanArgument = N3.frac (7024678543035788524761) (408538095350000000000) := rfl
  have hInt10 : (408538095350000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (408538095350000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (7024678543035788524761 : Int) * 408538095350000000000 = (7024678543035788524761 : Int) * 408538095350000000000 := rfl
  have hBridge13 : (q11EdgeS001G006082P06U / q11EdgeS001G006082Y) = q11EdgeS001G006082P06AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS001G006082P06LogK : Int := 1
def q11EdgeS001G006082P06LogDown : Rat := ((1086035677689 : Rat) / 1099511627776)
def q11EdgeS001G006082P06LogUp : Rat := ((543017838845 : Rat) / 549755813888)
def q11EdgeS001G006082P06LogY : Rat := ((-13475950087 : Rat) / 2185547305465)
theorem q11EdgeS001G006082P06LogK_exact : logRed q11EdgeS001G006082P06LogArgument = q11EdgeS001G006082P06LogK := by
  have hBridge1 : q11EdgeS001G006082P06LogArgument = N3.frac (49513012008339614304572222624950568710107121) (25063694290973776644765473509653828025000000) := rfl
  have hInt2 : (25063694290973776644765473509653828025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-7885200368738959148920116787411546687380719 : Int) * 49513012008339614304572222624950568710107121 + (15577113892828582266268013006546727760079736 : Int) * 25063694290973776644765473509653828025000000 = 1 := rfl
  have hBridge4 : q11EdgeS001G006082P06LogArgument.num = (49513012008339614304572222624950568710107121 : Int) ∧ q11EdgeS001G006082P06LogArgument.den = (25063694290973776644765473509653828025000000 : Nat) := N3.canonical hInt2 (-7885200368738959148920116787411546687380719) (15577113892828582266268013006546727760079736) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 145 ≤ 49513012008339614304572222624950568710107121 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (49513012008339614304572222624950568710107121 : Nat) < 2 ^ (145 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 49513012008339614304572222624950568710107121 = 145 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 25063694290973776644765473509653828025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (25063694290973776644765473509653828025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 25063694290973776644765473509653828025000000 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (25063694290973776644765473509653828025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (50127388581947553289530947019307656050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (49513012008339614304572222624950568710107121 : Int) * 1 * (50127388581947553289530947019307656050000000 : Int) = (49513012008339614304572222624950568710107121 : Int) * 25063694290973776644765473509653828025000000 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS001G006082P06LogArgument / pow2z (1 : Int)) = N3.frac (49513012008339614304572222624950568710107121) (50127388581947553289530947019307656050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (50127388581947553289530947019307656050000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 50127388581947553289530947019307656049999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (49513012008339614304572222624950568710107121 : Int) * 3 ≤ (4 : Int) * 50127388581947553289530947019307656050000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 51970518302771370244407120202378918069678637 rfl
  have hBridge42 : (q11EdgeS001G006082P06LogArgument / pow2z (1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (50127388581947553289530947019307656050000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 50127388581947553289530947019307656049999999 rfl
  have hInt45 : (2 : Int) * 50127388581947553289530947019307656050000000 ≤ (49513012008339614304572222624950568710107121 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 48284258861123736334654773836236394030321363 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS001G006082P06LogArgument / pow2z (1 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (145 : Int) - 144 = 1 := rfl
  have he : (Nat.log2 q11EdgeS001G006082P06LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS001G006082P06LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 49513012008339614304572222624950568710107121 : Int) - (Nat.log2 25063694290973776644765473509653828025000000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS001G006082P06LogArgument (1) he hBridge42 hBridge46
theorem q11EdgeS001G006082P06LogDown_exact : rdn (q11EdgeS001G006082P06LogArgument / pow2z q11EdgeS001G006082P06LogK) = q11EdgeS001G006082P06LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G006082P06LogK = pow2z (1 : Int) := by simp only [q11EdgeS001G006082P06LogK]
  have hBridge8 : pow2z q11EdgeS001G006082P06LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G006082P06LogArgument = N3.frac (49513012008339614304572222624950568710107121) (25063694290973776644765473509653828025000000) := rfl
  have hInt10 : (25063694290973776644765473509653828025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (50127388581947553289530947019307656050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (49513012008339614304572222624950568710107121 : Int) * 1 * (50127388581947553289530947019307656050000000 : Int) = (49513012008339614304572222624950568710107121 : Int) * 25063694290973776644765473509653828025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS001G006082P06LogArgument / pow2z q11EdgeS001G006082P06LogK) = N3.frac (49513012008339614304572222624950568710107121) (50127388581947553289530947019307656050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (50127388581947553289530947019307656050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1086035677689 : Int) * 50127388581947553289530947019307656050000000 ≤ (49513012008339614304572222624950568710107121 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6872462793035462661910548138942405588992896 rfl
  have hInt18 : (49513012008339614304572222624950568710107121 : Int) * 1099511627776 < ((1086035677689 : Int)+1) * 50127388581947553289530947019307656050000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 43254925788912090627620398880365250461007103 rfl
  have hBridge19 : (rdn (q11EdgeS001G006082P06LogArgument / pow2z q11EdgeS001G006082P06LogK)) = N3.frac (1086035677689) 1099511627776 := root129_rdn_cert (1086035677689 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G006082P06LogDown = N3.frac (1086035677689) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1086035677689 : Int) * 1099511627776 = (1086035677689 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS001G006082P06LogArgument / pow2z q11EdgeS001G006082P06LogK)) = q11EdgeS001G006082P06LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G006082P06LogUp_exact : rup (q11EdgeS001G006082P06LogArgument / pow2z q11EdgeS001G006082P06LogK) = q11EdgeS001G006082P06LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G006082P06LogK = pow2z (1 : Int) := by simp only [q11EdgeS001G006082P06LogK]
  have hBridge8 : pow2z q11EdgeS001G006082P06LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G006082P06LogArgument = N3.frac (49513012008339614304572222624950568710107121) (25063694290973776644765473509653828025000000) := rfl
  have hInt10 : (25063694290973776644765473509653828025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (50127388581947553289530947019307656050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (49513012008339614304572222624950568710107121 : Int) * 1 * (50127388581947553289530947019307656050000000 : Int) = (49513012008339614304572222624950568710107121 : Int) * 25063694290973776644765473509653828025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS001G006082P06LogArgument / pow2z q11EdgeS001G006082P06LogK) = N3.frac (49513012008339614304572222624950568710107121) (50127388581947553289530947019307656050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (50127388581947553289530947019307656050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1086035677690 : Int)-1) * 50127388581947553289530947019307656050000000 < (49513012008339614304572222624950568710107121 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6872462793035462661910548138942405588992895 rfl
  have hInt18 : (49513012008339614304572222624950568710107121 : Int) * 1099511627776 ≤ (1086035677690 : Int) * 50127388581947553289530947019307656050000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 43254925788912090627620398880365250461007104 rfl
  have hBridge19 : (rup (q11EdgeS001G006082P06LogArgument / pow2z q11EdgeS001G006082P06LogK)) = N3.frac (1086035677690) 1099511627776 := root129_rup_cert (1086035677690 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G006082P06LogUp = N3.frac (543017838845) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1086035677690 : Int) * 549755813888 = (543017838845 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS001G006082P06LogArgument / pow2z q11EdgeS001G006082P06LogK)) = q11EdgeS001G006082P06LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G006082P06LogY_exact : logCoordinate q11EdgeS001G006082P06LogDown = q11EdgeS001G006082P06LogY := by
  have hBridge1 : q11EdgeS001G006082P06LogDown = N3.frac (1086035677689) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1086035677689 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-13475950087 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS001G006082P06LogDown - (1 : Rat)) = N3.frac (-13475950087) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1086035677689 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2185547305465 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS001G006082P06LogDown + (1 : Rat)) = N3.frac (2185547305465) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2185547305465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2185547305465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-13475950087 : Int) * 1099511627776 * (2185547305465 : Int) = (-13475950087 : Int) * 1099511627776 * (2185547305465 : Int) := rfl
  have hBridge19 : ((q11EdgeS001G006082P06LogDown - (1 : Rat)) / (q11EdgeS001G006082P06LogDown + (1 : Rat))) = N3.frac (-13475950087) (2185547305465) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS001G006082P06LogDown = ((q11EdgeS001G006082P06LogDown - (1 : Rat)) / (q11EdgeS001G006082P06LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS001G006082P06LogDown = N3.frac (-13475950087) (2185547305465) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS001G006082P06LogY = N3.frac (-13475950087) (2185547305465) := rfl
  have hInt23 : (2185547305465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2185547305465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-13475950087 : Int) * 2185547305465 = (-13475950087 : Int) * 2185547305465 := rfl
  have hBridge26 : logCoordinate q11EdgeS001G006082P06LogDown = q11EdgeS001G006082P06LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS001G006082P06LogH0 : Rat := ((1723220487710404794645959798681013713773073571493772577334247547834993274978678894239984663960516769542726893043105813684090812 : Rat) / 1723198649232631122479672474452092157487575731168489660070470785424392810057547616630024969266696360841970250970492544501953125)
def q11EdgeS001G006082P06LogH1 : Rat := ((120255119878888895126345830533375605648320681682832433990743045548666668988023935008870109809946044423 : Rat) / 360757130082027101947706694962300140462223410118151207120993508847185390620376282122067630943708203125)
def q11EdgeS001G006082P06LogH2 : Rat := ((15105541237647683228375277496846290865799200971675055475858534648356123047392 : Rat) / 75525655131505970580190334631231301567070631136062339197854453049388502453125)
def q11EdgeS001G006082P06LogH3 : Rat := ((2258857744526473565763576496530321227630055110457743 : Rat) / 15811536647234663436147227767944140328200270905183125)
def q11EdgeS001G006082P06LogH4 : Rat := ((52544421679755268045296596 : Rat) / 472885085418106879867756275)
def q11EdgeS001G006082P06LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G006082P06LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G006082P06LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G006082P06LogP1 : Rat := ((181601230747315307569 : Rat) / 4776617024425322018866225)
def q11EdgeS001G006082P06LogP2 : Rat := ((32979007008939658663197588666949068689761 : Rat) / 22816070198029817368177817846961241454834445750625)
def q11EdgeS001G006082P06LogP3 : Rat := ((5989028261647779775222785581401392577075277978776849556101009 : Rat) / 108983629338392453939668592541459309620592541321879277341781317531585140625)
def q11EdgeS001G006082P06LogP4 : Rat := ((1087614903295691131342325335075351707971660463319714676088691219075536661266237121 : Rat) / 520573059281424389534930295760894863581851962652454844330437963704452223117426092528236119687890625)
def q11EdgeS001G006082P06LogP5 : Rat := ((197512205017619829124905441481361446459751790714920976708167530416860408902146258503172193075400068849 : Rat) / 2486578137420824130562297942932311915566487346563477142958832302199701024614065824862950893602736451431414503564924306640625)
def q11EdgeS001G006082P06LogP6 : Rat := ((35868459518815826882846599473500194870355431030460364380524262675958366142787909446120565961810844275373938729614210818081 : Rat) / 11877431463768116427630313428291866993874480340426418718165464071165277595736467038655431873120707643536572481784724720262884453468167983301025390625)
theorem q11EdgeS001G006082P06LogH6_exact : hsum (q11EdgeS001G006082P06LogY ^ 2) 6 0 = q11EdgeS001G006082P06LogH6 := by
  have hBridge1 : q11EdgeS001G006082P06LogY = N3.frac (-13475950087) (2185547305465) := rfl
  have hInt2 : (2185547305465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2185547305465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4776617024425322018866225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-13475950087 : Int) * (-13475950087 : Int) * (4776617024425322018866225 : Int) = (181601230747315307569 : Int) * 2185547305465 * 2185547305465 := rfl
  have hBridge6 : (q11EdgeS001G006082P06LogY * q11EdgeS001G006082P06LogY) = N3.frac (181601230747315307569) (4776617024425322018866225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G006082P06LogY ^ 2) = (q11EdgeS001G006082P06LogY * q11EdgeS001G006082P06LogY) := pow_two q11EdgeS001G006082P06LogY
  have hBridge8 : (q11EdgeS001G006082P06LogY ^ 2) = N3.frac (181601230747315307569) (4776617024425322018866225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G006082P06LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS001G006082P06LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS001G006082P06LogH5_exact : hsum (q11EdgeS001G006082P06LogY ^ 2) 5 1 = q11EdgeS001G006082P06LogH5 := by
  have hBridge1 : q11EdgeS001G006082P06LogY = N3.frac (-13475950087) (2185547305465) := rfl
  have hInt2 : (2185547305465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2185547305465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4776617024425322018866225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-13475950087 : Int) * (-13475950087 : Int) * (4776617024425322018866225 : Int) = (181601230747315307569 : Int) * 2185547305465 * 2185547305465 := rfl
  have hBridge6 : (q11EdgeS001G006082P06LogY * q11EdgeS001G006082P06LogY) = N3.frac (181601230747315307569) (4776617024425322018866225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G006082P06LogY ^ 2) = (q11EdgeS001G006082P06LogY * q11EdgeS001G006082P06LogY) := pow_two q11EdgeS001G006082P06LogY
  have hBridge8 : (q11EdgeS001G006082P06LogY ^ 2) = N3.frac (181601230747315307569) (4776617024425322018866225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G006082P06LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G006082P06LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (4776617024425322018866225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (181601230747315307569 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 4776617024425322018866225 * 1 := rfl
  have hBridge23 : ((q11EdgeS001G006082P06LogY ^ 2) * q11EdgeS001G006082P06LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G006082P06LogY ^ 2) * q11EdgeS001G006082P06LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G006082P06LogY ^ 2) * q11EdgeS001G006082P06LogH6)) = q11EdgeS001G006082P06LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G006082P06LogY ^ 2) 5 0 q11EdgeS001G006082P06LogH6 q11EdgeS001G006082P06LogH5 q11EdgeS001G006082P06LogH6_exact hBridge32
theorem q11EdgeS001G006082P06LogH4_exact : hsum (q11EdgeS001G006082P06LogY ^ 2) 4 2 = q11EdgeS001G006082P06LogH4 := by
  have hBridge1 : q11EdgeS001G006082P06LogY = N3.frac (-13475950087) (2185547305465) := rfl
  have hInt2 : (2185547305465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2185547305465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4776617024425322018866225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-13475950087 : Int) * (-13475950087 : Int) * (4776617024425322018866225 : Int) = (181601230747315307569 : Int) * 2185547305465 * 2185547305465 := rfl
  have hBridge6 : (q11EdgeS001G006082P06LogY * q11EdgeS001G006082P06LogY) = N3.frac (181601230747315307569) (4776617024425322018866225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G006082P06LogY ^ 2) = (q11EdgeS001G006082P06LogY * q11EdgeS001G006082P06LogY) := pow_two q11EdgeS001G006082P06LogY
  have hBridge8 : (q11EdgeS001G006082P06LogY ^ 2) = N3.frac (181601230747315307569) (4776617024425322018866225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G006082P06LogH4 = N3.frac (52544421679755268045296596) (472885085418106879867756275) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G006082P06LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (4776617024425322018866225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (52542787268678542207528475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (181601230747315307569 : Int) * (1 : Int) * (52542787268678542207528475 : Int) = (181601230747315307569 : Int) * 4776617024425322018866225 * 11 := rfl
  have hBridge23 : ((q11EdgeS001G006082P06LogY ^ 2) * q11EdgeS001G006082P06LogH5) = N3.frac (181601230747315307569) (52542787268678542207528475) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (52542787268678542207528475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (472885085418106879867756275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 52542787268678542207528475 + (181601230747315307569 : Int) * 9) * (472885085418106879867756275 : Int) = (52544421679755268045296596 : Int) * 9 * 52542787268678542207528475 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G006082P06LogY ^ 2) * q11EdgeS001G006082P06LogH5)) = N3.frac (52544421679755268045296596) (472885085418106879867756275) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (472885085418106879867756275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (472885085418106879867756275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (52544421679755268045296596 : Int) * 472885085418106879867756275 = (52544421679755268045296596 : Int) * 472885085418106879867756275 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G006082P06LogY ^ 2) * q11EdgeS001G006082P06LogH5)) = q11EdgeS001G006082P06LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G006082P06LogY ^ 2) 4 1 q11EdgeS001G006082P06LogH5 q11EdgeS001G006082P06LogH4 q11EdgeS001G006082P06LogH5_exact hBridge32
theorem q11EdgeS001G006082P06LogH3_exact : hsum (q11EdgeS001G006082P06LogY ^ 2) 3 3 = q11EdgeS001G006082P06LogH3 := by
  have hBridge1 : q11EdgeS001G006082P06LogY = N3.frac (-13475950087) (2185547305465) := rfl
  have hInt2 : (2185547305465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2185547305465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4776617024425322018866225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-13475950087 : Int) * (-13475950087 : Int) * (4776617024425322018866225 : Int) = (181601230747315307569 : Int) * 2185547305465 * 2185547305465 := rfl
  have hBridge6 : (q11EdgeS001G006082P06LogY * q11EdgeS001G006082P06LogY) = N3.frac (181601230747315307569) (4776617024425322018866225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G006082P06LogY ^ 2) = (q11EdgeS001G006082P06LogY * q11EdgeS001G006082P06LogY) := pow_two q11EdgeS001G006082P06LogY
  have hBridge8 : (q11EdgeS001G006082P06LogY ^ 2) = N3.frac (181601230747315307569) (4776617024425322018866225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G006082P06LogH3 = N3.frac (2258857744526473565763576496530321227630055110457743) (15811536647234663436147227767944140328200270905183125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G006082P06LogH4 = N3.frac (52544421679755268045296596) (472885085418106879867756275) := rfl
  have hInt19 : (4776617024425322018866225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (472885085418106879867756275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2258790949604951919449603966849162904028610129311875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (181601230747315307569 : Int) * (52544421679755268045296596 : Int) * (2258790949604951919449603966849162904028610129311875 : Int) = (9542131645949473424647097308331943063568735124 : Int) * 4776617024425322018866225 * 472885085418106879867756275 := rfl
  have hBridge23 : ((q11EdgeS001G006082P06LogY ^ 2) * q11EdgeS001G006082P06LogH4) = N3.frac (9542131645949473424647097308331943063568735124) (2258790949604951919449603966849162904028610129311875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2258790949604951919449603966849162904028610129311875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (15811536647234663436147227767944140328200270905183125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2258790949604951919449603966849162904028610129311875 + (9542131645949473424647097308331943063568735124 : Int) * 7) * (15811536647234663436147227767944140328200270905183125 : Int) = (2258857744526473565763576496530321227630055110457743 : Int) * 7 * 2258790949604951919449603966849162904028610129311875 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G006082P06LogY ^ 2) * q11EdgeS001G006082P06LogH4)) = N3.frac (2258857744526473565763576496530321227630055110457743) (15811536647234663436147227767944140328200270905183125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (15811536647234663436147227767944140328200270905183125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (15811536647234663436147227767944140328200270905183125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2258857744526473565763576496530321227630055110457743 : Int) * 15811536647234663436147227767944140328200270905183125 = (2258857744526473565763576496530321227630055110457743 : Int) * 15811536647234663436147227767944140328200270905183125 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G006082P06LogY ^ 2) * q11EdgeS001G006082P06LogH4)) = q11EdgeS001G006082P06LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G006082P06LogY ^ 2) 3 2 q11EdgeS001G006082P06LogH4 q11EdgeS001G006082P06LogH3 q11EdgeS001G006082P06LogH4_exact hBridge32
theorem q11EdgeS001G006082P06LogH2_exact : hsum (q11EdgeS001G006082P06LogY ^ 2) 2 4 = q11EdgeS001G006082P06LogH2 := by
  have hBridge1 : q11EdgeS001G006082P06LogY = N3.frac (-13475950087) (2185547305465) := rfl
  have hInt2 : (2185547305465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2185547305465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4776617024425322018866225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-13475950087 : Int) * (-13475950087 : Int) * (4776617024425322018866225 : Int) = (181601230747315307569 : Int) * 2185547305465 * 2185547305465 := rfl
  have hBridge6 : (q11EdgeS001G006082P06LogY * q11EdgeS001G006082P06LogY) = N3.frac (181601230747315307569) (4776617024425322018866225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G006082P06LogY ^ 2) = (q11EdgeS001G006082P06LogY * q11EdgeS001G006082P06LogY) := pow_two q11EdgeS001G006082P06LogY
  have hBridge8 : (q11EdgeS001G006082P06LogY ^ 2) = N3.frac (181601230747315307569) (4776617024425322018866225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G006082P06LogH2 = N3.frac (15105541237647683228375277496846290865799200971675055475858534648356123047392) (75525655131505970580190334631231301567070631136062339197854453049388502453125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G006082P06LogH3 = N3.frac (2258857744526473565763576496530321227630055110457743) (15811536647234663436147227767944140328200270905183125) := rfl
  have hInt19 : (4776617024425322018866225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (15811536647234663436147227767944140328200270905183125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (75525655131505970580190334631231301567070631136062339197854453049388502453125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (181601230747315307569 : Int) * (2258857744526473565763576496530321227630055110457743 : Int) * (75525655131505970580190334631231301567070631136062339197854453049388502453125 : Int) = (410211346489112337210570600030552385074744462587636287644038478422556767 : Int) * 4776617024425322018866225 * 15811536647234663436147227767944140328200270905183125 := rfl
  have hBridge23 : ((q11EdgeS001G006082P06LogY ^ 2) * q11EdgeS001G006082P06LogH3) = N3.frac (410211346489112337210570600030552385074744462587636287644038478422556767) (75525655131505970580190334631231301567070631136062339197854453049388502453125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (75525655131505970580190334631231301567070631136062339197854453049388502453125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (75525655131505970580190334631231301567070631136062339197854453049388502453125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 75525655131505970580190334631231301567070631136062339197854453049388502453125 + (410211346489112337210570600030552385074744462587636287644038478422556767 : Int) * 5) * (75525655131505970580190334631231301567070631136062339197854453049388502453125 : Int) = (15105541237647683228375277496846290865799200971675055475858534648356123047392 : Int) * 5 * 75525655131505970580190334631231301567070631136062339197854453049388502453125 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G006082P06LogY ^ 2) * q11EdgeS001G006082P06LogH3)) = N3.frac (15105541237647683228375277496846290865799200971675055475858534648356123047392) (75525655131505970580190334631231301567070631136062339197854453049388502453125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (75525655131505970580190334631231301567070631136062339197854453049388502453125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (75525655131505970580190334631231301567070631136062339197854453049388502453125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (15105541237647683228375277496846290865799200971675055475858534648356123047392 : Int) * 75525655131505970580190334631231301567070631136062339197854453049388502453125 = (15105541237647683228375277496846290865799200971675055475858534648356123047392 : Int) * 75525655131505970580190334631231301567070631136062339197854453049388502453125 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G006082P06LogY ^ 2) * q11EdgeS001G006082P06LogH3)) = q11EdgeS001G006082P06LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G006082P06LogY ^ 2) 2 3 q11EdgeS001G006082P06LogH3 q11EdgeS001G006082P06LogH2 q11EdgeS001G006082P06LogH3_exact hBridge32
theorem q11EdgeS001G006082P06LogH1_exact : hsum (q11EdgeS001G006082P06LogY ^ 2) 1 5 = q11EdgeS001G006082P06LogH1 := by
  have hBridge1 : q11EdgeS001G006082P06LogY = N3.frac (-13475950087) (2185547305465) := rfl
  have hInt2 : (2185547305465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2185547305465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4776617024425322018866225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-13475950087 : Int) * (-13475950087 : Int) * (4776617024425322018866225 : Int) = (181601230747315307569 : Int) * 2185547305465 * 2185547305465 := rfl
  have hBridge6 : (q11EdgeS001G006082P06LogY * q11EdgeS001G006082P06LogY) = N3.frac (181601230747315307569) (4776617024425322018866225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G006082P06LogY ^ 2) = (q11EdgeS001G006082P06LogY * q11EdgeS001G006082P06LogY) := pow_two q11EdgeS001G006082P06LogY
  have hBridge8 : (q11EdgeS001G006082P06LogY ^ 2) = N3.frac (181601230747315307569) (4776617024425322018866225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G006082P06LogH1 = N3.frac (120255119878888895126345830533375605648320681682832433990743045548666668988023935008870109809946044423) (360757130082027101947706694962300140462223410118151207120993508847185390620376282122067630943708203125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G006082P06LogH2 = N3.frac (15105541237647683228375277496846290865799200971675055475858534648356123047392) (75525655131505970580190334631231301567070631136062339197854453049388502453125) := rfl
  have hInt19 : (4776617024425322018866225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (75525655131505970580190334631231301567070631136062339197854453049388502453125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (360757130082027101947706694962300140462223410118151207120993508847185390620376282122067630943708203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (181601230747315307569 : Int) * (15105541237647683228375277496846290865799200971675055475858534648356123047392 : Int) * (360757130082027101947706694962300140462223410118151207120993508847185390620376282122067630943708203125 : Int) = (2743184879861143776932212608892160912878310115364950411875932938205447898507634847566162043310048 : Int) * 4776617024425322018866225 * 75525655131505970580190334631231301567070631136062339197854453049388502453125 := rfl
  have hBridge23 : ((q11EdgeS001G006082P06LogY ^ 2) * q11EdgeS001G006082P06LogH2) = N3.frac (2743184879861143776932212608892160912878310115364950411875932938205447898507634847566162043310048) (360757130082027101947706694962300140462223410118151207120993508847185390620376282122067630943708203125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (360757130082027101947706694962300140462223410118151207120993508847185390620376282122067630943708203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (360757130082027101947706694962300140462223410118151207120993508847185390620376282122067630943708203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 360757130082027101947706694962300140462223410118151207120993508847185390620376282122067630943708203125 + (2743184879861143776932212608892160912878310115364950411875932938205447898507634847566162043310048 : Int) * 3) * (360757130082027101947706694962300140462223410118151207120993508847185390620376282122067630943708203125 : Int) = (120255119878888895126345830533375605648320681682832433990743045548666668988023935008870109809946044423 : Int) * 3 * 360757130082027101947706694962300140462223410118151207120993508847185390620376282122067630943708203125 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G006082P06LogY ^ 2) * q11EdgeS001G006082P06LogH2)) = N3.frac (120255119878888895126345830533375605648320681682832433990743045548666668988023935008870109809946044423) (360757130082027101947706694962300140462223410118151207120993508847185390620376282122067630943708203125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (360757130082027101947706694962300140462223410118151207120993508847185390620376282122067630943708203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (360757130082027101947706694962300140462223410118151207120993508847185390620376282122067630943708203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (120255119878888895126345830533375605648320681682832433990743045548666668988023935008870109809946044423 : Int) * 360757130082027101947706694962300140462223410118151207120993508847185390620376282122067630943708203125 = (120255119878888895126345830533375605648320681682832433990743045548666668988023935008870109809946044423 : Int) * 360757130082027101947706694962300140462223410118151207120993508847185390620376282122067630943708203125 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G006082P06LogY ^ 2) * q11EdgeS001G006082P06LogH2)) = q11EdgeS001G006082P06LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G006082P06LogY ^ 2) 1 4 q11EdgeS001G006082P06LogH2 q11EdgeS001G006082P06LogH1 q11EdgeS001G006082P06LogH2_exact hBridge32
theorem q11EdgeS001G006082P06LogH0_exact : hsum (q11EdgeS001G006082P06LogY ^ 2) 0 6 = q11EdgeS001G006082P06LogH0 := by
  have hBridge1 : q11EdgeS001G006082P06LogY = N3.frac (-13475950087) (2185547305465) := rfl
  have hInt2 : (2185547305465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2185547305465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4776617024425322018866225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-13475950087 : Int) * (-13475950087 : Int) * (4776617024425322018866225 : Int) = (181601230747315307569 : Int) * 2185547305465 * 2185547305465 := rfl
  have hBridge6 : (q11EdgeS001G006082P06LogY * q11EdgeS001G006082P06LogY) = N3.frac (181601230747315307569) (4776617024425322018866225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G006082P06LogY ^ 2) = (q11EdgeS001G006082P06LogY * q11EdgeS001G006082P06LogY) := pow_two q11EdgeS001G006082P06LogY
  have hBridge8 : (q11EdgeS001G006082P06LogY ^ 2) = N3.frac (181601230747315307569) (4776617024425322018866225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G006082P06LogH0 = N3.frac (1723220487710404794645959798681013713773073571493772577334247547834993274978678894239984663960516769542726893043105813684090812) (1723198649232631122479672474452092157487575731168489660070470785424392810057547616630024969266696360841970250970492544501953125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G006082P06LogH1 = N3.frac (120255119878888895126345830533375605648320681682832433990743045548666668988023935008870109809946044423) (360757130082027101947706694962300140462223410118151207120993508847185390620376282122067630943708203125) := rfl
  have hInt19 : (4776617024425322018866225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (360757130082027101947706694962300140462223410118151207120993508847185390620376282122067630943708203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1723198649232631122479672474452092157487575731168489660070470785424392810057547616630024969266696360841970250970492544501953125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (181601230747315307569 : Int) * (120255119878888895126345830533375605648320681682832433990743045548666668988023935008870109809946044423 : Int) * (1723198649232631122479672474452092157487575731168489660070470785424392810057547616630024969266696360841970250970492544501953125 : Int) = (21838477773672166287324228921556285497840325282917263776762410600464921131277609959694693820408700756642072613269182137687 : Int) * 4776617024425322018866225 * 360757130082027101947706694962300140462223410118151207120993508847185390620376282122067630943708203125 := rfl
  have hBridge23 : ((q11EdgeS001G006082P06LogY ^ 2) * q11EdgeS001G006082P06LogH1) = N3.frac (21838477773672166287324228921556285497840325282917263776762410600464921131277609959694693820408700756642072613269182137687) (1723198649232631122479672474452092157487575731168489660070470785424392810057547616630024969266696360841970250970492544501953125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1723198649232631122479672474452092157487575731168489660070470785424392810057547616630024969266696360841970250970492544501953125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1723198649232631122479672474452092157487575731168489660070470785424392810057547616630024969266696360841970250970492544501953125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1723198649232631122479672474452092157487575731168489660070470785424392810057547616630024969266696360841970250970492544501953125 + (21838477773672166287324228921556285497840325282917263776762410600464921131277609959694693820408700756642072613269182137687 : Int) * 1) * (1723198649232631122479672474452092157487575731168489660070470785424392810057547616630024969266696360841970250970492544501953125 : Int) = (1723220487710404794645959798681013713773073571493772577334247547834993274978678894239984663960516769542726893043105813684090812 : Int) * 1 * 1723198649232631122479672474452092157487575731168489660070470785424392810057547616630024969266696360841970250970492544501953125 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G006082P06LogY ^ 2) * q11EdgeS001G006082P06LogH1)) = N3.frac (1723220487710404794645959798681013713773073571493772577334247547834993274978678894239984663960516769542726893043105813684090812) (1723198649232631122479672474452092157487575731168489660070470785424392810057547616630024969266696360841970250970492544501953125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1723198649232631122479672474452092157487575731168489660070470785424392810057547616630024969266696360841970250970492544501953125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1723198649232631122479672474452092157487575731168489660070470785424392810057547616630024969266696360841970250970492544501953125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1723220487710404794645959798681013713773073571493772577334247547834993274978678894239984663960516769542726893043105813684090812 : Int) * 1723198649232631122479672474452092157487575731168489660070470785424392810057547616630024969266696360841970250970492544501953125 = (1723220487710404794645959798681013713773073571493772577334247547834993274978678894239984663960516769542726893043105813684090812 : Int) * 1723198649232631122479672474452092157487575731168489660070470785424392810057547616630024969266696360841970250970492544501953125 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G006082P06LogY ^ 2) * q11EdgeS001G006082P06LogH1)) = q11EdgeS001G006082P06LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G006082P06LogY ^ 2) 0 5 q11EdgeS001G006082P06LogH1 q11EdgeS001G006082P06LogH0 q11EdgeS001G006082P06LogH1_exact hBridge32
theorem q11EdgeS001G006082P06LogP0_exact : (q11EdgeS001G006082P06LogY ^ 2) ^ (0 : Nat) = q11EdgeS001G006082P06LogP0 := by
  have hBridge1 : q11EdgeS001G006082P06LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G006082P06LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS001G006082P06LogP1_exact : (q11EdgeS001G006082P06LogY ^ 2) ^ (1 : Nat) = q11EdgeS001G006082P06LogP1 := by
  have hBridge1 : q11EdgeS001G006082P06LogP1 = N3.frac (181601230747315307569) (4776617024425322018866225) := rfl
  have hBridge2 : q11EdgeS001G006082P06LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G006082P06LogY = N3.frac (-13475950087) (2185547305465) := rfl
  have hInt4 : (2185547305465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2185547305465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4776617024425322018866225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-13475950087 : Int) * (-13475950087 : Int) * (4776617024425322018866225 : Int) = (181601230747315307569 : Int) * 2185547305465 * 2185547305465 := rfl
  have hBridge8 : (q11EdgeS001G006082P06LogY * q11EdgeS001G006082P06LogY) = N3.frac (181601230747315307569) (4776617024425322018866225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G006082P06LogY ^ 2) = (q11EdgeS001G006082P06LogY * q11EdgeS001G006082P06LogY) := pow_two q11EdgeS001G006082P06LogY
  have hBridge10 : (q11EdgeS001G006082P06LogY ^ 2) = N3.frac (181601230747315307569) (4776617024425322018866225) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4776617024425322018866225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4776617024425322018866225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (181601230747315307569 : Int) * (4776617024425322018866225 : Int) = (181601230747315307569 : Int) * 1 * 4776617024425322018866225 := rfl
  have hBridge15 : (q11EdgeS001G006082P06LogP0 * (q11EdgeS001G006082P06LogY ^ 2)) = N3.frac (181601230747315307569) (4776617024425322018866225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4776617024425322018866225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4776617024425322018866225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (181601230747315307569 : Int) * 4776617024425322018866225 = (181601230747315307569 : Int) * 4776617024425322018866225 := rfl
  have hBridge19 : (q11EdgeS001G006082P06LogP0 * (q11EdgeS001G006082P06LogY ^ 2)) = q11EdgeS001G006082P06LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G006082P06LogY ^ 2) 0 q11EdgeS001G006082P06LogP0 q11EdgeS001G006082P06LogP1 q11EdgeS001G006082P06LogP0_exact hBridge19
theorem q11EdgeS001G006082P06LogP2_exact : (q11EdgeS001G006082P06LogY ^ 2) ^ (2 : Nat) = q11EdgeS001G006082P06LogP2 := by
  have hBridge1 : q11EdgeS001G006082P06LogP2 = N3.frac (32979007008939658663197588666949068689761) (22816070198029817368177817846961241454834445750625) := rfl
  have hBridge2 : q11EdgeS001G006082P06LogP1 = N3.frac (181601230747315307569) (4776617024425322018866225) := rfl
  have hBridge3 : q11EdgeS001G006082P06LogY = N3.frac (-13475950087) (2185547305465) := rfl
  have hInt4 : (2185547305465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2185547305465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4776617024425322018866225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-13475950087 : Int) * (-13475950087 : Int) * (4776617024425322018866225 : Int) = (181601230747315307569 : Int) * 2185547305465 * 2185547305465 := rfl
  have hBridge8 : (q11EdgeS001G006082P06LogY * q11EdgeS001G006082P06LogY) = N3.frac (181601230747315307569) (4776617024425322018866225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G006082P06LogY ^ 2) = (q11EdgeS001G006082P06LogY * q11EdgeS001G006082P06LogY) := pow_two q11EdgeS001G006082P06LogY
  have hBridge10 : (q11EdgeS001G006082P06LogY ^ 2) = N3.frac (181601230747315307569) (4776617024425322018866225) := hBridge9.trans hBridge8
  have hInt11 : (4776617024425322018866225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4776617024425322018866225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (22816070198029817368177817846961241454834445750625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (181601230747315307569 : Int) * (181601230747315307569 : Int) * (22816070198029817368177817846961241454834445750625 : Int) = (32979007008939658663197588666949068689761 : Int) * 4776617024425322018866225 * 4776617024425322018866225 := rfl
  have hBridge15 : (q11EdgeS001G006082P06LogP1 * (q11EdgeS001G006082P06LogY ^ 2)) = N3.frac (32979007008939658663197588666949068689761) (22816070198029817368177817846961241454834445750625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (22816070198029817368177817846961241454834445750625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (22816070198029817368177817846961241454834445750625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (32979007008939658663197588666949068689761 : Int) * 22816070198029817368177817846961241454834445750625 = (32979007008939658663197588666949068689761 : Int) * 22816070198029817368177817846961241454834445750625 := rfl
  have hBridge19 : (q11EdgeS001G006082P06LogP1 * (q11EdgeS001G006082P06LogY ^ 2)) = q11EdgeS001G006082P06LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G006082P06LogY ^ 2) 1 q11EdgeS001G006082P06LogP1 q11EdgeS001G006082P06LogP2 q11EdgeS001G006082P06LogP1_exact hBridge19
theorem q11EdgeS001G006082P06LogP3_exact : (q11EdgeS001G006082P06LogY ^ 2) ^ (3 : Nat) = q11EdgeS001G006082P06LogP3 := by
  have hBridge1 : q11EdgeS001G006082P06LogP3 = N3.frac (5989028261647779775222785581401392577075277978776849556101009) (108983629338392453939668592541459309620592541321879277341781317531585140625) := rfl
  have hBridge2 : q11EdgeS001G006082P06LogP2 = N3.frac (32979007008939658663197588666949068689761) (22816070198029817368177817846961241454834445750625) := rfl
  have hBridge3 : q11EdgeS001G006082P06LogY = N3.frac (-13475950087) (2185547305465) := rfl
  have hInt4 : (2185547305465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2185547305465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4776617024425322018866225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-13475950087 : Int) * (-13475950087 : Int) * (4776617024425322018866225 : Int) = (181601230747315307569 : Int) * 2185547305465 * 2185547305465 := rfl
  have hBridge8 : (q11EdgeS001G006082P06LogY * q11EdgeS001G006082P06LogY) = N3.frac (181601230747315307569) (4776617024425322018866225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G006082P06LogY ^ 2) = (q11EdgeS001G006082P06LogY * q11EdgeS001G006082P06LogY) := pow_two q11EdgeS001G006082P06LogY
  have hBridge10 : (q11EdgeS001G006082P06LogY ^ 2) = N3.frac (181601230747315307569) (4776617024425322018866225) := hBridge9.trans hBridge8
  have hInt11 : (22816070198029817368177817846961241454834445750625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4776617024425322018866225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (108983629338392453939668592541459309620592541321879277341781317531585140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (32979007008939658663197588666949068689761 : Int) * (181601230747315307569 : Int) * (108983629338392453939668592541459309620592541321879277341781317531585140625 : Int) = (5989028261647779775222785581401392577075277978776849556101009 : Int) * 22816070198029817368177817846961241454834445750625 * 4776617024425322018866225 := rfl
  have hBridge15 : (q11EdgeS001G006082P06LogP2 * (q11EdgeS001G006082P06LogY ^ 2)) = N3.frac (5989028261647779775222785581401392577075277978776849556101009) (108983629338392453939668592541459309620592541321879277341781317531585140625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (108983629338392453939668592541459309620592541321879277341781317531585140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (108983629338392453939668592541459309620592541321879277341781317531585140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (5989028261647779775222785581401392577075277978776849556101009 : Int) * 108983629338392453939668592541459309620592541321879277341781317531585140625 = (5989028261647779775222785581401392577075277978776849556101009 : Int) * 108983629338392453939668592541459309620592541321879277341781317531585140625 := rfl
  have hBridge19 : (q11EdgeS001G006082P06LogP2 * (q11EdgeS001G006082P06LogY ^ 2)) = q11EdgeS001G006082P06LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G006082P06LogY ^ 2) 2 q11EdgeS001G006082P06LogP2 q11EdgeS001G006082P06LogP3 q11EdgeS001G006082P06LogP2_exact hBridge19
theorem q11EdgeS001G006082P06LogP4_exact : (q11EdgeS001G006082P06LogY ^ 2) ^ (4 : Nat) = q11EdgeS001G006082P06LogP4 := by
  have hBridge1 : q11EdgeS001G006082P06LogP4 = N3.frac (1087614903295691131342325335075351707971660463319714676088691219075536661266237121) (520573059281424389534930295760894863581851962652454844330437963704452223117426092528236119687890625) := rfl
  have hBridge2 : q11EdgeS001G006082P06LogP3 = N3.frac (5989028261647779775222785581401392577075277978776849556101009) (108983629338392453939668592541459309620592541321879277341781317531585140625) := rfl
  have hBridge3 : q11EdgeS001G006082P06LogY = N3.frac (-13475950087) (2185547305465) := rfl
  have hInt4 : (2185547305465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2185547305465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4776617024425322018866225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-13475950087 : Int) * (-13475950087 : Int) * (4776617024425322018866225 : Int) = (181601230747315307569 : Int) * 2185547305465 * 2185547305465 := rfl
  have hBridge8 : (q11EdgeS001G006082P06LogY * q11EdgeS001G006082P06LogY) = N3.frac (181601230747315307569) (4776617024425322018866225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G006082P06LogY ^ 2) = (q11EdgeS001G006082P06LogY * q11EdgeS001G006082P06LogY) := pow_two q11EdgeS001G006082P06LogY
  have hBridge10 : (q11EdgeS001G006082P06LogY ^ 2) = N3.frac (181601230747315307569) (4776617024425322018866225) := hBridge9.trans hBridge8
  have hInt11 : (108983629338392453939668592541459309620592541321879277341781317531585140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4776617024425322018866225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (520573059281424389534930295760894863581851962652454844330437963704452223117426092528236119687890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5989028261647779775222785581401392577075277978776849556101009 : Int) * (181601230747315307569 : Int) * (520573059281424389534930295760894863581851962652454844330437963704452223117426092528236119687890625 : Int) = (1087614903295691131342325335075351707971660463319714676088691219075536661266237121 : Int) * 108983629338392453939668592541459309620592541321879277341781317531585140625 * 4776617024425322018866225 := rfl
  have hBridge15 : (q11EdgeS001G006082P06LogP3 * (q11EdgeS001G006082P06LogY ^ 2)) = N3.frac (1087614903295691131342325335075351707971660463319714676088691219075536661266237121) (520573059281424389534930295760894863581851962652454844330437963704452223117426092528236119687890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (520573059281424389534930295760894863581851962652454844330437963704452223117426092528236119687890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (520573059281424389534930295760894863581851962652454844330437963704452223117426092528236119687890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1087614903295691131342325335075351707971660463319714676088691219075536661266237121 : Int) * 520573059281424389534930295760894863581851962652454844330437963704452223117426092528236119687890625 = (1087614903295691131342325335075351707971660463319714676088691219075536661266237121 : Int) * 520573059281424389534930295760894863581851962652454844330437963704452223117426092528236119687890625 := rfl
  have hBridge19 : (q11EdgeS001G006082P06LogP3 * (q11EdgeS001G006082P06LogY ^ 2)) = q11EdgeS001G006082P06LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G006082P06LogY ^ 2) 3 q11EdgeS001G006082P06LogP3 q11EdgeS001G006082P06LogP4 q11EdgeS001G006082P06LogP3_exact hBridge19
theorem q11EdgeS001G006082P06LogP5_exact : (q11EdgeS001G006082P06LogY ^ 2) ^ (5 : Nat) = q11EdgeS001G006082P06LogP5 := by
  have hBridge1 : q11EdgeS001G006082P06LogP5 = N3.frac (197512205017619829124905441481361446459751790714920976708167530416860408902146258503172193075400068849) (2486578137420824130562297942932311915566487346563477142958832302199701024614065824862950893602736451431414503564924306640625) := rfl
  have hBridge2 : q11EdgeS001G006082P06LogP4 = N3.frac (1087614903295691131342325335075351707971660463319714676088691219075536661266237121) (520573059281424389534930295760894863581851962652454844330437963704452223117426092528236119687890625) := rfl
  have hBridge3 : q11EdgeS001G006082P06LogY = N3.frac (-13475950087) (2185547305465) := rfl
  have hInt4 : (2185547305465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2185547305465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4776617024425322018866225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-13475950087 : Int) * (-13475950087 : Int) * (4776617024425322018866225 : Int) = (181601230747315307569 : Int) * 2185547305465 * 2185547305465 := rfl
  have hBridge8 : (q11EdgeS001G006082P06LogY * q11EdgeS001G006082P06LogY) = N3.frac (181601230747315307569) (4776617024425322018866225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G006082P06LogY ^ 2) = (q11EdgeS001G006082P06LogY * q11EdgeS001G006082P06LogY) := pow_two q11EdgeS001G006082P06LogY
  have hBridge10 : (q11EdgeS001G006082P06LogY ^ 2) = N3.frac (181601230747315307569) (4776617024425322018866225) := hBridge9.trans hBridge8
  have hInt11 : (520573059281424389534930295760894863581851962652454844330437963704452223117426092528236119687890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4776617024425322018866225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2486578137420824130562297942932311915566487346563477142958832302199701024614065824862950893602736451431414503564924306640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1087614903295691131342325335075351707971660463319714676088691219075536661266237121 : Int) * (181601230747315307569 : Int) * (2486578137420824130562297942932311915566487346563477142958832302199701024614065824862950893602736451431414503564924306640625 : Int) = (197512205017619829124905441481361446459751790714920976708167530416860408902146258503172193075400068849 : Int) * 520573059281424389534930295760894863581851962652454844330437963704452223117426092528236119687890625 * 4776617024425322018866225 := rfl
  have hBridge15 : (q11EdgeS001G006082P06LogP4 * (q11EdgeS001G006082P06LogY ^ 2)) = N3.frac (197512205017619829124905441481361446459751790714920976708167530416860408902146258503172193075400068849) (2486578137420824130562297942932311915566487346563477142958832302199701024614065824862950893602736451431414503564924306640625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2486578137420824130562297942932311915566487346563477142958832302199701024614065824862950893602736451431414503564924306640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2486578137420824130562297942932311915566487346563477142958832302199701024614065824862950893602736451431414503564924306640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (197512205017619829124905441481361446459751790714920976708167530416860408902146258503172193075400068849 : Int) * 2486578137420824130562297942932311915566487346563477142958832302199701024614065824862950893602736451431414503564924306640625 = (197512205017619829124905441481361446459751790714920976708167530416860408902146258503172193075400068849 : Int) * 2486578137420824130562297942932311915566487346563477142958832302199701024614065824862950893602736451431414503564924306640625 := rfl
  have hBridge19 : (q11EdgeS001G006082P06LogP4 * (q11EdgeS001G006082P06LogY ^ 2)) = q11EdgeS001G006082P06LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G006082P06LogY ^ 2) 4 q11EdgeS001G006082P06LogP4 q11EdgeS001G006082P06LogP5 q11EdgeS001G006082P06LogP4_exact hBridge19
theorem q11EdgeS001G006082P06LogP6_exact : (q11EdgeS001G006082P06LogY ^ 2) ^ (6 : Nat) = q11EdgeS001G006082P06LogP6 := by
  have hBridge1 : q11EdgeS001G006082P06LogP6 = N3.frac (35868459518815826882846599473500194870355431030460364380524262675958366142787909446120565961810844275373938729614210818081) (11877431463768116427630313428291866993874480340426418718165464071165277595736467038655431873120707643536572481784724720262884453468167983301025390625) := rfl
  have hBridge2 : q11EdgeS001G006082P06LogP5 = N3.frac (197512205017619829124905441481361446459751790714920976708167530416860408902146258503172193075400068849) (2486578137420824130562297942932311915566487346563477142958832302199701024614065824862950893602736451431414503564924306640625) := rfl
  have hBridge3 : q11EdgeS001G006082P06LogY = N3.frac (-13475950087) (2185547305465) := rfl
  have hInt4 : (2185547305465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2185547305465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4776617024425322018866225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-13475950087 : Int) * (-13475950087 : Int) * (4776617024425322018866225 : Int) = (181601230747315307569 : Int) * 2185547305465 * 2185547305465 := rfl
  have hBridge8 : (q11EdgeS001G006082P06LogY * q11EdgeS001G006082P06LogY) = N3.frac (181601230747315307569) (4776617024425322018866225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G006082P06LogY ^ 2) = (q11EdgeS001G006082P06LogY * q11EdgeS001G006082P06LogY) := pow_two q11EdgeS001G006082P06LogY
  have hBridge10 : (q11EdgeS001G006082P06LogY ^ 2) = N3.frac (181601230747315307569) (4776617024425322018866225) := hBridge9.trans hBridge8
  have hInt11 : (2486578137420824130562297942932311915566487346563477142958832302199701024614065824862950893602736451431414503564924306640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4776617024425322018866225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (11877431463768116427630313428291866993874480340426418718165464071165277595736467038655431873120707643536572481784724720262884453468167983301025390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (197512205017619829124905441481361446459751790714920976708167530416860408902146258503172193075400068849 : Int) * (181601230747315307569 : Int) * (11877431463768116427630313428291866993874480340426418718165464071165277595736467038655431873120707643536572481784724720262884453468167983301025390625 : Int) = (35868459518815826882846599473500194870355431030460364380524262675958366142787909446120565961810844275373938729614210818081 : Int) * 2486578137420824130562297942932311915566487346563477142958832302199701024614065824862950893602736451431414503564924306640625 * 4776617024425322018866225 := rfl
  have hBridge15 : (q11EdgeS001G006082P06LogP5 * (q11EdgeS001G006082P06LogY ^ 2)) = N3.frac (35868459518815826882846599473500194870355431030460364380524262675958366142787909446120565961810844275373938729614210818081) (11877431463768116427630313428291866993874480340426418718165464071165277595736467038655431873120707643536572481784724720262884453468167983301025390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (11877431463768116427630313428291866993874480340426418718165464071165277595736467038655431873120707643536572481784724720262884453468167983301025390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (11877431463768116427630313428291866993874480340426418718165464071165277595736467038655431873120707643536572481784724720262884453468167983301025390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (35868459518815826882846599473500194870355431030460364380524262675958366142787909446120565961810844275373938729614210818081 : Int) * 11877431463768116427630313428291866993874480340426418718165464071165277595736467038655431873120707643536572481784724720262884453468167983301025390625 = (35868459518815826882846599473500194870355431030460364380524262675958366142787909446120565961810844275373938729614210818081 : Int) * 11877431463768116427630313428291866993874480340426418718165464071165277595736467038655431873120707643536572481784724720262884453468167983301025390625 := rfl
  have hBridge19 : (q11EdgeS001G006082P06LogP5 * (q11EdgeS001G006082P06LogY ^ 2)) = q11EdgeS001G006082P06LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G006082P06LogY ^ 2) 5 q11EdgeS001G006082P06LogP5 q11EdgeS001G006082P06LogP6 q11EdgeS001G006082P06LogP5_exact hBridge19
def q11EdgeS001G006082P06LogPositive : QI := ⟨((748564170983 : Rat) / 1099511627776), ((748564170985 : Rat) / 1099511627776)⟩
theorem q11EdgeS001G006082P06LogPositive_exact : logPos q11EdgeS001G006082P06LogArgument q11EdgeS001G006082P06LogK = q11EdgeS001G006082P06LogPositive := by
  refine q11LogPos082_exact q11EdgeS001G006082P06LogArgument q11EdgeS001G006082P06LogK q11EdgeS001G006082P06LogDown q11EdgeS001G006082P06LogUp q11EdgeS001G006082P06LogY q11EdgeS001G006082P06LogH0 q11EdgeS001G006082P06LogP6 q11EdgeS001G006082P06LogPositive
    q11EdgeS001G006082P06LogDown_exact q11EdgeS001G006082P06LogUp_exact q11EdgeS001G006082P06LogY_exact q11EdgeS001G006082P06LogH0_exact q11EdgeS001G006082P06LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G006082P06LogDown = N3.frac (1086035677689) (1099511627776) := rfl
  have hBridge5 : q11EdgeS001G006082P06LogUp = N3.frac (543017838845) (549755813888) := rfl
  have hBridge6 : q11EdgeS001G006082P06LogY = N3.frac (-13475950087) (2185547305465) := rfl
  have hBridge7 : q11EdgeS001G006082P06LogH0 = N3.frac (1723220487710404794645959798681013713773073571493772577334247547834993274978678894239984663960516769542726893043105813684090812) (1723198649232631122479672474452092157487575731168489660070470785424392810057547616630024969266696360841970250970492544501953125) := rfl
  have hBridge8 : q11EdgeS001G006082P06LogP6 = N3.frac (35868459518815826882846599473500194870355431030460364380524262675958366142787909446120565961810844275373938729614210818081) (11877431463768116427630313428291866993874480340426418718165464071165277595736467038655431873120707643536572481784724720262884453468167983301025390625) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1086035677689 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1086035677688 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS001G006082P06LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (2185547305465 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2185547305464 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-13475950087 : Int) * 1 < (0 : Int) * 2185547305465 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 13475950086 rfl
  have hBridge16 : q11EdgeS001G006082P06LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS001G006082P06LogY) = N3.frac (13475950087) (2185547305465) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-13475950087) (2185547305465))
  have hInt18 : (2185547305465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1723198649232631122479672474452092157487575731168489660070470785424392810057547616630024969266696360841970250970492544501953125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3766132164611304639687746565774499067028829563470419792480731227098283902504992745111683895396497668400489420690249781860115252773486328125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-13475950087 : Int) * (1723220487710404794645959798681013713773073571493772577334247547834993274978678894239984663960516769542726893043105813684090812 : Int) * (3766132164611304639687746565774499067028829563470419792480731227098283902504992745111683895396497668400489420690249781860115252773486328125 : Int) = (-23222033281281211923214439083233909241368443894028905283485667470326514285593342767978385131177391725084269424521481484666329368487300644 : Int) * 2185547305465 * 1723198649232631122479672474452092157487575731168489660070470785424392810057547616630024969266696360841970250970492544501953125 := rfl
  have hBridge22 : (q11EdgeS001G006082P06LogY * q11EdgeS001G006082P06LogH0) = N3.frac (-23222033281281211923214439083233909241368443894028905283485667470326514285593342767978385131177391725084269424521481484666329368487300644) (3766132164611304639687746565774499067028829563470419792480731227098283902504992745111683895396497668400489420690249781860115252773486328125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (3766132164611304639687746565774499067028829563470419792480731227098283902504992745111683895396497668400489420690249781860115252773486328125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3766132164611304639687746565774499067028829563470419792480731227098283902504992745111683895396497668400489420690249781860115252773486328125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-23222033281281211923214439083233909241368443894028905283485667470326514285593342767978385131177391725084269424521481484666329368487300644 : Int) * (3766132164611304639687746565774499067028829563470419792480731227098283902504992745111683895396497668400489420690249781860115252773486328125 : Int) = (-46444066562562423846428878166467818482736887788057810566971334940653028571186685535956770262354783450168538849042962969332658736974601288 : Int) * 1 * 3766132164611304639687746565774499067028829563470419792480731227098283902504992745111683895396497668400489420690249781860115252773486328125 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS001G006082P06LogY * q11EdgeS001G006082P06LogH0)) = N3.frac (-46444066562562423846428878166467818482736887788057810566971334940653028571186685535956770262354783450168538849042962969332658736974601288) (3766132164611304639687746565774499067028829563470419792480731227098283902504992745111683895396497668400489420690249781860115252773486328125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2185547305465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (11877431463768116427630313428291866993874480340426418718165464071165277595736467038655431873120707643536572481784724720262884453468167983301025390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (25958688331483617633985833188356696406036540168446075338586369248756541452030569108572167126884840351025385710746272906567323003725993710053539158452017822265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (13475950087 : Int) * (35868459518815826882846599473500194870355431030460364380524262675958366142787909446120565961810844275373938729614210818081 : Int) * (25958688331483617633985833188356696406036540168446075338586369248756541452030569108572167126884840351025385710746272906567323003725993710053539158452017822265625 : Int) = (483361570173142120418873570982569105257683224515854847023777638713691997030280582722996562685554085590268881580877293750354993123047 : Int) * 2185547305465 * 11877431463768116427630313428291866993874480340426418718165464071165277595736467038655431873120707643536572481784724720262884453468167983301025390625 := rfl
  have hBridge32 : ((-q11EdgeS001G006082P06LogY) * q11EdgeS001G006082P06LogP6) = N3.frac (483361570173142120418873570982569105257683224515854847023777638713691997030280582722996562685554085590268881580877293750354993123047) (25958688331483617633985833188356696406036540168446075338586369248756541452030569108572167126884840351025385710746272906567323003725993710053539158452017822265625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (2185547305465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (2185547305465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (4776617024425322018866225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-13475950087 : Int) * (-13475950087 : Int) * (4776617024425322018866225 : Int) = (181601230747315307569 : Int) * 2185547305465 * 2185547305465 := rfl
  have hBridge37 : (q11EdgeS001G006082P06LogY * q11EdgeS001G006082P06LogY) = N3.frac (181601230747315307569) (4776617024425322018866225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS001G006082P06LogY ^ 2) = (q11EdgeS001G006082P06LogY * q11EdgeS001G006082P06LogY) := pow_two q11EdgeS001G006082P06LogY
  have hBridge39 : (q11EdgeS001G006082P06LogY ^ 2) = N3.frac (181601230747315307569) (4776617024425322018866225) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (4776617024425322018866225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (4776617024425322018866225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 4776617024425322018866225 - (181601230747315307569 : Int) * 1) * (4776617024425322018866225 : Int) = (4776435423194574703558656 : Int) * 1 * 4776617024425322018866225 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS001G006082P06LogY ^ 2)) = N3.frac (4776435423194574703558656) (4776617024425322018866225) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (25958688331483617633985833188356696406036540168446075338586369248756541452030569108572167126884840351025385710746272906567323003725993710053539158452017822265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (4776617024425322018866225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (25957701413393790125167053964032864472440395029696926500757875998660738074688478078867050303586649229833730012781387711858684773905134181603848119910400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (4776435423194574703558656 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (483361570173142120418873570982569105257683224515854847023777638713691997030280582722996562685554085590268881580877293750354993123047 : Int) * 4776617024425322018866225 * (25957701413393790125167053964032864472440395029696926500757875998660738074688478078867050303586649229833730012781387711858684773905134181603848119910400000000000 : Int) = (483361570173142120418873570982569105257683224515854847023777638713691997030280582722996562685554085590268881580877293750354993123047 : Int) * 25958688331483617633985833188356696406036540168446075338586369248756541452030569108572167126884840351025385710746272906567323003725993710053539158452017822265625 * (4776435423194574703558656 : Int) := rfl
  have hBridge50 : (((-q11EdgeS001G006082P06LogY) * q11EdgeS001G006082P06LogP6) / ((1 : Rat) - (q11EdgeS001G006082P06LogY ^ 2))) = N3.frac (483361570173142120418873570982569105257683224515854847023777638713691997030280582722996562685554085590268881580877293750354993123047) (25957701413393790125167053964032864472440395029696926500757875998660738074688478078867050303586649229833730012781387711858684773905134181603848119910400000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (25957701413393790125167053964032864472440395029696926500757875998660738074688478078867050303586649229833730012781387711858684773905134181603848119910400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (12978850706696895062583526982016432236220197514848463250378937999330369037344239039433525151793324614916865006390693855929342386952567090801924059955200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (483361570173142120418873570982569105257683224515854847023777638713691997030280582722996562685554085590268881580877293750354993123047 : Int) * (12978850706696895062583526982016432236220197514848463250378937999330369037344239039433525151793324614916865006390693855929342386952567090801924059955200000000000 : Int) = (483361570173142120418873570982569105257683224515854847023777638713691997030280582722996562685554085590268881580877293750354993123047 : Int) * 1 * 25957701413393790125167053964032864472440395029696926500757875998660738074688478078867050303586649229833730012781387711858684773905134181603848119910400000000000 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS001G006082P06LogY) * q11EdgeS001G006082P06LogP6) / ((1 : Rat) - (q11EdgeS001G006082P06LogY ^ 2)))) = N3.frac (483361570173142120418873570982569105257683224515854847023777638713691997030280582722996562685554085590268881580877293750354993123047) (12978850706696895062583526982016432236220197514848463250378937999330369037344239039433525151793324614916865006390693855929342386952567090801924059955200000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge61 : (q11EdgeS001G006082P06LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS001G006082P06LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge62 : (q11EdgeS001G006082P06LogK : Rat) = N3.frac (1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS001G006082P06LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((543017838845 : Int) * 1099511627776 - (1086035677689 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS001G006082P06LogUp - q11EdgeS001G006082P06LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1086035677689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1086035677689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (1086035677689 : Int) = (1 : Int) * 1099511627776 * (1086035677689 : Int) := rfl
  have hBridge77 : ((q11EdgeS001G006082P06LogUp - q11EdgeS001G006082P06LogDown) / q11EdgeS001G006082P06LogDown) = N3.frac (1) (1086035677689) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (3766132164611304639687746565774499067028829563470419792480731227098283902504992745111683895396497668400489420690249781860115252773486328125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (12978850706696895062583526982016432236220197514848463250378937999330369037344239039433525151793324614916865006390693855929342386952567090801924059955200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (599622902649396551891358946569159169313373125185999002167506935569063049525303843621828862012851597209159163295250056143935618277208599595048891569930240000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-46444066562562423846428878166467818482736887788057810566971334940653028571186685535956770262354783450168538849042962969332658736974601288 : Int) * 12978850706696895062583526982016432236220197514848463250378937999330369037344239039433525151793324614916865006390693855929342386952567090801924059955200000000000 - (483361570173142120418873570982569105257683224515854847023777638713691997030280582722996562685554085590268881580877293750354993123047 : Int) * 3766132164611304639687746565774499067028829563470419792480731227098283902504992745111683895396497668400489420690249781860115252773486328125) * (599622902649396551891358946569159169313373125185999002167506935569063049525303843621828862012851597209159163295250056143935618277208599595048891569930240000000000 : Int) = (-7394569490887661579743062579428706842888926514050563277218130404843520364143833455591869565337985077942014381697520883580319602780581367231441597517044026323069 : Int) * 3766132164611304639687746565774499067028829563470419792480731227098283902504992745111683895396497668400489420690249781860115252773486328125 * 12978850706696895062583526982016432236220197514848463250378937999330369037344239039433525151793324614916865006390693855929342386952567090801924059955200000000000 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS001G006082P06LogY * q11EdgeS001G006082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS001G006082P06LogY) * q11EdgeS001G006082P06LogP6) / ((1 : Rat) - (q11EdgeS001G006082P06LogY ^ 2))))) = N3.frac (-7394569490887661579743062579428706842888926514050563277218130404843520364143833455591869565337985077942014381697520883580319602780581367231441597517044026323069) (599622902649396551891358946569159169313373125185999002167506935569063049525303843621828862012851597209159163295250056143935618277208599595048891569930240000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS001G006082P06LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (599622902649396551891358946569159169313373125185999002167506935569063049525303843621828862012851597209159163295250056143935618277208599595048891569930240000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (29278462043427566010320261062947225064129547128222607527710299588333156715102726739347112402971269394978474770275881647653106361191826152101996658688000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-7394569490887661579743062579428706842888926514050563277218130404843520364143833455591869565337985077942014381697520883580319602780581367231441597517044026323069 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 599622902649396551891358946569159169313373125185999002167506935569063049525303843621828862012851597209159163295250056143935618277208599595048891569930240000000000) * (29278462043427566010320261062947225064129547128222607527710299588333156715102726739347112402971269394978474770275881647653106361191826152101996658688000000000000000000000 : Int) = (19933220453110943301904886666010475011869980134136280594543441238292585564318034991858771888146658562562974358269035365487790543043245575106670377715272808484746197749271 : Int) * 599622902649396551891358946569159169313373125185999002167506935569063049525303843621828862012851597209159163295250056143935618277208599595048891569930240000000000 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS001G006082P06LogY * q11EdgeS001G006082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS001G006082P06LogY) * q11EdgeS001G006082P06LogP6) / ((1 : Rat) - (q11EdgeS001G006082P06LogY ^ 2))))) + ((q11EdgeS001G006082P06LogK : Rat) * L2.lo)) = N3.frac (19933220453110943301904886666010475011869980134136280594543441238292585564318034991858771888146658562562974358269035365487790543043245575106670377715272808484746197749271) (29278462043427566010320261062947225064129547128222607527710299588333156715102726739347112402971269394978474770275881647653106361191826152101996658688000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (3766132164611304639687746565774499067028829563470419792480731227098283902504992745111683895396497668400489420690249781860115252773486328125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (12978850706696895062583526982016432236220197514848463250378937999330369037344239039433525151793324614916865006390693855929342386952567090801924059955200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (2998114513246982759456794732845795846566865625929995010837534677845315247626519218109144310064257986045795816476250280719678091386042997975244457849651200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-46444066562562423846428878166467818482736887788057810566971334940653028571186685535956770262354783450168538849042962969332658736974601288 : Int) * 12978850706696895062583526982016432236220197514848463250378937999330369037344239039433525151793324614916865006390693855929342386952567090801924059955200000000000 + (483361570173142120418873570982569105257683224515854847023777638713691997030280582722996562685554085590268881580877293750354993123047 : Int) * 3766132164611304639687746565774499067028829563470419792480731227098283902504992745111683895396497668400489420690249781860115252773486328125) * (2998114513246982759456794732845795846566865625929995010837534677845315247626519218109144310064257986045795816476250280719678091386042997975244457849651200000000000 : Int) = (-36972847454438307898715312673830488794452972936733226592143725395167952094394227952974078740964222761720442690463192457175610471198683545791898274921213308767631 : Int) * 3766132164611304639687746565774499067028829563470419792480731227098283902504992745111683895396497668400489420690249781860115252773486328125 * 12978850706696895062583526982016432236220197514848463250378937999330369037344239039433525151793324614916865006390693855929342386952567090801924059955200000000000 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS001G006082P06LogY * q11EdgeS001G006082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS001G006082P06LogY) * q11EdgeS001G006082P06LogP6) / ((1 : Rat) - (q11EdgeS001G006082P06LogY ^ 2))))) = N3.frac (-36972847454438307898715312673830488794452972936733226592143725395167952094394227952974078740964222761720442690463192457175610471198683545791898274921213308767631) (2998114513246982759456794732845795846566865625929995010837534677845315247626519218109144310064257986045795816476250280719678091386042997975244457849651200000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (2998114513246982759456794732845795846566865625929995010837534677845315247626519218109144310064257986045795816476250280719678091386042997975244457849651200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1086035677689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (2998114513246982759456794732845795846566865625929995010837534677845315247626519218109144310064257986045795816476250280719678091386042997975244457849651200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-36972847454438307898715312673830488794452972936733226592143725395167952094394227952974078740964222761720442690463192457175610471198683545791898274921213308767631 : Int) * 1086035677689 + (1 : Int) * 2998114513246982759456794732845795846566865625929995010837534677845315247626519218109144310064257986045795816476250280719678091386042997975244457849651200000000000) * (2998114513246982759456794732845795846566865625929995010837534677845315247626519218109144310064257986045795816476250280719678091386042997975244457849651200000000000 : Int) = (-36972847451677703827561095376021091861855590723839985441976103546063594149979835916454450569534343943891264247588251923030141277101987386653270507420413308767631 : Int) * 2998114513246982759456794732845795846566865625929995010837534677845315247626519218109144310064257986045795816476250280719678091386042997975244457849651200000000000 * 1086035677689 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS001G006082P06LogY * q11EdgeS001G006082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS001G006082P06LogY) * q11EdgeS001G006082P06LogP6) / ((1 : Rat) - (q11EdgeS001G006082P06LogY ^ 2))))) + ((q11EdgeS001G006082P06LogUp - q11EdgeS001G006082P06LogDown) / q11EdgeS001G006082P06LogDown)) = N3.frac (-36972847451677703827561095376021091861855590723839985441976103546063594149979835916454450569534343943891264247588251923030141277101987386653270507420413308767631) (2998114513246982759456794732845795846566865625929995010837534677845315247626519218109144310064257986045795816476250280719678091386042997975244457849651200000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS001G006082P06LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (2998114513246982759456794732845795846566865625929995010837534677845315247626519218109144310064257986045795816476250280719678091386042997975244457849651200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (29278462043427566010320261062947225064129547128222607527710299588333156715102726739347112402971269394978474770275881647653106361191826152101996658688000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-36972847451677703827561095376021091861855590723839985441976103546063594149979835916454450569534343943891264247588251923030141277101987386653270507420413308767631 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 2998114513246982759456794732845795846566865625929995010837534677845315247626519218109144310064257986045795816476250280719678091386042997975244457849651200000000000) * (29278462043427566010320261062947225064129547128222607527710299588333156715102726739347112402971269394978474770275881647653106361191826152101996658688000000000000000000000 : Int) = (19933220453137902326066530533533613928979802756980603121796189422902780903005309074274301307138671264359145764235476874090498087508842935753385373531199076266220401439209 : Int) * 2998114513246982759456794732845795846566865625929995010837534677845315247626519218109144310064257986045795816476250280719678091386042997975244457849651200000000000 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS001G006082P06LogY * q11EdgeS001G006082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS001G006082P06LogY) * q11EdgeS001G006082P06LogP6) / ((1 : Rat) - (q11EdgeS001G006082P06LogY ^ 2))))) + ((q11EdgeS001G006082P06LogUp - q11EdgeS001G006082P06LogDown) / q11EdgeS001G006082P06LogDown)) + ((q11EdgeS001G006082P06LogK : Rat) * L2.hi)) = N3.frac (19933220453137902326066530533533613928979802756980603121796189422902780903005309074274301307138671264359145764235476874090498087508842935753385373531199076266220401439209) (29278462043427566010320261062947225064129547128222607527710299588333156715102726739347112402971269394978474770275881647653106361191826152101996658688000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (29278462043427566010320261062947225064129547128222607527710299588333156715102726739347112402971269394978474770275881647653106361191826152101996658688000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (748564170983 : Int) * 29278462043427566010320261062947225064129547128222607527710299588333156715102726739347112402971269394978474770275881647653106361191826152101996658688000000000000000000000 ≤ (19933220453110943301904886666010475011869980134136280594543441238292585564318034991858771888146658562562974358269035365487790543043245575106670377715272808484746197749271 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 22281458671391094760751123357681322399780094065704527928510221522790039930207264035296255319682321627189364669920001404934827663554420167381637062670395953527744727351296 rfl
  have hInt115 : (19933220453110943301904886666010475011869980134136280594543441238292585564318034991858771888146658562562974358269035365487790543043245575106670377715272808484746197749271 : Int) * 1099511627776 < ((748564170983 : Int)+1) * 29278462043427566010320261062947225064129547128222607527710299588333156715102726739347112402971269394978474770275881647653106361191826152101996658688000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6997003372036471249569137705265902664349453062518079599200078065543116784895462704050857083288947767789110100355880242718278697637405984720359596017604046472255272648703 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS001G006082P06LogY * q11EdgeS001G006082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS001G006082P06LogY) * q11EdgeS001G006082P06LogP6) / ((1 : Rat) - (q11EdgeS001G006082P06LogY ^ 2))))) + ((q11EdgeS001G006082P06LogK : Rat) * L2.lo))) = N3.frac (748564170983) 1099511627776 := root129_rdn_cert (748564170983 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (29278462043427566010320261062947225064129547128222607527710299588333156715102726739347112402971269394978474770275881647653106361191826152101996658688000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((748564170985 : Int)-1) * 29278462043427566010320261062947225064129547128222607527710299588333156715102726739347112402971269394978474770275881647653106361191826152101996658688000000000000000000000 < (19933220453137902326066530533533613928979802756980603121796189422902780903005309074274301307138671264359145764235476874090498087508842935753385373531199076266220401439209 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 22644757167185091274805434391129106737841331917097198230984750819829236588060066792672557811087153771079511453700199253526575339241523131997760357587561909604860699869183 rfl
  have hInt119 : (19933220453137902326066530533533613928979802756980603121796189422902780903005309074274301307138671264359145764235476874090498087508842935753385373531199076266220401439209 : Int) * 1099511627776 ≤ (748564170985 : Int) * 29278462043427566010320261062947225064129547128222607527710299588333156715102726739347112402971269394978474770275881647653106361191826152101996658688000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6633704876242474735514826671818118326288215211125409296725548768503920127042659946674554591884115623898963316575682394126531021950303020104236301100438090395139300130816 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS001G006082P06LogY * q11EdgeS001G006082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS001G006082P06LogY) * q11EdgeS001G006082P06LogP6) / ((1 : Rat) - (q11EdgeS001G006082P06LogY ^ 2))))) + ((q11EdgeS001G006082P06LogUp - q11EdgeS001G006082P06LogDown) / q11EdgeS001G006082P06LogDown)) + ((q11EdgeS001G006082P06LogK : Rat) * L2.hi))) = N3.frac (748564170985) 1099511627776 := root129_rup_cert (748564170985 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS001G006082P06LogPositive.lo = N3.frac (748564170983) (1099511627776) := rfl
  have hBridge122 : q11EdgeS001G006082P06LogPositive.hi = N3.frac (748564170985) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (748564170983 : Int) * 1099511627776 = (748564170983 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS001G006082P06LogY * q11EdgeS001G006082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS001G006082P06LogY) * q11EdgeS001G006082P06LogP6) / ((1 : Rat) - (q11EdgeS001G006082P06LogY ^ 2))))) + ((q11EdgeS001G006082P06LogK : Rat) * L2.lo))) = q11EdgeS001G006082P06LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (748564170985 : Int) * 1099511627776 = (748564170985 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS001G006082P06LogY * q11EdgeS001G006082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS001G006082P06LogY) * q11EdgeS001G006082P06LogP6) / ((1 : Rat) - (q11EdgeS001G006082P06LogY ^ 2))))) + ((q11EdgeS001G006082P06LogUp - q11EdgeS001G006082P06LogDown) / q11EdgeS001G006082P06LogDown)) + ((q11EdgeS001G006082P06LogK : Rat) * L2.hi))) = q11EdgeS001G006082P06LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS001G006082P06LogValue : QI := ⟨((748564170983 : Rat) / 1099511627776), ((748564170985 : Rat) / 1099511627776)⟩
theorem q11EdgeS001G006082P06LogValue_exact : logI q11EdgeS001G006082P06LogArgument = q11EdgeS001G006082P06LogValue := by
  refine q11LogI082_exact q11EdgeS001G006082P06LogArgument q11EdgeS001G006082P06LogK q11EdgeS001G006082P06LogPositive q11EdgeS001G006082P06LogValue q11EdgeS001G006082P06LogK_exact q11EdgeS001G006082P06LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G006082P06LogArgument = N3.frac (49513012008339614304572222624950568710107121) (25063694290973776644765473509653828025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (25063694290973776644765473509653828025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25063694290973776644765473509653828024999999 rfl
  have hInt7 : (0 : Int) * 25063694290973776644765473509653828025000000 < (49513012008339614304572222624950568710107121 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 49513012008339614304572222624950568710107120 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS001G006082P06LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G006082P06LogPositive.lo = N3.frac (748564170983) (1099511627776) := rfl
  have hBridge10 : q11EdgeS001G006082P06LogPositive.hi = N3.frac (748564170985) (1099511627776) := rfl
  have hBridge11 : q11EdgeS001G006082P06LogValue.lo = N3.frac (748564170983) (1099511627776) := rfl
  have hBridge12 : q11EdgeS001G006082P06LogValue.hi = N3.frac (748564170985) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (748564170983 : Int) * 1099511627776 = (748564170983 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS001G006082P06LogPositive.lo = q11EdgeS001G006082P06LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (748564170985 : Int) * 1099511627776 = (748564170985 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS001G006082P06LogPositive.hi = q11EdgeS001G006082P06LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS001G006082P06AtanMagnitude : Rat := ((7024678543035788524761 : Rat) / 408538095350000000000)
def q11EdgeS001G006082P06AtanReduced : Rat := ((408538095350000000000 : Rat) / 7024678543035788524761)
def q11EdgeS001G006082P06AtanRatio : Rat := ((408538095350000000000 : Rat) / 7024678543035788524761)
def q11EdgeS001G006082P06AtanDown : Rat := ((63944902741 : Rat) / 1099511627776)
def q11EdgeS001G006082P06AtanUp : Rat := ((31972451371 : Rat) / 549755813888)
def q11EdgeS001G006082P06AtanIndex : Nat := 0
theorem q11EdgeS001G006082P06AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS001G006082P06AtanArgument = q11EdgeS001G006082P06AtanMagnitude := by
  have hBridge1 : q11EdgeS001G006082P06AtanArgument = N3.frac (7024678543035788524761) (408538095350000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (408538095350000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 408538095349999999999 rfl
  have hInt5 : (0 : Int) * 408538095350000000000 ≤ (7024678543035788524761 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7024678543035788524761 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS001G006082P06AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS001G006082P06AtanMagnitude = N3.frac (7024678543035788524761) (408538095350000000000) := rfl
  have hInt8 : (408538095350000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (408538095350000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (7024678543035788524761 : Int) * 408538095350000000000 = (7024678543035788524761 : Int) * 408538095350000000000 := rfl
  have hBridge11 : q11EdgeS001G006082P06AtanArgument = q11EdgeS001G006082P06AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS001G006082P06AtanReduced_exact : q11AtanPArg082 q11EdgeS001G006082P06AtanMagnitude = q11EdgeS001G006082P06AtanReduced := by
  have hBridge1 : q11EdgeS001G006082P06AtanMagnitude = N3.frac (7024678543035788524761) (408538095350000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (408538095350000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 408538095349999999999 rfl
  have hInt5 : (1 : Int) * 408538095350000000000 < (7024678543035788524761 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6616140447685788524760 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS001G006082P06AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (408538095350000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (7024678543035788524761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (7024678543035788524761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 408538095350000000000 * (7024678543035788524761 : Int) = (408538095350000000000 : Int) * 1 * (7024678543035788524761 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS001G006082P06AtanMagnitude) = N3.frac (408538095350000000000) (7024678543035788524761) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS001G006082P06AtanReduced = N3.frac (408538095350000000000) (7024678543035788524761) := rfl
  have hInt14 : (7024678543035788524761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7024678543035788524761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (408538095350000000000 : Int) * 7024678543035788524761 = (408538095350000000000 : Int) * 7024678543035788524761 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS001G006082P06AtanMagnitude) = q11EdgeS001G006082P06AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS001G006082P06AtanIndex_exact : atIdx q11EdgeS001G006082P06AtanReduced = q11EdgeS001G006082P06AtanIndex := by
  have hBridge1 : q11EdgeS001G006082P06AtanReduced = N3.frac (408538095350000000000) (7024678543035788524761) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (7024678543035788524761 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7024678543035788524760 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (408538095350000000000 : Int) * 8 < (1 : Int) * 7024678543035788524761 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3756373780235788524760 rfl
  have hBridge13 : q11EdgeS001G006082P06AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS001G006082P06AtanIndex]
theorem q11EdgeS001G006082P06AtanRatio_exact : (q11EdgeS001G006082P06AtanReduced - (q11EdgeS001G006082P06AtanIndex : Rat) / 4) / (1 + q11EdgeS001G006082P06AtanReduced * ((q11EdgeS001G006082P06AtanIndex : Rat) / 4)) = q11EdgeS001G006082P06AtanRatio := by
  have hBridge1 : q11EdgeS001G006082P06AtanReduced = N3.frac (408538095350000000000) (7024678543035788524761) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS001G006082P06AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS001G006082P06AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS001G006082P06AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS001G006082P06AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (7024678543035788524761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7024678543035788524761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((408538095350000000000 : Int) * 1 - (0 : Int) * 7024678543035788524761) * (7024678543035788524761 : Int) = (408538095350000000000 : Int) * 7024678543035788524761 * 1 := rfl
  have hBridge16 : (q11EdgeS001G006082P06AtanReduced - ((q11EdgeS001G006082P06AtanIndex : Rat) / (4 : Rat))) = N3.frac (408538095350000000000) (7024678543035788524761) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (7024678543035788524761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (408538095350000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 7024678543035788524761 * 1 := rfl
  have hBridge22 : (q11EdgeS001G006082P06AtanReduced * ((q11EdgeS001G006082P06AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS001G006082P06AtanReduced * ((q11EdgeS001G006082P06AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (7024678543035788524761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (7024678543035788524761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (408538095350000000000 : Int) * 1 * (7024678543035788524761 : Int) = (408538095350000000000 : Int) * 7024678543035788524761 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS001G006082P06AtanReduced - ((q11EdgeS001G006082P06AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G006082P06AtanReduced * ((q11EdgeS001G006082P06AtanIndex : Rat) / (4 : Rat))))) = N3.frac (408538095350000000000) (7024678543035788524761) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS001G006082P06AtanRatio = N3.frac (408538095350000000000) (7024678543035788524761) := rfl
  have hInt35 : (7024678543035788524761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (7024678543035788524761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (408538095350000000000 : Int) * 7024678543035788524761 = (408538095350000000000 : Int) * 7024678543035788524761 := rfl
  have hBridge38 : ((q11EdgeS001G006082P06AtanReduced - ((q11EdgeS001G006082P06AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G006082P06AtanReduced * ((q11EdgeS001G006082P06AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS001G006082P06AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS001G006082P06AtanDown_exact : rdn q11EdgeS001G006082P06AtanRatio = q11EdgeS001G006082P06AtanDown := by
  have hBridge1 : q11EdgeS001G006082P06AtanRatio = N3.frac (408538095350000000000) (7024678543035788524761) := rfl
  have hInt2 : 0 < (7024678543035788524761 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (63944902741 : Int) * 7024678543035788524761 ≤ (408538095350000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5572116343513984730099 rfl
  have hInt4 : (408538095350000000000 : Int) * 1099511627776 < ((63944902741 : Int)+1) * 7024678543035788524761 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1452562199521803794661 rfl
  have hBridge5 : (rdn q11EdgeS001G006082P06AtanRatio) = N3.frac (63944902741) 1099511627776 := root129_rdn_cert (63944902741 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G006082P06AtanDown = N3.frac (63944902741) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (63944902741 : Int) * 1099511627776 = (63944902741 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS001G006082P06AtanRatio) = q11EdgeS001G006082P06AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS001G006082P06AtanUp_exact : rup q11EdgeS001G006082P06AtanRatio = q11EdgeS001G006082P06AtanUp := by
  have hBridge1 : q11EdgeS001G006082P06AtanRatio = N3.frac (408538095350000000000) (7024678543035788524761) := rfl
  have hInt2 : 0 < (7024678543035788524761 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((63944902742 : Int)-1) * 7024678543035788524761 < (408538095350000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5572116343513984730098 rfl
  have hInt4 : (408538095350000000000 : Int) * 1099511627776 ≤ (63944902742 : Int) * 7024678543035788524761 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1452562199521803794662 rfl
  have hBridge5 : (rup q11EdgeS001G006082P06AtanRatio) = N3.frac (63944902742) 1099511627776 := root129_rup_cert (63944902742 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G006082P06AtanUp = N3.frac (31972451371) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (63944902742 : Int) * 549755813888 = (31972451371 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS001G006082P06AtanRatio) = q11EdgeS001G006082P06AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS001G006082P06AtanH0 : Rat := ((8937428543050096683038624263914310562216126929323376371988627230350823030819789733613053271549498041993095506514029751468733 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS001G006082P06AtanH1 : Rat := ((2462070476992747333898580691047185047932763161038157439634565016757630566248757257908499436602240347 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS001G006082P06AtanH2 : Rat := ((1221474652280068731011175403139125659624922188343875757355554221588284076493 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS001G006082P06AtanH3 : Rat := ((144309086104004422595652476265443267332275019450255 : Rat) / (693 * 2 ^ 160))
def q11EdgeS001G006082P06AtanH4 : Rat := ((13261383460481917377950207 : Rat) / (99 * 2 ^ 80))
def q11EdgeS001G006082P06AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G006082P06AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G006082P06AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G006082P06AtanP1 : Rat := ((4088950586555949313081 : Rat) / (1 * 2 ^ 80))
def q11EdgeS001G006082P06AtanP2 : Rat := ((16719516899296241935326784469647235757712561 : Rat) / (1 * 2 ^ 160))
def q11EdgeS001G006082P06AtanP3 : Rat := ((68365278432309475384262146214929475717939849934401504835795310441 : Rat) / (1 * 2 ^ 240))
def q11EdgeS001G006082P06AtanP4 : Rat := ((279542245345852620288865035339441580391763746314271223637113807928091970965995097178721 : Rat) / (1 * 2 ^ 320))
def q11EdgeS001G006082P06AtanP5 : Rat := ((1143034428074091163676937309047978799245749816350224753687371788604441862478343541783594549966629781040149401 : Rat) / (1 * 2 ^ 400))
def q11EdgeS001G006082P06AtanP6 : Rat := ((4673811295127199120249959408736561248458609489086769699130373890146457443482652034555579780565779135238133740988407483167563614481 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS001G006082P06AtanH6_exact : hsum (-q11EdgeS001G006082P06AtanDown ^ 2) 6 0 = q11EdgeS001G006082P06AtanH6 := by
  have hBridge1 : q11EdgeS001G006082P06AtanDown = N3.frac (63944902741) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (63944902741 : Int) * (63944902741 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4088950586555949313081 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G006082P06AtanDown * q11EdgeS001G006082P06AtanDown) = N3.frac (4088950586555949313081) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G006082P06AtanDown ^ 2) = (q11EdgeS001G006082P06AtanDown * q11EdgeS001G006082P06AtanDown) := pow_two q11EdgeS001G006082P06AtanDown
  have hBridge8 : (q11EdgeS001G006082P06AtanDown ^ 2) = N3.frac (4088950586555949313081) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G006082P06AtanDown ^ 2)) = N3.frac (-4088950586555949313081) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4088950586555949313081) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G006082P06AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS001G006082P06AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS001G006082P06AtanH5_exact : hsum (-q11EdgeS001G006082P06AtanDown ^ 2) 5 1 = q11EdgeS001G006082P06AtanH5 := by
  have hBridge1 : q11EdgeS001G006082P06AtanDown = N3.frac (63944902741) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (63944902741 : Int) * (63944902741 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4088950586555949313081 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G006082P06AtanDown * q11EdgeS001G006082P06AtanDown) = N3.frac (4088950586555949313081) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G006082P06AtanDown ^ 2) = (q11EdgeS001G006082P06AtanDown * q11EdgeS001G006082P06AtanDown) := pow_two q11EdgeS001G006082P06AtanDown
  have hBridge8 : (q11EdgeS001G006082P06AtanDown ^ 2) = N3.frac (4088950586555949313081) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G006082P06AtanDown ^ 2)) = N3.frac (-4088950586555949313081) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4088950586555949313081) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G006082P06AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G006082P06AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-4088950586555949313081 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS001G006082P06AtanDown ^ 2)) * q11EdgeS001G006082P06AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G006082P06AtanDown ^ 2)) * q11EdgeS001G006082P06AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G006082P06AtanDown ^ 2)) * q11EdgeS001G006082P06AtanH6)) = q11EdgeS001G006082P06AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G006082P06AtanDown ^ 2) 5 0 q11EdgeS001G006082P06AtanH6 q11EdgeS001G006082P06AtanH5 q11EdgeS001G006082P06AtanH6_exact hBridge33
private theorem root158SharedFracBridge_358cc113315bcf93 : q11EdgeS001G006082P06AtanH4 = N3.frac (13261383460481917377950207) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS001G006082P06AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G006082P06AtanH4_exact : hsum (-q11EdgeS001G006082P06AtanDown ^ 2) 4 2 = q11EdgeS001G006082P06AtanH4 := by
  have hBridge1 : q11EdgeS001G006082P06AtanDown = N3.frac (63944902741) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (63944902741 : Int) * (63944902741 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4088950586555949313081 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G006082P06AtanDown * q11EdgeS001G006082P06AtanDown) = N3.frac (4088950586555949313081) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G006082P06AtanDown ^ 2) = (q11EdgeS001G006082P06AtanDown * q11EdgeS001G006082P06AtanDown) := pow_two q11EdgeS001G006082P06AtanDown
  have hBridge8 : (q11EdgeS001G006082P06AtanDown ^ 2) = N3.frac (4088950586555949313081) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G006082P06AtanDown ^ 2)) = N3.frac (-4088950586555949313081) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4088950586555949313081) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G006082P06AtanH4 = N3.frac (13261383460481917377950207) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_358cc113315bcf93
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G006082P06AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-4088950586555949313081 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-4088950586555949313081 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS001G006082P06AtanDown ^ 2)) * q11EdgeS001G006082P06AtanH5) = N3.frac (-4088950586555949313081) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-4088950586555949313081 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13261383460481917377950207 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G006082P06AtanDown ^ 2)) * q11EdgeS001G006082P06AtanH5)) = N3.frac (13261383460481917377950207) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13261383460481917377950207 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13261383460481917377950207 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G006082P06AtanDown ^ 2)) * q11EdgeS001G006082P06AtanH5)) = q11EdgeS001G006082P06AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G006082P06AtanDown ^ 2) 4 1 q11EdgeS001G006082P06AtanH5 q11EdgeS001G006082P06AtanH4 q11EdgeS001G006082P06AtanH5_exact hBridge33
private theorem root158SharedFracBridge_ccf906a58c397c67 : q11EdgeS001G006082P06AtanH3 = N3.frac (144309086104004422595652476265443267332275019450255) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS001G006082P06AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G006082P06AtanH3_exact : hsum (-q11EdgeS001G006082P06AtanDown ^ 2) 3 3 = q11EdgeS001G006082P06AtanH3 := by
  have hBridge1 : q11EdgeS001G006082P06AtanDown = N3.frac (63944902741) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (63944902741 : Int) * (63944902741 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4088950586555949313081 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G006082P06AtanDown * q11EdgeS001G006082P06AtanDown) = N3.frac (4088950586555949313081) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G006082P06AtanDown ^ 2) = (q11EdgeS001G006082P06AtanDown * q11EdgeS001G006082P06AtanDown) := pow_two q11EdgeS001G006082P06AtanDown
  have hBridge8 : (q11EdgeS001G006082P06AtanDown ^ 2) = N3.frac (4088950586555949313081) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G006082P06AtanDown ^ 2)) = N3.frac (-4088950586555949313081) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4088950586555949313081) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G006082P06AtanH3 = N3.frac (144309086104004422595652476265443267332275019450255) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_ccf906a58c397c67
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G006082P06AtanH4 = N3.frac (13261383460481917377950207) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_358cc113315bcf93
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-4088950586555949313081 : Int) * (13261383460481917377950207 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-54225141679280900930331739066964516237471757767 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G006082P06AtanDown ^ 2)) * q11EdgeS001G006082P06AtanH4) = N3.frac (-54225141679280900930331739066964516237471757767) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-54225141679280900930331739066964516237471757767 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144309086104004422595652476265443267332275019450255 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G006082P06AtanDown ^ 2)) * q11EdgeS001G006082P06AtanH4)) = N3.frac (144309086104004422595652476265443267332275019450255) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144309086104004422595652476265443267332275019450255 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144309086104004422595652476265443267332275019450255 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G006082P06AtanDown ^ 2)) * q11EdgeS001G006082P06AtanH4)) = q11EdgeS001G006082P06AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G006082P06AtanDown ^ 2) 3 2 q11EdgeS001G006082P06AtanH4 q11EdgeS001G006082P06AtanH3 q11EdgeS001G006082P06AtanH4_exact hBridge33
private theorem root158SharedFracBridge_14d303e4371670b1 : q11EdgeS001G006082P06AtanH2 = N3.frac (1221474652280068731011175403139125659624922188343875757355554221588284076493) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS001G006082P06AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G006082P06AtanH2_exact : hsum (-q11EdgeS001G006082P06AtanDown ^ 2) 2 4 = q11EdgeS001G006082P06AtanH2 := by
  have hBridge1 : q11EdgeS001G006082P06AtanDown = N3.frac (63944902741) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (63944902741 : Int) * (63944902741 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4088950586555949313081 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G006082P06AtanDown * q11EdgeS001G006082P06AtanDown) = N3.frac (4088950586555949313081) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G006082P06AtanDown ^ 2) = (q11EdgeS001G006082P06AtanDown * q11EdgeS001G006082P06AtanDown) := pow_two q11EdgeS001G006082P06AtanDown
  have hBridge8 : (q11EdgeS001G006082P06AtanDown ^ 2) = N3.frac (4088950586555949313081) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G006082P06AtanDown ^ 2)) = N3.frac (-4088950586555949313081) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4088950586555949313081) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G006082P06AtanH2 = N3.frac (1221474652280068731011175403139125659624922188343875757355554221588284076493) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_14d303e4371670b1
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G006082P06AtanH3 = N3.frac (144309086104004422595652476265443267332275019450255) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_ccf906a58c397c67
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-4088950586555949313081 : Int) * (144309086104004422595652476265443267332275019450255 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-590072722270321878009952975143374368704830438185636124543775181500285655 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G006082P06AtanDown ^ 2)) * q11EdgeS001G006082P06AtanH3) = N3.frac (-590072722270321878009952975143374368704830438185636124543775181500285655) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-590072722270321878009952975143374368704830438185636124543775181500285655 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1221474652280068731011175403139125659624922188343875757355554221588284076493 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G006082P06AtanDown ^ 2)) * q11EdgeS001G006082P06AtanH3)) = N3.frac (1221474652280068731011175403139125659624922188343875757355554221588284076493) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1221474652280068731011175403139125659624922188343875757355554221588284076493 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1221474652280068731011175403139125659624922188343875757355554221588284076493 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G006082P06AtanDown ^ 2)) * q11EdgeS001G006082P06AtanH3)) = q11EdgeS001G006082P06AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G006082P06AtanDown ^ 2) 2 3 q11EdgeS001G006082P06AtanH3 q11EdgeS001G006082P06AtanH2 q11EdgeS001G006082P06AtanH3_exact hBridge33
private theorem root158SharedFracBridge_9a52492d52b37698 : q11EdgeS001G006082P06AtanH1 = N3.frac (2462070476992747333898580691047185047932763161038157439634565016757630566248757257908499436602240347) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS001G006082P06AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G006082P06AtanH1_exact : hsum (-q11EdgeS001G006082P06AtanDown ^ 2) 1 5 = q11EdgeS001G006082P06AtanH1 := by
  have hBridge1 : q11EdgeS001G006082P06AtanDown = N3.frac (63944902741) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (63944902741 : Int) * (63944902741 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4088950586555949313081 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G006082P06AtanDown * q11EdgeS001G006082P06AtanDown) = N3.frac (4088950586555949313081) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G006082P06AtanDown ^ 2) = (q11EdgeS001G006082P06AtanDown * q11EdgeS001G006082P06AtanDown) := pow_two q11EdgeS001G006082P06AtanDown
  have hBridge8 : (q11EdgeS001G006082P06AtanDown ^ 2) = N3.frac (4088950586555949313081) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G006082P06AtanDown ^ 2)) = N3.frac (-4088950586555949313081) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4088950586555949313081) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G006082P06AtanH1 = N3.frac (2462070476992747333898580691047185047932763161038157439634565016757630566248757257908499436602240347) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_9a52492d52b37698
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G006082P06AtanH2 = N3.frac (1221474652280068731011175403139125659624922188343875757355554221588284076493) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_14d303e4371670b1
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-4088950586555949313081 : Int) * (1221474652280068731011175403139125659624922188343875757355554221588284076493 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-4994549495903811267669379578647644433360562283776509654268040277033217027882577368021773809504933 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G006082P06AtanDown ^ 2)) * q11EdgeS001G006082P06AtanH2) = N3.frac (-4994549495903811267669379578647644433360562283776509654268040277033217027882577368021773809504933) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-4994549495903811267669379578647644433360562283776509654268040277033217027882577368021773809504933 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2462070476992747333898580691047185047932763161038157439634565016757630566248757257908499436602240347 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G006082P06AtanDown ^ 2)) * q11EdgeS001G006082P06AtanH2)) = N3.frac (2462070476992747333898580691047185047932763161038157439634565016757630566248757257908499436602240347) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2462070476992747333898580691047185047932763161038157439634565016757630566248757257908499436602240347 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2462070476992747333898580691047185047932763161038157439634565016757630566248757257908499436602240347 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G006082P06AtanDown ^ 2)) * q11EdgeS001G006082P06AtanH2)) = q11EdgeS001G006082P06AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G006082P06AtanDown ^ 2) 1 4 q11EdgeS001G006082P06AtanH2 q11EdgeS001G006082P06AtanH1 q11EdgeS001G006082P06AtanH2_exact hBridge33
private theorem root158SharedFracBridge_f9709bc4bd7b6b44 : q11EdgeS001G006082P06AtanH0 = N3.frac (8937428543050096683038624263914310562216126929323376371988627230350823030819789733613053271549498041993095506514029751468733) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS001G006082P06AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G006082P06AtanH0_exact : hsum (-q11EdgeS001G006082P06AtanDown ^ 2) 0 6 = q11EdgeS001G006082P06AtanH0 := by
  have hBridge1 : q11EdgeS001G006082P06AtanDown = N3.frac (63944902741) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (63944902741 : Int) * (63944902741 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4088950586555949313081 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G006082P06AtanDown * q11EdgeS001G006082P06AtanDown) = N3.frac (4088950586555949313081) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G006082P06AtanDown ^ 2) = (q11EdgeS001G006082P06AtanDown * q11EdgeS001G006082P06AtanDown) := pow_two q11EdgeS001G006082P06AtanDown
  have hBridge8 : (q11EdgeS001G006082P06AtanDown ^ 2) = N3.frac (4088950586555949313081) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G006082P06AtanDown ^ 2)) = N3.frac (-4088950586555949313081) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4088950586555949313081) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G006082P06AtanH0 = N3.frac (8937428543050096683038624263914310562216126929323376371988627230350823030819789733613053271549498041993095506514029751468733) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_f9709bc4bd7b6b44
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G006082P06AtanH1 = N3.frac (2462070476992747333898580691047185047932763161038157439634565016757630566248757257908499436602240347) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_9a52492d52b37698
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-4088950586555949313081 : Int) * (2462070476992747333898580691047185047932763161038157439634565016757630566248757257908499436602240347 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-10067284521041580119135667076125582336303642829883099969607440062520979468565005778667877566179543932308984371540313079107 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G006082P06AtanDown ^ 2)) * q11EdgeS001G006082P06AtanH1) = N3.frac (-10067284521041580119135667076125582336303642829883099969607440062520979468565005778667877566179543932308984371540313079107) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-10067284521041580119135667076125582336303642829883099969607440062520979468565005778667877566179543932308984371540313079107 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8937428543050096683038624263914310562216126929323376371988627230350823030819789733613053271549498041993095506514029751468733 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G006082P06AtanDown ^ 2)) * q11EdgeS001G006082P06AtanH1)) = N3.frac (8937428543050096683038624263914310562216126929323376371988627230350823030819789733613053271549498041993095506514029751468733) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8937428543050096683038624263914310562216126929323376371988627230350823030819789733613053271549498041993095506514029751468733 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8937428543050096683038624263914310562216126929323376371988627230350823030819789733613053271549498041993095506514029751468733 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G006082P06AtanDown ^ 2)) * q11EdgeS001G006082P06AtanH1)) = q11EdgeS001G006082P06AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G006082P06AtanDown ^ 2) 0 5 q11EdgeS001G006082P06AtanH1 q11EdgeS001G006082P06AtanH0 q11EdgeS001G006082P06AtanH1_exact hBridge33
theorem q11EdgeS001G006082P06AtanP0_exact : (q11EdgeS001G006082P06AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS001G006082P06AtanP0 := by
  have hBridge1 : q11EdgeS001G006082P06AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G006082P06AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_cc4709066991adc8 : q11EdgeS001G006082P06AtanP1 = N3.frac (4088950586555949313081) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS001G006082P06AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G006082P06AtanP1_exact : (q11EdgeS001G006082P06AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS001G006082P06AtanP1 := by
  have hBridge1 : q11EdgeS001G006082P06AtanP1 = N3.frac (4088950586555949313081) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_cc4709066991adc8
  have hBridge2 : q11EdgeS001G006082P06AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G006082P06AtanDown = N3.frac (63944902741) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (63944902741 : Int) * (63944902741 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4088950586555949313081 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G006082P06AtanDown * q11EdgeS001G006082P06AtanDown) = N3.frac (4088950586555949313081) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G006082P06AtanDown ^ 2) = (q11EdgeS001G006082P06AtanDown * q11EdgeS001G006082P06AtanDown) := pow_two q11EdgeS001G006082P06AtanDown
  have hBridge10 : (q11EdgeS001G006082P06AtanDown ^ 2) = N3.frac (4088950586555949313081) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (4088950586555949313081 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4088950586555949313081 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G006082P06AtanP0 * (q11EdgeS001G006082P06AtanDown ^ 2)) = N3.frac (4088950586555949313081) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4088950586555949313081 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (4088950586555949313081 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G006082P06AtanP0 * (q11EdgeS001G006082P06AtanDown ^ 2)) = q11EdgeS001G006082P06AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G006082P06AtanDown ^ 2) 0 q11EdgeS001G006082P06AtanP0 q11EdgeS001G006082P06AtanP1 q11EdgeS001G006082P06AtanP0_exact hBridge19
private theorem root158SharedFracBridge_8e1dc0b072d1c36e : q11EdgeS001G006082P06AtanP2 = N3.frac (16719516899296241935326784469647235757712561) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS001G006082P06AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G006082P06AtanP2_exact : (q11EdgeS001G006082P06AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS001G006082P06AtanP2 := by
  have hBridge1 : q11EdgeS001G006082P06AtanP2 = N3.frac (16719516899296241935326784469647235757712561) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_8e1dc0b072d1c36e
  have hBridge2 : q11EdgeS001G006082P06AtanP1 = N3.frac (4088950586555949313081) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_cc4709066991adc8
  have hBridge3 : q11EdgeS001G006082P06AtanDown = N3.frac (63944902741) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (63944902741 : Int) * (63944902741 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4088950586555949313081 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G006082P06AtanDown * q11EdgeS001G006082P06AtanDown) = N3.frac (4088950586555949313081) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G006082P06AtanDown ^ 2) = (q11EdgeS001G006082P06AtanDown * q11EdgeS001G006082P06AtanDown) := pow_two q11EdgeS001G006082P06AtanDown
  have hBridge10 : (q11EdgeS001G006082P06AtanDown ^ 2) = N3.frac (4088950586555949313081) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (4088950586555949313081 : Int) * (4088950586555949313081 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (16719516899296241935326784469647235757712561 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G006082P06AtanP1 * (q11EdgeS001G006082P06AtanDown ^ 2)) = N3.frac (16719516899296241935326784469647235757712561) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (16719516899296241935326784469647235757712561 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (16719516899296241935326784469647235757712561 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G006082P06AtanP1 * (q11EdgeS001G006082P06AtanDown ^ 2)) = q11EdgeS001G006082P06AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G006082P06AtanDown ^ 2) 1 q11EdgeS001G006082P06AtanP1 q11EdgeS001G006082P06AtanP2 q11EdgeS001G006082P06AtanP1_exact hBridge19
private theorem root158SharedFracBridge_44b563533da9381c : q11EdgeS001G006082P06AtanP3 = N3.frac (68365278432309475384262146214929475717939849934401504835795310441) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS001G006082P06AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G006082P06AtanP3_exact : (q11EdgeS001G006082P06AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS001G006082P06AtanP3 := by
  have hBridge1 : q11EdgeS001G006082P06AtanP3 = N3.frac (68365278432309475384262146214929475717939849934401504835795310441) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_44b563533da9381c
  have hBridge2 : q11EdgeS001G006082P06AtanP2 = N3.frac (16719516899296241935326784469647235757712561) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_8e1dc0b072d1c36e
  have hBridge3 : q11EdgeS001G006082P06AtanDown = N3.frac (63944902741) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (63944902741 : Int) * (63944902741 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4088950586555949313081 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G006082P06AtanDown * q11EdgeS001G006082P06AtanDown) = N3.frac (4088950586555949313081) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G006082P06AtanDown ^ 2) = (q11EdgeS001G006082P06AtanDown * q11EdgeS001G006082P06AtanDown) := pow_two q11EdgeS001G006082P06AtanDown
  have hBridge10 : (q11EdgeS001G006082P06AtanDown ^ 2) = N3.frac (4088950586555949313081) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (16719516899296241935326784469647235757712561 : Int) * (4088950586555949313081 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (68365278432309475384262146214929475717939849934401504835795310441 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G006082P06AtanP2 * (q11EdgeS001G006082P06AtanDown ^ 2)) = N3.frac (68365278432309475384262146214929475717939849934401504835795310441) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (68365278432309475384262146214929475717939849934401504835795310441 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (68365278432309475384262146214929475717939849934401504835795310441 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G006082P06AtanP2 * (q11EdgeS001G006082P06AtanDown ^ 2)) = q11EdgeS001G006082P06AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G006082P06AtanDown ^ 2) 2 q11EdgeS001G006082P06AtanP2 q11EdgeS001G006082P06AtanP3 q11EdgeS001G006082P06AtanP2_exact hBridge19
private theorem root158SharedFracBridge_f0c86edec00b899d : q11EdgeS001G006082P06AtanP4 = N3.frac (279542245345852620288865035339441580391763746314271223637113807928091970965995097178721) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS001G006082P06AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G006082P06AtanP4_exact : (q11EdgeS001G006082P06AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS001G006082P06AtanP4 := by
  have hBridge1 : q11EdgeS001G006082P06AtanP4 = N3.frac (279542245345852620288865035339441580391763746314271223637113807928091970965995097178721) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_f0c86edec00b899d
  have hBridge2 : q11EdgeS001G006082P06AtanP3 = N3.frac (68365278432309475384262146214929475717939849934401504835795310441) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_44b563533da9381c
  have hBridge3 : q11EdgeS001G006082P06AtanDown = N3.frac (63944902741) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (63944902741 : Int) * (63944902741 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4088950586555949313081 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G006082P06AtanDown * q11EdgeS001G006082P06AtanDown) = N3.frac (4088950586555949313081) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G006082P06AtanDown ^ 2) = (q11EdgeS001G006082P06AtanDown * q11EdgeS001G006082P06AtanDown) := pow_two q11EdgeS001G006082P06AtanDown
  have hBridge10 : (q11EdgeS001G006082P06AtanDown ^ 2) = N3.frac (4088950586555949313081) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (68365278432309475384262146214929475717939849934401504835795310441 : Int) * (4088950586555949313081 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (279542245345852620288865035339441580391763746314271223637113807928091970965995097178721 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G006082P06AtanP3 * (q11EdgeS001G006082P06AtanDown ^ 2)) = N3.frac (279542245345852620288865035339441580391763746314271223637113807928091970965995097178721) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (279542245345852620288865035339441580391763746314271223637113807928091970965995097178721 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (279542245345852620288865035339441580391763746314271223637113807928091970965995097178721 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G006082P06AtanP3 * (q11EdgeS001G006082P06AtanDown ^ 2)) = q11EdgeS001G006082P06AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G006082P06AtanDown ^ 2) 3 q11EdgeS001G006082P06AtanP3 q11EdgeS001G006082P06AtanP4 q11EdgeS001G006082P06AtanP3_exact hBridge19
private theorem root158SharedFracBridge_30c78e07cfffb1f1 : q11EdgeS001G006082P06AtanP5 = N3.frac (1143034428074091163676937309047978799245749816350224753687371788604441862478343541783594549966629781040149401) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS001G006082P06AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G006082P06AtanP5_exact : (q11EdgeS001G006082P06AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS001G006082P06AtanP5 := by
  have hBridge1 : q11EdgeS001G006082P06AtanP5 = N3.frac (1143034428074091163676937309047978799245749816350224753687371788604441862478343541783594549966629781040149401) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_30c78e07cfffb1f1
  have hBridge2 : q11EdgeS001G006082P06AtanP4 = N3.frac (279542245345852620288865035339441580391763746314271223637113807928091970965995097178721) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_f0c86edec00b899d
  have hBridge3 : q11EdgeS001G006082P06AtanDown = N3.frac (63944902741) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (63944902741 : Int) * (63944902741 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4088950586555949313081 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G006082P06AtanDown * q11EdgeS001G006082P06AtanDown) = N3.frac (4088950586555949313081) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G006082P06AtanDown ^ 2) = (q11EdgeS001G006082P06AtanDown * q11EdgeS001G006082P06AtanDown) := pow_two q11EdgeS001G006082P06AtanDown
  have hBridge10 : (q11EdgeS001G006082P06AtanDown ^ 2) = N3.frac (4088950586555949313081) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (279542245345852620288865035339441580391763746314271223637113807928091970965995097178721 : Int) * (4088950586555949313081 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (1143034428074091163676937309047978799245749816350224753687371788604441862478343541783594549966629781040149401 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G006082P06AtanP4 * (q11EdgeS001G006082P06AtanDown ^ 2)) = N3.frac (1143034428074091163676937309047978799245749816350224753687371788604441862478343541783594549966629781040149401) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1143034428074091163676937309047978799245749816350224753687371788604441862478343541783594549966629781040149401 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (1143034428074091163676937309047978799245749816350224753687371788604441862478343541783594549966629781040149401 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G006082P06AtanP4 * (q11EdgeS001G006082P06AtanDown ^ 2)) = q11EdgeS001G006082P06AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G006082P06AtanDown ^ 2) 4 q11EdgeS001G006082P06AtanP4 q11EdgeS001G006082P06AtanP5 q11EdgeS001G006082P06AtanP4_exact hBridge19
private theorem root158SharedFracBridge_dbcfb4748a8f8841 : q11EdgeS001G006082P06AtanP6 = N3.frac (4673811295127199120249959408736561248458609489086769699130373890146457443482652034555579780565779135238133740988407483167563614481) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS001G006082P06AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G006082P06AtanP6_exact : (q11EdgeS001G006082P06AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS001G006082P06AtanP6 := by
  have hBridge1 : q11EdgeS001G006082P06AtanP6 = N3.frac (4673811295127199120249959408736561248458609489086769699130373890146457443482652034555579780565779135238133740988407483167563614481) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_dbcfb4748a8f8841
  have hBridge2 : q11EdgeS001G006082P06AtanP5 = N3.frac (1143034428074091163676937309047978799245749816350224753687371788604441862478343541783594549966629781040149401) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_30c78e07cfffb1f1
  have hBridge3 : q11EdgeS001G006082P06AtanDown = N3.frac (63944902741) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (63944902741 : Int) * (63944902741 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4088950586555949313081 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G006082P06AtanDown * q11EdgeS001G006082P06AtanDown) = N3.frac (4088950586555949313081) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G006082P06AtanDown ^ 2) = (q11EdgeS001G006082P06AtanDown * q11EdgeS001G006082P06AtanDown) := pow_two q11EdgeS001G006082P06AtanDown
  have hBridge10 : (q11EdgeS001G006082P06AtanDown ^ 2) = N3.frac (4088950586555949313081) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1143034428074091163676937309047978799245749816350224753687371788604441862478343541783594549966629781040149401 : Int) * (4088950586555949313081 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (4673811295127199120249959408736561248458609489086769699130373890146457443482652034555579780565779135238133740988407483167563614481 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G006082P06AtanP5 * (q11EdgeS001G006082P06AtanDown ^ 2)) = N3.frac (4673811295127199120249959408736561248458609489086769699130373890146457443482652034555579780565779135238133740988407483167563614481) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4673811295127199120249959408736561248458609489086769699130373890146457443482652034555579780565779135238133740988407483167563614481 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (4673811295127199120249959408736561248458609489086769699130373890146457443482652034555579780565779135238133740988407483167563614481 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G006082P06AtanP5 * (q11EdgeS001G006082P06AtanDown ^ 2)) = q11EdgeS001G006082P06AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G006082P06AtanDown ^ 2) 5 q11EdgeS001G006082P06AtanP5 q11EdgeS001G006082P06AtanP6 q11EdgeS001G006082P06AtanP5_exact hBridge19
def q11EdgeS001G006082P06AtanSeries : QI := ⟨((8981761508274472698548273511122264771670233928720497596573052340484806949691900789312338569134381777157735541386705968521531112903311612977617701469792222981299 : Rat) / (45045 * 2 ^ 520)), ((8981761508415093933141469649288093947988483850903857033593363176184859667788329102048078433004963451458309711341540849562462111281254984053389284332905917436749 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS001G006082P06AtanShifted : QI := ⟨((8981761508274472698548273511122264771670233928720497596573052340484806949691900789312338569134381777157735541386705968521531112903311612977617701469792222981299 : Rat) / (45045 * 2 ^ 520)), ((8981761508415093933141469649288093947988483850903857033593363176184859667788329102048078433004963451458309711341540849562462111281254984053389284332905917436749 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS001G006082P06AtanPositive : QI := ⟨((4460961090358864714723432271385913592829587661211223243523483833952823684365757905937369107611629626145679982826875824235545024624210079816486418985930929551415241850481936807 : Rat) / (859165191650390625 * 2 ^ 520)), ((4460961090361546851933634644216634255191622444115274315276033293761887418391939362103317438407126570887314846060228922763707251858945883596116640977216859898987444394902812249 : Rat) / (859165191650390625 * 2 ^ 520))⟩
def q11EdgeS001G006082P06AtanValue : QI := ⟨((207904483889 : Rat) / 137438953472), ((831617935557 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_ef7deb30b4fd414c : q11EdgeS001G006082P06AtanSeries.lo = N3.frac (8981761508274472698548273511122264771670233928720497596573052340484806949691900789312338569134381777157735541386705968521531112903311612977617701469792222981299) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G006082P06AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_0817fa8393681198 : q11EdgeS001G006082P06AtanSeries.hi = N3.frac (8981761508415093933141469649288093947988483850903857033593363176184859667788329102048078433004963451458309711341540849562462111281254984053389284332905917436749) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G006082P06AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G006082P06AtanSeries_exact : atser q11EdgeS001G006082P06AtanRatio = q11EdgeS001G006082P06AtanSeries := by
  refine q11Atser082_exact q11EdgeS001G006082P06AtanRatio q11EdgeS001G006082P06AtanDown q11EdgeS001G006082P06AtanUp q11EdgeS001G006082P06AtanH0 q11EdgeS001G006082P06AtanP6 q11EdgeS001G006082P06AtanSeries
    q11EdgeS001G006082P06AtanDown_exact q11EdgeS001G006082P06AtanUp_exact q11EdgeS001G006082P06AtanH0_exact q11EdgeS001G006082P06AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G006082P06AtanDown = N3.frac (63944902741) (1099511627776) := rfl
  have hBridge5 : q11EdgeS001G006082P06AtanUp = N3.frac (31972451371) (549755813888) := rfl
  have hBridge6 : q11EdgeS001G006082P06AtanH0 = N3.frac (8937428543050096683038624263914310562216126929323376371988627230350823030819789733613053271549498041993095506514029751468733) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_f9709bc4bd7b6b44
  have hBridge7 : q11EdgeS001G006082P06AtanP6 = N3.frac (4673811295127199120249959408736561248458609489086769699130373890146457443482652034555579780565779135238133740988407483167563614481) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_dbcfb4748a8f8841
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (63944902741 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 63944902741 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS001G006082P06AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (63944902741 : Int) * (8937428543050096683038624263914310562216126929323376371988627230350823030819789733613053271549498041993095506514029751468733 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (571502998939975763887551532902443304858979265917294283044550205002887582015074300013956989977284514662618425957563764409648533587497153 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS001G006082P06AtanDown * q11EdgeS001G006082P06AtanH0) = N3.frac (571502998939975763887551532902443304858979265917294283044550205002887582015074300013956989977284514662618425957563764409648533587497153) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (63944902741 : Int) * (4673811295127199120249959408736561248458609489086769699130373890146457443482652034555579780565779135238133740988407483167563614481 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (298866408696695994968124418000857274723475319943753189320757590684381039469193688670402320227144868755689547941854201719626449933917964192421 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS001G006082P06AtanDown * q11EdgeS001G006082P06AtanP6) = N3.frac (298866408696695994968124418000857274723475319943753189320757590684381039469193688670402320227144868755689547941854201719626449933917964192421) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (298866408696695994968124418000857274723475319943753189320757590684381039469193688670402320227144868755689547941854201719626449933917964192421 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (298866408696695994968124418000857274723475319943753189320757590684381039469193688670402320227144868755689547941854201719626449933917964192421 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS001G006082P06AtanDown * q11EdgeS001G006082P06AtanP6) / (13 : Rat)) = N3.frac (298866408696695994968124418000857274723475319943753189320757590684381039469193688670402320227144868755689547941854201719626449933917964192421) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((571502998939975763887551532902443304858979265917294283044550205002887582015074300013956989977284514662618425957563764409648533587497153 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (298866408696695994968124418000857274723475319943753189320757590684381039469193688670402320227144868755689547941854201719626449933917964192421 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (8981761508274472698548273511122264771670233928720497596573052340484806949691900789312338569134381777157735541386705968521531112903311612977617701469792222981299 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS001G006082P06AtanDown * q11EdgeS001G006082P06AtanH0) - ((q11EdgeS001G006082P06AtanDown * q11EdgeS001G006082P06AtanP6) / (13 : Rat))) = N3.frac (8981761508274472698548273511122264771670233928720497596573052340484806949691900789312338569134381777157735541386705968521531112903311612977617701469792222981299) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((571502998939975763887551532902443304858979265917294283044550205002887582015074300013956989977284514662618425957563764409648533587497153 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (298866408696695994968124418000857274723475319943753189320757590684381039469193688670402320227144868755689547941854201719626449933917964192421 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (8981761508274474769692485779225509900772450674661411430257019550694408942542004232072942090646644263045814715500646445450098349952929529988915743521284076458829 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS001G006082P06AtanDown * q11EdgeS001G006082P06AtanH0) + ((q11EdgeS001G006082P06AtanDown * q11EdgeS001G006082P06AtanP6) / (13 : Rat))) = N3.frac (8981761508274474769692485779225509900772450674661411430257019550694408942542004232072942090646644263045814715500646445450098349952929529988915743521284076458829) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((31972451371 : Int) * 1099511627776 - (63944902741 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS001G006082P06AtanUp - q11EdgeS001G006082P06AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((8981761508274474769692485779225509900772450674661411430257019550694408942542004232072942090646644263045814715500646445450098349952929529988915743521284076458829 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (8981761508415093933141469649288093947988483850903857033593363176184859667788329102048078433004963451458309711341540849562462111281254984053389284332905917436749 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS001G006082P06AtanDown * q11EdgeS001G006082P06AtanH0) + ((q11EdgeS001G006082P06AtanDown * q11EdgeS001G006082P06AtanP6) / (13 : Rat))) + (q11EdgeS001G006082P06AtanUp - q11EdgeS001G006082P06AtanDown)) = N3.frac (8981761508415093933141469649288093947988483850903857033593363176184859667788329102048078433004963451458309711341540849562462111281254984053389284332905917436749) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS001G006082P06AtanSeries.lo = N3.frac (8981761508274472698548273511122264771670233928720497596573052340484806949691900789312338569134381777157735541386705968521531112903311612977617701469792222981299) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ef7deb30b4fd414c
  have hBridge52 : q11EdgeS001G006082P06AtanSeries.hi = N3.frac (8981761508415093933141469649288093947988483850903857033593363176184859667788329102048078433004963451458309711341540849562462111281254984053389284332905917436749) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0817fa8393681198
  have hInt53 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (8981761508274472698548273511122264771670233928720497596573052340484806949691900789312338569134381777157735541386705968521531112903311612977617701469792222981299 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (8981761508274472698548273511122264771670233928720497596573052340484806949691900789312338569134381777157735541386705968521531112903311612977617701469792222981299 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS001G006082P06AtanDown * q11EdgeS001G006082P06AtanH0) - ((q11EdgeS001G006082P06AtanDown * q11EdgeS001G006082P06AtanP6) / (13 : Rat))) = q11EdgeS001G006082P06AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (8981761508415093933141469649288093947988483850903857033593363176184859667788329102048078433004963451458309711341540849562462111281254984053389284332905917436749 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (8981761508415093933141469649288093947988483850903857033593363176184859667788329102048078433004963451458309711341540849562462111281254984053389284332905917436749 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS001G006082P06AtanDown * q11EdgeS001G006082P06AtanH0) + ((q11EdgeS001G006082P06AtanDown * q11EdgeS001G006082P06AtanP6) / (13 : Rat))) + (q11EdgeS001G006082P06AtanUp - q11EdgeS001G006082P06AtanDown)) = q11EdgeS001G006082P06AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_3d96d248e20eae6b : q11EdgeS001G006082P06AtanShifted.lo = N3.frac (8981761508274472698548273511122264771670233928720497596573052340484806949691900789312338569134381777157735541386705968521531112903311612977617701469792222981299) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G006082P06AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_80331cf183645196 : q11EdgeS001G006082P06AtanShifted.hi = N3.frac (8981761508415093933141469649288093947988483850903857033593363176184859667788329102048078433004963451458309711341540849562462111281254984053389284332905917436749) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G006082P06AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G006082P06AtanShifted_exact : atanS q11EdgeS001G006082P06AtanReduced = q11EdgeS001G006082P06AtanShifted := by
  refine q11AtanS082_exact q11EdgeS001G006082P06AtanReduced q11EdgeS001G006082P06AtanRatio q11EdgeS001G006082P06AtanIndex q11EdgeS001G006082P06AtanSeries q11EdgeS001G006082P06AtanShifted
    q11EdgeS001G006082P06AtanIndex_exact q11EdgeS001G006082P06AtanRatio_exact q11EdgeS001G006082P06AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G006082P06AtanSeries.lo = N3.frac (8981761508274472698548273511122264771670233928720497596573052340484806949691900789312338569134381777157735541386705968521531112903311612977617701469792222981299) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ef7deb30b4fd414c
  have hBridge5 : q11EdgeS001G006082P06AtanSeries.hi = N3.frac (8981761508415093933141469649288093947988483850903857033593363176184859667788329102048078433004963451458309711341540849562462111281254984053389284332905917436749) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0817fa8393681198
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (8981761508274472698548273511122264771670233928720497596573052340484806949691900789312338569134381777157735541386705968521531112903311612977617701469792222981299 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (8981761508274472698548273511122264771670233928720497596573052340484806949691900789312338569134381777157735541386705968521531112903311612977617701469792222981299 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS001G006082P06AtanSeries.lo) = N3.frac (8981761508274472698548273511122264771670233928720497596573052340484806949691900789312338569134381777157735541386705968521531112903311612977617701469792222981299) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (8981761508415093933141469649288093947988483850903857033593363176184859667788329102048078433004963451458309711341540849562462111281254984053389284332905917436749 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (8981761508415093933141469649288093947988483850903857033593363176184859667788329102048078433004963451458309711341540849562462111281254984053389284332905917436749 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS001G006082P06AtanSeries.hi) = N3.frac (8981761508415093933141469649288093947988483850903857033593363176184859667788329102048078433004963451458309711341540849562462111281254984053389284332905917436749) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS001G006082P06AtanShifted.lo = N3.frac (8981761508274472698548273511122264771670233928720497596573052340484806949691900789312338569134381777157735541386705968521531112903311612977617701469792222981299) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3d96d248e20eae6b
  have hBridge17 : q11EdgeS001G006082P06AtanShifted.hi = N3.frac (8981761508415093933141469649288093947988483850903857033593363176184859667788329102048078433004963451458309711341540849562462111281254984053389284332905917436749) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_80331cf183645196
  have hInt18 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (8981761508274472698548273511122264771670233928720497596573052340484806949691900789312338569134381777157735541386705968521531112903311612977617701469792222981299 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (8981761508274472698548273511122264771670233928720497596573052340484806949691900789312338569134381777157735541386705968521531112903311612977617701469792222981299 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS001G006082P06AtanSeries.lo) = q11EdgeS001G006082P06AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (8981761508415093933141469649288093947988483850903857033593363176184859667788329102048078433004963451458309711341540849562462111281254984053389284332905917436749 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (8981761508415093933141469649288093947988483850903857033593363176184859667788329102048078433004963451458309711341540849562462111281254984053389284332905917436749 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS001G006082P06AtanSeries.hi) = q11EdgeS001G006082P06AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS001G006082P06AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_da017cb6e91f2615 : q11EdgeS001G006082P06AtanPositive.lo = N3.frac (4460961090358864714723432271385913592829587661211223243523483833952823684365757905937369107611629626145679982826875824235545024624210079816486418985930929551415241850481936807) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G006082P06AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_b6df0f842a1ca6f3 : q11EdgeS001G006082P06AtanPositive.hi = N3.frac (4460961090361546851933634644216634255191622444115274315276033293761887418391939362103317438407126570887314846060228922763707251858945883596116640977216859898987444394902812249) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G006082P06AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G006082P06AtanPositive_exact : atanP q11EdgeS001G006082P06AtanMagnitude = q11EdgeS001G006082P06AtanPositive := by
  refine q11AtanP082_exact q11EdgeS001G006082P06AtanMagnitude q11EdgeS001G006082P06AtanReduced q11EdgeS001G006082P06AtanShifted q11EdgeS001G006082P06AtanPositive
    q11EdgeS001G006082P06AtanReduced_exact q11EdgeS001G006082P06AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G006082P06AtanMagnitude = N3.frac (7024678543035788524761) (408538095350000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (408538095350000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 408538095349999999999 rfl
  have hInt7 : (1 : Int) * 408538095350000000000 < (7024678543035788524761 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6616140447685788524760 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS001G006082P06AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS001G006082P06AtanShifted.lo = N3.frac (8981761508274472698548273511122264771670233928720497596573052340484806949691900789312338569134381777157735541386705968521531112903311612977617701469792222981299) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3d96d248e20eae6b
  have hBridge24 : q11EdgeS001G006082P06AtanShifted.hi = N3.frac (8981761508415093933141469649288093947988483850903857033593363176184859667788329102048078433004963451458309711341540849562462111281254984053389284332905917436749) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_80331cf183645196
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (8981761508415093933141469649288093947988483850903857033593363176184859667788329102048078433004963451458309711341540849562462111281254984053389284332905917436749 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4460961090358864714723432271385913592829587661211223243523483833952823684365757905937369107611629626145679982826875824235545024624210079816486418985930929551415241850481936807 : Int) * 100000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G006082P06AtanShifted.hi) = N3.frac (4460961090358864714723432271385913592829587661211223243523483833952823684365757905937369107611629626145679982826875824235545024624210079816486418985930929551415241850481936807) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (8981761508274472698548273511122264771670233928720497596573052340484806949691900789312338569134381777157735541386705968521531112903311612977617701469792222981299 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4460961090361546851933634644216634255191622444115274315276033293761887418391939362103317438407126570887314846060228922763707251858945883596116640977216859898987444394902812249 : Int) * 200000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G006082P06AtanShifted.lo) = N3.frac (4460961090361546851933634644216634255191622444115274315276033293761887418391939362103317438407126570887314846060228922763707251858945883596116640977216859898987444394902812249) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS001G006082P06AtanPositive.lo = N3.frac (4460961090358864714723432271385913592829587661211223243523483833952823684365757905937369107611629626145679982826875824235545024624210079816486418985930929551415241850481936807) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_da017cb6e91f2615
  have hBridge46 : q11EdgeS001G006082P06AtanPositive.hi = N3.frac (4460961090361546851933634644216634255191622444115274315276033293761887418391939362103317438407126570887314846060228922763707251858945883596116640977216859898987444394902812249) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b6df0f842a1ca6f3
  have hInt47 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (4460961090358864714723432271385913592829587661211223243523483833952823684365757905937369107611629626145679982826875824235545024624210079816486418985930929551415241850481936807 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4460961090358864714723432271385913592829587661211223243523483833952823684365757905937369107611629626145679982826875824235545024624210079816486418985930929551415241850481936807 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G006082P06AtanShifted.hi) = q11EdgeS001G006082P06AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (4460961090361546851933634644216634255191622444115274315276033293761887418391939362103317438407126570887314846060228922763707251858945883596116640977216859898987444394902812249 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4460961090361546851933634644216634255191622444115274315276033293761887418391939362103317438407126570887314846060228922763707251858945883596116640977216859898987444394902812249 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G006082P06AtanShifted.lo) = q11EdgeS001G006082P06AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS001G006082P06AtanValue_exact : atanI q11EdgeS001G006082P06AtanArgument = q11EdgeS001G006082P06AtanValue := by
  refine q11AtanI082_exact q11EdgeS001G006082P06AtanArgument q11EdgeS001G006082P06AtanMagnitude q11EdgeS001G006082P06AtanPositive q11EdgeS001G006082P06AtanValue
    q11EdgeS001G006082P06AtanMagnitude_exact q11EdgeS001G006082P06AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G006082P06AtanArgument = N3.frac (7024678543035788524761) (408538095350000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (408538095350000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 408538095349999999999 rfl
  have hInt7 : (0 : Int) * 408538095350000000000 ≤ (7024678543035788524761 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7024678543035788524761 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS001G006082P06AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G006082P06AtanPositive.lo = N3.frac (4460961090358864714723432271385913592829587661211223243523483833952823684365757905937369107611629626145679982826875824235545024624210079816486418985930929551415241850481936807) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_da017cb6e91f2615
  have hBridge10 : q11EdgeS001G006082P06AtanPositive.hi = N3.frac (4460961090361546851933634644216634255191622444115274315276033293761887418391939362103317438407126570887314846060228922763707251858945883596116640977216859898987444394902812249) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b6df0f842a1ca6f3
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1663235871112 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) ≤ (4460961090358864714723432271385913592829587661211223243523483833952823684365757905937369107611629626145679982826875824235545024624210079816486418985930929551415241850481936807 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 2001707687223285849035809437466484491431763634362599152549604742490644765750752753696354871453795097776467714345232621375476605956485101254949971808997750720112748749737951232 rfl
  have hInt13 : (4460961090358864714723432271385913592829587661211223243523483833952823684365757905937369107611629626145679982826875824235545024624210079816486418985930929551415241850481936807 : Int) * 1099511627776 < ((1663235871112 : Int)+1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 947289911430348361659073160405499584800209184917597916295892451027162171430218552797983154722611957400766099385286246596727220465703049346793698696271087679887251250262048767 rfl
  have hBridge14 : (rdn q11EdgeS001G006082P06AtanPositive.lo) = N3.frac (1663235871112) 1099511627776 := root129_rdn_cert (1663235871112 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1663235871114 : Int)-1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) < (4460961090361546851933634644216634255191622444115274315276033293761887418391939362103317438407126570887314846060228922763707251858945883596116640977216859898987444394902812249 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 2001751138477842063824239212432261589563761142365431716317263906628328899137622622868971528987060275734433797887673998065235642583255523656231665209398781625878453218101428223 rfl
  have hInt17 : (4460961090361546851933634644216634255191622444115274315276033293761887418391939362103317438407126570887314846060228922763707251858945883596116640977216859898987444394902812249 : Int) * 1099511627776 ≤ (1663235871114 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 947246460175792146870643385439722486668211676914765352528233286889478038043348683625366497189346779442800015842844869906968183838932626945512005295870056774121546781898571776 rfl
  have hBridge18 : (rup q11EdgeS001G006082P06AtanPositive.hi) = N3.frac (1663235871114) 1099511627776 := root129_rup_cert (1663235871114 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS001G006082P06AtanValue.lo = N3.frac (207904483889) (137438953472) := rfl
  have hBridge20 : q11EdgeS001G006082P06AtanValue.hi = N3.frac (831617935557) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1663235871112 : Int) * 137438953472 = (207904483889 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS001G006082P06AtanPositive.lo) = q11EdgeS001G006082P06AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1663235871114 : Int) * 549755813888 = (831617935557 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS001G006082P06AtanPositive.hi) = q11EdgeS001G006082P06AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS001G006082P06 : EV := ⟨⟨((-881879139223 : Rat) / 1099511627776), ((-220469784805 : Rat) / 274877906944)⟩, ⟨((748564170983 : Rat) / 2199023255552), ((748564170985 : Rat) / 2199023255552)⟩, ⟨((207904483889 : Rat) / 137438953472), ((831617935557 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS001G006082P06AtU_exact : edge q11EdgeS001G006082P06U q11EdgeS001G006082Y = q11EdgeS001G006082P06 := by
  refine q11Edge082_exact q11EdgeS001G006082P06U q11EdgeS001G006082Y q11EdgeS001G006082P06LogArgument q11EdgeS001G006082P06AtanArgument q11EdgeS001G006082P06LogValue q11EdgeS001G006082P06AtanValue q11EdgeS001G006082P06
    q11EdgeS001G006082P06LogArgument_exact q11EdgeS001G006082P06AtanArgument_exact q11EdgeS001G006082P06LogValue_exact q11EdgeS001G006082P06AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G006082P06U = N3.frac (7024678543035788524761) (5006365377294567445000) := rfl
  have hBridge5 : q11EdgeS001G006082Y = N3.frac (81707619070000000) (1001273075458913489) := rfl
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
  have hInt17 : 0 < (5006365377294567445000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5006365377294567444999 rfl
  have hInt18 : (0 : Int) * 5006365377294567445000 ≤ (7024678543035788524761 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7024678543035788524761 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS001G006082P06U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1001273075458913489 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1001273075458913488 rfl
  have hInt22 : (0 : Int) * 1001273075458913489 ≤ (81707619070000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 81707619070000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS001G006082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS001G006082P06LogValue.lo = N3.frac (748564170983) (1099511627776) := rfl
  have hBridge25 : q11EdgeS001G006082P06LogValue.hi = N3.frac (748564170985) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (748564170983 : Int) * (2199023255552 : Int) = (748564170983 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G006082P06LogValue.lo) = N3.frac (748564170983) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (748564170985 : Int) * (2199023255552 : Int) = (748564170985 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G006082P06LogValue.hi) = N3.frac (748564170985) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS001G006082P06AtanValue.lo = N3.frac (207904483889) (137438953472) := rfl
  have hBridge37 : q11EdgeS001G006082P06AtanValue.hi = N3.frac (831617935557) (549755813888) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((748564170983 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1450459084569 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G006082P06LogValue.lo) - (1 : Rat)) = N3.frac (-1450459084569) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5006365377294567445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (11009113890461116484987534704640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (7024678543035788524761 : Int) * (-1450459084569 : Int) * (11009113890461116484987534704640000 : Int) = (-10189008808923186493829915049513009 : Int) * 5006365377294567445000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS001G006082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G006082P06LogValue.lo) - (1 : Rat))) = N3.frac (-10189008808923186493829915049513009) (11009113890461116484987534704640000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1001273075458913489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (1075108778365343406737063936 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (81707619070000000 : Int) * (207904483889 : Int) * (1075108778365343406737063936 : Int) = (132713909160526282525234375 : Int) * 1001273075458913489 * 137438953472 := rfl
  have hBridge52 : (q11EdgeS001G006082Y * q11EdgeS001G006082P06AtanValue.lo) = N3.frac (132713909160526282525234375) (1075108778365343406737063936) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (11009113890461116484987534704640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (1075108778365343406737063936 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (11009113890461116484987534704640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-10189008808923186493829915049513009 : Int) * 1075108778365343406737063936 + (132713909160526282525234375 : Int) * 11009113890461116484987534704640000) * (11009113890461116484987534704640000 : Int) = (-8830018379119397360771515049513009 : Int) * 11009113890461116484987534704640000 * 1075108778365343406737063936 := rfl
  have hBridge57 : ((q11EdgeS001G006082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G006082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS001G006082Y * q11EdgeS001G006082P06AtanValue.lo)) = N3.frac (-8830018379119397360771515049513009) (11009113890461116484987534704640000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((748564170985 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1450459084567 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G006082P06LogValue.hi) - (1 : Rat)) = N3.frac (-1450459084567) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5006365377294567445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (11009113890461116484987534704640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (7024678543035788524761 : Int) * (-1450459084567 : Int) * (11009113890461116484987534704640000 : Int) = (-10189008808909137136743843472463487 : Int) * 5006365377294567445000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS001G006082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G006082P06LogValue.hi) - (1 : Rat))) = N3.frac (-10189008808909137136743843472463487) (11009113890461116484987534704640000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1001273075458913489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (4300435113461373626948255744 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (81707619070000000 : Int) * (831617935557 : Int) * (4300435113461373626948255744 : Int) = (530855636642743470874921875 : Int) * 1001273075458913489 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS001G006082Y * q11EdgeS001G006082P06AtanValue.hi) = N3.frac (530855636642743470874921875) (4300435113461373626948255744) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (11009113890461116484987534704640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (4300435113461373626948255744 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (11009113890461116484987534704640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-10189008808909137136743843472463487 : Int) * 4300435113461373626948255744 + (530855636642743470874921875 : Int) * 11009113890461116484987534704640000) * (11009113890461116484987534704640000 : Int) = (-8830018379103713851304043472463487 : Int) * 11009113890461116484987534704640000 * 4300435113461373626948255744 := rfl
  have hBridge77 : ((q11EdgeS001G006082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G006082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS001G006082Y * q11EdgeS001G006082P06AtanValue.hi)) = N3.frac (-8830018379103713851304043472463487) (11009113890461116484987534704640000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (11009113890461116484987534704640000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-881879139223 : Int) * 11009113890461116484987534704640000 ≤ (-8830018379119397360771515049513009 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10256434734295667909032982416982016 rfl
  have hInt80 : (-8830018379119397360771515049513009 : Int) * 1099511627776 < ((-881879139223 : Int)+1) * 11009113890461116484987534704640000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 752679156165448575954552287657983 rfl
  have hBridge81 : (rdn ((q11EdgeS001G006082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G006082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS001G006082Y * q11EdgeS001G006082P06AtanValue.lo))) = N3.frac (-881879139223) 1099511627776 := root129_rdn_cert (-881879139223 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (11009113890461116484987534704640000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-881879139220 : Int)-1) * 11009113890461116484987534704640000 < (-8830018379103713851304043472463487 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5482407977193415543791650590425087 rfl
  have hInt84 : (-8830018379103713851304043472463487 : Int) * 1099511627776 ≤ (-881879139220 : Int) * 11009113890461116484987534704640000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5526705913267700941195884114214912 rfl
  have hBridge85 : (rup ((q11EdgeS001G006082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G006082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS001G006082Y * q11EdgeS001G006082P06AtanValue.hi))) = N3.frac (-881879139220) 1099511627776 := root129_rup_cert (-881879139220 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS001G006082P06.g.lo = N3.frac (-881879139223) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-881879139223 : Int) * 1099511627776 = (-881879139223 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS001G006082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G006082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS001G006082Y * q11EdgeS001G006082P06AtanValue.lo))) = q11EdgeS001G006082P06.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS001G006082P06.g.hi = N3.frac (-220469784805) (274877906944) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-881879139220 : Int) * 274877906944 = (-220469784805 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS001G006082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G006082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS001G006082Y * q11EdgeS001G006082P06AtanValue.hi))) = q11EdgeS001G006082P06.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS001G006082P06.l.lo = N3.frac (748564170983) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (748564170983 : Int) * 2199023255552 = (748564170983 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G006082P06LogValue.lo) = q11EdgeS001G006082P06.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS001G006082P06.l.hi = N3.frac (748564170985) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (748564170985 : Int) * 2199023255552 = (748564170985 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G006082P06LogValue.hi) = q11EdgeS001G006082P06.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS001G006082P06.a.lo = N3.frac (207904483889) (137438953472) := rfl
  have hInt107 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (207904483889 : Int) * 137438953472 = (207904483889 : Int) * 137438953472 := rfl
  have hBridge110 : q11EdgeS001G006082P06AtanValue.lo = q11EdgeS001G006082P06.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS001G006082P06.a.hi = N3.frac (831617935557) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (831617935557 : Int) * 549755813888 = (831617935557 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS001G006082P06AtanValue.hi = q11EdgeS001G006082P06.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS001G006082P06_exact : edge (q11EdgeS001G006082X - pinnedEdge 6) q11EdgeS001G006082Y = q11EdgeS001G006082P06 := by
  rw [q11EdgeS001G006082P06U_exact]
  exact q11EdgeS001G006082P06AtU_exact

end Li2Lean.P0.Q11Data
end
