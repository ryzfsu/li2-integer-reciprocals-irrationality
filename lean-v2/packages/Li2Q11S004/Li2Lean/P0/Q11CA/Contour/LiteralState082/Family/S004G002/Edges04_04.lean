/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S004G002.Coordinates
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
def q11EdgeS004G002082P04U : Rat := ((318459217452706913011 : Rat) / 214242149019432445000)
def q11EdgeS004G002082P04LogArgument : Rat := ((116353723915151604265783893861949121086121 : Rat) / 45899698416464698554626229918678025000000)
def q11EdgeS004G002082P04AtanArgument : Rat := ((318459217452706913011 : Rat) / 122218864070000000000)
theorem q11EdgeS004G002082P04U_exact : q11EdgeS004G002082X - pinnedEdge 4 = q11EdgeS004G002082P04U := by
  have hBridge1 : q11EdgeS004G002082X = N3.frac (479140829217281246761) (214242149019432445000) := rfl
  have hBridge2 : pinnedEdge 4 = N3.frac (24) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (214242149019432445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (214242149019432445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((479140829217281246761 : Int) * 32 - (24 : Int) * 214242149019432445000) * (214242149019432445000 : Int) = (318459217452706913011 : Int) * 214242149019432445000 * 32 := rfl
  have hBridge7 : (q11EdgeS004G002082X - pinnedEdge 4) = N3.frac (318459217452706913011) (214242149019432445000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS004G002082P04U = N3.frac (318459217452706913011) (214242149019432445000) := rfl
  have hInt9 : (214242149019432445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (214242149019432445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (318459217452706913011 : Int) * 214242149019432445000 = (318459217452706913011 : Int) * 214242149019432445000 := rfl
  have hBridge12 : (q11EdgeS004G002082X - pinnedEdge 4) = q11EdgeS004G002082P04U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS004G002082P04LogArgument_exact : q11EdgeS004G002082P04U ^ 2 + q11EdgeS004G002082Y ^ 2 = q11EdgeS004G002082P04LogArgument := by
  have hBridge1 : q11EdgeS004G002082P04U = N3.frac (318459217452706913011) (214242149019432445000) := rfl
  have hInt2 : (214242149019432445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (214242149019432445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (45899698416464698554626229918678025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (318459217452706913011 : Int) * (318459217452706913011 : Int) * (45899698416464698554626229918678025000000 : Int) = (101416273180590467300883893861949121086121 : Int) * 214242149019432445000 * 214242149019432445000 := rfl
  have hBridge6 : (q11EdgeS004G002082P04U * q11EdgeS004G002082P04U) = N3.frac (101416273180590467300883893861949121086121) (45899698416464698554626229918678025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G002082P04U ^ 2) = (q11EdgeS004G002082P04U * q11EdgeS004G002082P04U) := pow_two q11EdgeS004G002082P04U
  have hBridge8 : (q11EdgeS004G002082P04U ^ 2) = N3.frac (101416273180590467300883893861949121086121) (45899698416464698554626229918678025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G002082Y = N3.frac (24443772814000000) (42848429803886489) := rfl
  have hInt10 : (42848429803886489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (42848429803886489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1835987936658587942185049196747121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (24443772814000000 : Int) * (24443772814000000 : Int) * (1835987936658587942185049196747121 : Int) = (597498029382445478596000000000000 : Int) * 42848429803886489 * 42848429803886489 := rfl
  have hBridge14 : (q11EdgeS004G002082Y * q11EdgeS004G002082Y) = N3.frac (597498029382445478596000000000000) (1835987936658587942185049196747121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS004G002082Y ^ 2) = (q11EdgeS004G002082Y * q11EdgeS004G002082Y) := pow_two q11EdgeS004G002082Y
  have hBridge16 : (q11EdgeS004G002082Y ^ 2) = N3.frac (597498029382445478596000000000000) (1835987936658587942185049196747121) := hBridge15.trans hBridge14
  have hInt17 : (45899698416464698554626229918678025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1835987936658587942185049196747121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (45899698416464698554626229918678025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((101416273180590467300883893861949121086121 : Int) * 1835987936658587942185049196747121 + (597498029382445478596000000000000 : Int) * 45899698416464698554626229918678025000000) * (45899698416464698554626229918678025000000 : Int) = (116353723915151604265783893861949121086121 : Int) * 45899698416464698554626229918678025000000 * 1835987936658587942185049196747121 := rfl
  have hBridge21 : ((q11EdgeS004G002082P04U ^ 2) + (q11EdgeS004G002082Y ^ 2)) = N3.frac (116353723915151604265783893861949121086121) (45899698416464698554626229918678025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS004G002082P04LogArgument = N3.frac (116353723915151604265783893861949121086121) (45899698416464698554626229918678025000000) := rfl
  have hInt23 : (45899698416464698554626229918678025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (45899698416464698554626229918678025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (116353723915151604265783893861949121086121 : Int) * 45899698416464698554626229918678025000000 = (116353723915151604265783893861949121086121 : Int) * 45899698416464698554626229918678025000000 := rfl
  have hBridge26 : ((q11EdgeS004G002082P04U ^ 2) + (q11EdgeS004G002082Y ^ 2)) = q11EdgeS004G002082P04LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS004G002082P04AtanArgument_exact : q11EdgeS004G002082P04U / q11EdgeS004G002082Y = q11EdgeS004G002082P04AtanArgument := by
  have hBridge1 : q11EdgeS004G002082P04U = N3.frac (318459217452706913011) (214242149019432445000) := rfl
  have hBridge2 : q11EdgeS004G002082Y = N3.frac (24443772814000000) (42848429803886489) := rfl
  have hInt3 : (214242149019432445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (42848429803886489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (122218864070000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (24443772814000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (318459217452706913011 : Int) * 42848429803886489 * (122218864070000000000 : Int) = (318459217452706913011 : Int) * 214242149019432445000 * (24443772814000000 : Int) := rfl
  have hBridge8 : (q11EdgeS004G002082P04U / q11EdgeS004G002082Y) = N3.frac (318459217452706913011) (122218864070000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS004G002082P04AtanArgument = N3.frac (318459217452706913011) (122218864070000000000) := rfl
  have hInt10 : (122218864070000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (122218864070000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (318459217452706913011 : Int) * 122218864070000000000 = (318459217452706913011 : Int) * 122218864070000000000 := rfl
  have hBridge13 : (q11EdgeS004G002082P04U / q11EdgeS004G002082Y) = q11EdgeS004G002082P04AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS004G002082P04LogK : Int := 1
def q11EdgeS004G002082P04LogDown : Rat := ((696803447481 : Rat) / 549755813888)
def q11EdgeS004G002082P04LogUp : Rat := ((1393606894963 : Rat) / 1099511627776)
def q11EdgeS004G002082P04LogY : Rat := ((147047633593 : Rat) / 1246559261369)
theorem q11EdgeS004G002082P04LogK_exact : logRed q11EdgeS004G002082P04LogArgument = q11EdgeS004G002082P04LogK := by
  have hBridge1 : q11EdgeS004G002082P04LogArgument = N3.frac (116353723915151604265783893861949121086121) (45899698416464698554626229918678025000000) := rfl
  have hInt2 : (45899698416464698554626229918678025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (19741763391302666552606981729439668800281 : Int) * 116353723915151604265783893861949121086121 + (-50044505007159476728744509757091185319990 : Int) * 45899698416464698554626229918678025000000 = 1 := rfl
  have hBridge4 : q11EdgeS004G002082P04LogArgument.num = (116353723915151604265783893861949121086121 : Int) ∧ q11EdgeS004G002082P04LogArgument.den = (45899698416464698554626229918678025000000 : Nat) := N3.canonical hInt2 (19741763391302666552606981729439668800281) (-50044505007159476728744509757091185319990) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 136 ≤ 116353723915151604265783893861949121086121 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (116353723915151604265783893861949121086121 : Nat) < 2 ^ (136 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 116353723915151604265783893861949121086121 = 136 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 135 ≤ 45899698416464698554626229918678025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (45899698416464698554626229918678025000000 : Nat) < 2 ^ (135 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 45899698416464698554626229918678025000000 = 135 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (45899698416464698554626229918678025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (91799396832929397109252459837356050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (116353723915151604265783893861949121086121 : Int) * 1 * (91799396832929397109252459837356050000000 : Int) = (116353723915151604265783893861949121086121 : Int) * 45899698416464698554626229918678025000000 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS004G002082P04LogArgument / pow2z (1 : Int)) = N3.frac (116353723915151604265783893861949121086121) (91799396832929397109252459837356050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (91799396832929397109252459837356050000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 91799396832929397109252459837356049999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (116353723915151604265783893861949121086121 : Int) * 3 ≤ (4 : Int) * 91799396832929397109252459837356050000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 18136415586262775639658157763576836741637 rfl
  have hBridge42 : (q11EdgeS004G002082P04LogArgument / pow2z (1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (91799396832929397109252459837356050000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 91799396832929397109252459837356049999999 rfl
  have hInt45 : (2 : Int) * 91799396832929397109252459837356050000000 ≤ (116353723915151604265783893861949121086121 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 165462378079596018578846761911135263258363 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS004G002082P04LogArgument / pow2z (1 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (136 : Int) - 135 = 1 := rfl
  have he : (Nat.log2 q11EdgeS004G002082P04LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS004G002082P04LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 116353723915151604265783893861949121086121 : Int) - (Nat.log2 45899698416464698554626229918678025000000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS004G002082P04LogArgument (1) he hBridge42 hBridge46
theorem q11EdgeS004G002082P04LogDown_exact : rdn (q11EdgeS004G002082P04LogArgument / pow2z q11EdgeS004G002082P04LogK) = q11EdgeS004G002082P04LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G002082P04LogK = pow2z (1 : Int) := by simp only [q11EdgeS004G002082P04LogK]
  have hBridge8 : pow2z q11EdgeS004G002082P04LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G002082P04LogArgument = N3.frac (116353723915151604265783893861949121086121) (45899698416464698554626229918678025000000) := rfl
  have hInt10 : (45899698416464698554626229918678025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (91799396832929397109252459837356050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (116353723915151604265783893861949121086121 : Int) * 1 * (91799396832929397109252459837356050000000 : Int) = (116353723915151604265783893861949121086121 : Int) * 45899698416464698554626229918678025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS004G002082P04LogArgument / pow2z q11EdgeS004G002082P04LogK) = N3.frac (116353723915151604265783893861949121086121) (91799396832929397109252459837356050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (91799396832929397109252459837356050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1393606894962 : Int) * 91799396832929397109252459837356050000000 ≤ (116353723915151604265783893861949121086121 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 24446336093855245896916777348205691696896 rfl
  have hInt18 : (116353723915151604265783893861949121086121 : Int) * 1099511627776 < ((1393606894962 : Int)+1) * 91799396832929397109252459837356050000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 67353060739074151212335682489150358303103 rfl
  have hBridge19 : (rdn (q11EdgeS004G002082P04LogArgument / pow2z q11EdgeS004G002082P04LogK)) = N3.frac (1393606894962) 1099511627776 := root129_rdn_cert (1393606894962 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G002082P04LogDown = N3.frac (696803447481) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1393606894962 : Int) * 549755813888 = (696803447481 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS004G002082P04LogArgument / pow2z q11EdgeS004G002082P04LogK)) = q11EdgeS004G002082P04LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G002082P04LogUp_exact : rup (q11EdgeS004G002082P04LogArgument / pow2z q11EdgeS004G002082P04LogK) = q11EdgeS004G002082P04LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G002082P04LogK = pow2z (1 : Int) := by simp only [q11EdgeS004G002082P04LogK]
  have hBridge8 : pow2z q11EdgeS004G002082P04LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G002082P04LogArgument = N3.frac (116353723915151604265783893861949121086121) (45899698416464698554626229918678025000000) := rfl
  have hInt10 : (45899698416464698554626229918678025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (91799396832929397109252459837356050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (116353723915151604265783893861949121086121 : Int) * 1 * (91799396832929397109252459837356050000000 : Int) = (116353723915151604265783893861949121086121 : Int) * 45899698416464698554626229918678025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS004G002082P04LogArgument / pow2z q11EdgeS004G002082P04LogK) = N3.frac (116353723915151604265783893861949121086121) (91799396832929397109252459837356050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (91799396832929397109252459837356050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1393606894963 : Int)-1) * 91799396832929397109252459837356050000000 < (116353723915151604265783893861949121086121 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 24446336093855245896916777348205691696895 rfl
  have hInt18 : (116353723915151604265783893861949121086121 : Int) * 1099511627776 ≤ (1393606894963 : Int) * 91799396832929397109252459837356050000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 67353060739074151212335682489150358303104 rfl
  have hBridge19 : (rup (q11EdgeS004G002082P04LogArgument / pow2z q11EdgeS004G002082P04LogK)) = N3.frac (1393606894963) 1099511627776 := root129_rup_cert (1393606894963 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G002082P04LogUp = N3.frac (1393606894963) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1393606894963 : Int) * 1099511627776 = (1393606894963 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS004G002082P04LogArgument / pow2z q11EdgeS004G002082P04LogK)) = q11EdgeS004G002082P04LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G002082P04LogY_exact : logCoordinate q11EdgeS004G002082P04LogDown = q11EdgeS004G002082P04LogY := by
  have hBridge1 : q11EdgeS004G002082P04LogDown = N3.frac (696803447481) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((696803447481 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (147047633593 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS004G002082P04LogDown - (1 : Rat)) = N3.frac (147047633593) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((696803447481 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (1246559261369 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS004G002082P04LogDown + (1 : Rat)) = N3.frac (1246559261369) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1246559261369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1246559261369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (147047633593 : Int) * 549755813888 * (1246559261369 : Int) = (147047633593 : Int) * 549755813888 * (1246559261369 : Int) := rfl
  have hBridge19 : ((q11EdgeS004G002082P04LogDown - (1 : Rat)) / (q11EdgeS004G002082P04LogDown + (1 : Rat))) = N3.frac (147047633593) (1246559261369) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS004G002082P04LogDown = ((q11EdgeS004G002082P04LogDown - (1 : Rat)) / (q11EdgeS004G002082P04LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS004G002082P04LogDown = N3.frac (147047633593) (1246559261369) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS004G002082P04LogY = N3.frac (147047633593) (1246559261369) := rfl
  have hInt23 : (1246559261369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1246559261369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (147047633593 : Int) * 1246559261369 = (147047633593 : Int) * 1246559261369 := rfl
  have hBridge26 : logCoordinate q11EdgeS004G002082P04LogDown = q11EdgeS004G002082P04LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS004G002082P04LogH0 : Rat := ((4505688694065779080535757729376107561024417715904921509072360309311799415986702085241603098292182055967405597480452602119924 : Rat) / 4484711348964294868697611911773824874247976211870200278948321886501682652257603065011906861637700630075851921369765697466495)
def q11EdgeS004G002082P04LogH1 : Rat := ((970140070833152634758177187395364075229787468901142040250195107575482940308173500935962012744009221 : Rat) / 2886081801230708598227027336537182518749299357564408137430159576912186839409487065567790323080149295)
def q11EdgeS004G002082P04LogH2 : Rat := ((375193141585240510229739316406858588019775578339086309571683035472029450144 : Rat) / 1857303071538530500069721947678116600840189634479269508833855247309085264095)
def q11EdgeS004G002082P04LogH3 : Rat := ((241665661877335797341232916320761853813017130020495 : Rat) / 1673342930649313581400273342332024280269155688047253)
def q11EdgeS004G002082P04LogH4 : Rat := ((17287616972060806052102612 : Rat) / 153837089218377858719661939)
def q11EdgeS004G002082P04LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G002082P04LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G002082P04LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G002082P04LogP1 : Rat := ((21623006545301182089649 : Rat) / 1553909992104826855754161)
def q11EdgeS004G002082P04LogP2 : Rat := ((467554412058137761616524918156535338272943201 : Rat) / 2414636263563223061183655616640727677156068813921)
def q11EdgeS004G002082P04LogP3 : Rat := ((10109932112217558754794047619373533353059703845703208664994667026449 : Rat) / 3752127417249556565797418076117407274424625524200544462290616661230475281)
def q11EdgeS004G002082P04LogP4 : Rat := ((218607128235030877898600954509833886151615506582961270382786371358589792521171866972126401 : Rat) / 5830468285314562824701065326337742462119796681948299267535675912953912806887852657712707723394241)
def q11EdgeS004G002082P04LogP5 : Rat := ((4726943364675567522772537794718924992532024721517876056078352354215910919100429527425486396359230220890141723249 : Rat) / 9060022927200595694338609922775403786359547902768081371612771487882187176277985989923044164924647737526973578524779186801)
def q11EdgeS004G002082P04LogP6 : Rat := ((102210727313647789026725483758910812876008322701340523220260681193704661016961219869371252900647568785465025831387470401776895665549601 : Rat) / 14078460155275827954303992141955634548173173638963350702811877540302569700237847449660699679040382650404862657961206378249636478267632337152028961)
theorem q11EdgeS004G002082P04LogH6_exact : hsum (q11EdgeS004G002082P04LogY ^ 2) 6 0 = q11EdgeS004G002082P04LogH6 := by
  have hBridge1 : q11EdgeS004G002082P04LogY = N3.frac (147047633593) (1246559261369) := rfl
  have hInt2 : (1246559261369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1246559261369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1553909992104826855754161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (147047633593 : Int) * (147047633593 : Int) * (1553909992104826855754161 : Int) = (21623006545301182089649 : Int) * 1246559261369 * 1246559261369 := rfl
  have hBridge6 : (q11EdgeS004G002082P04LogY * q11EdgeS004G002082P04LogY) = N3.frac (21623006545301182089649) (1553909992104826855754161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G002082P04LogY ^ 2) = (q11EdgeS004G002082P04LogY * q11EdgeS004G002082P04LogY) := pow_two q11EdgeS004G002082P04LogY
  have hBridge8 : (q11EdgeS004G002082P04LogY ^ 2) = N3.frac (21623006545301182089649) (1553909992104826855754161) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G002082P04LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS004G002082P04LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS004G002082P04LogH5_exact : hsum (q11EdgeS004G002082P04LogY ^ 2) 5 1 = q11EdgeS004G002082P04LogH5 := by
  have hBridge1 : q11EdgeS004G002082P04LogY = N3.frac (147047633593) (1246559261369) := rfl
  have hInt2 : (1246559261369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1246559261369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1553909992104826855754161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (147047633593 : Int) * (147047633593 : Int) * (1553909992104826855754161 : Int) = (21623006545301182089649 : Int) * 1246559261369 * 1246559261369 := rfl
  have hBridge6 : (q11EdgeS004G002082P04LogY * q11EdgeS004G002082P04LogY) = N3.frac (21623006545301182089649) (1553909992104826855754161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G002082P04LogY ^ 2) = (q11EdgeS004G002082P04LogY * q11EdgeS004G002082P04LogY) := pow_two q11EdgeS004G002082P04LogY
  have hBridge8 : (q11EdgeS004G002082P04LogY ^ 2) = N3.frac (21623006545301182089649) (1553909992104826855754161) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G002082P04LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G002082P04LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (1553909992104826855754161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (21623006545301182089649 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1553909992104826855754161 * 1 := rfl
  have hBridge23 : ((q11EdgeS004G002082P04LogY ^ 2) * q11EdgeS004G002082P04LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G002082P04LogY ^ 2) * q11EdgeS004G002082P04LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G002082P04LogY ^ 2) * q11EdgeS004G002082P04LogH6)) = q11EdgeS004G002082P04LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G002082P04LogY ^ 2) 5 0 q11EdgeS004G002082P04LogH6 q11EdgeS004G002082P04LogH5 q11EdgeS004G002082P04LogH6_exact hBridge32
theorem q11EdgeS004G002082P04LogH4_exact : hsum (q11EdgeS004G002082P04LogY ^ 2) 4 2 = q11EdgeS004G002082P04LogH4 := by
  have hBridge1 : q11EdgeS004G002082P04LogY = N3.frac (147047633593) (1246559261369) := rfl
  have hInt2 : (1246559261369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1246559261369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1553909992104826855754161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (147047633593 : Int) * (147047633593 : Int) * (1553909992104826855754161 : Int) = (21623006545301182089649 : Int) * 1246559261369 * 1246559261369 := rfl
  have hBridge6 : (q11EdgeS004G002082P04LogY * q11EdgeS004G002082P04LogY) = N3.frac (21623006545301182089649) (1553909992104826855754161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G002082P04LogY ^ 2) = (q11EdgeS004G002082P04LogY * q11EdgeS004G002082P04LogY) := pow_two q11EdgeS004G002082P04LogY
  have hBridge8 : (q11EdgeS004G002082P04LogY ^ 2) = N3.frac (21623006545301182089649) (1553909992104826855754161) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G002082P04LogH4 = N3.frac (17287616972060806052102612) (153837089218377858719661939) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G002082P04LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (1553909992104826855754161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (17093009913153095413295771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (21623006545301182089649 : Int) * (1 : Int) * (17093009913153095413295771 : Int) = (21623006545301182089649 : Int) * 1553909992104826855754161 * 11 := rfl
  have hBridge23 : ((q11EdgeS004G002082P04LogY ^ 2) * q11EdgeS004G002082P04LogH5) = N3.frac (21623006545301182089649) (17093009913153095413295771) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (17093009913153095413295771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (153837089218377858719661939 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 17093009913153095413295771 + (21623006545301182089649 : Int) * 9) * (153837089218377858719661939 : Int) = (17287616972060806052102612 : Int) * 9 * 17093009913153095413295771 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G002082P04LogY ^ 2) * q11EdgeS004G002082P04LogH5)) = N3.frac (17287616972060806052102612) (153837089218377858719661939) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (153837089218377858719661939 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (153837089218377858719661939 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (17287616972060806052102612 : Int) * 153837089218377858719661939 = (17287616972060806052102612 : Int) * 153837089218377858719661939 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G002082P04LogY ^ 2) * q11EdgeS004G002082P04LogH5)) = q11EdgeS004G002082P04LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G002082P04LogY ^ 2) 4 1 q11EdgeS004G002082P04LogH5 q11EdgeS004G002082P04LogH4 q11EdgeS004G002082P04LogH5_exact hBridge32
theorem q11EdgeS004G002082P04LogH3_exact : hsum (q11EdgeS004G002082P04LogY ^ 2) 3 3 = q11EdgeS004G002082P04LogH3 := by
  have hBridge1 : q11EdgeS004G002082P04LogY = N3.frac (147047633593) (1246559261369) := rfl
  have hInt2 : (1246559261369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1246559261369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1553909992104826855754161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (147047633593 : Int) * (147047633593 : Int) * (1553909992104826855754161 : Int) = (21623006545301182089649 : Int) * 1246559261369 * 1246559261369 := rfl
  have hBridge6 : (q11EdgeS004G002082P04LogY * q11EdgeS004G002082P04LogY) = N3.frac (21623006545301182089649) (1553909992104826855754161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G002082P04LogY ^ 2) = (q11EdgeS004G002082P04LogY * q11EdgeS004G002082P04LogY) := pow_two q11EdgeS004G002082P04LogY
  have hBridge8 : (q11EdgeS004G002082P04LogY ^ 2) = N3.frac (21623006545301182089649) (1553909992104826855754161) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G002082P04LogH3 = N3.frac (241665661877335797341232916320761853813017130020495) (1673342930649313581400273342332024280269155688047253) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G002082P04LogH4 = N3.frac (17287616972060806052102612) (153837089218377858719661939) := rfl
  have hInt19 : (1553909992104826855754161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (153837089218377858719661939 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (239048990092759083057181906047432040038450812578179 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (21623006545301182089649 : Int) * (17287616972060806052102612 : Int) * (239048990092759083057181906047432040038450812578179 : Int) = (373810254939530612007287181904259110652331063188 : Int) * 1553909992104826855754161 * 153837089218377858719661939 := rfl
  have hBridge23 : ((q11EdgeS004G002082P04LogY ^ 2) * q11EdgeS004G002082P04LogH4) = N3.frac (373810254939530612007287181904259110652331063188) (239048990092759083057181906047432040038450812578179) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (239048990092759083057181906047432040038450812578179 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1673342930649313581400273342332024280269155688047253 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 239048990092759083057181906047432040038450812578179 + (373810254939530612007287181904259110652331063188 : Int) * 7) * (1673342930649313581400273342332024280269155688047253 : Int) = (241665661877335797341232916320761853813017130020495 : Int) * 7 * 239048990092759083057181906047432040038450812578179 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G002082P04LogY ^ 2) * q11EdgeS004G002082P04LogH4)) = N3.frac (241665661877335797341232916320761853813017130020495) (1673342930649313581400273342332024280269155688047253) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1673342930649313581400273342332024280269155688047253 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1673342930649313581400273342332024280269155688047253 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (241665661877335797341232916320761853813017130020495 : Int) * 1673342930649313581400273342332024280269155688047253 = (241665661877335797341232916320761853813017130020495 : Int) * 1673342930649313581400273342332024280269155688047253 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G002082P04LogY ^ 2) * q11EdgeS004G002082P04LogH4)) = q11EdgeS004G002082P04LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G002082P04LogY ^ 2) 3 2 q11EdgeS004G002082P04LogH4 q11EdgeS004G002082P04LogH3 q11EdgeS004G002082P04LogH4_exact hBridge32
theorem q11EdgeS004G002082P04LogH2_exact : hsum (q11EdgeS004G002082P04LogY ^ 2) 2 4 = q11EdgeS004G002082P04LogH2 := by
  have hBridge1 : q11EdgeS004G002082P04LogY = N3.frac (147047633593) (1246559261369) := rfl
  have hInt2 : (1246559261369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1246559261369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1553909992104826855754161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (147047633593 : Int) * (147047633593 : Int) * (1553909992104826855754161 : Int) = (21623006545301182089649 : Int) * 1246559261369 * 1246559261369 := rfl
  have hBridge6 : (q11EdgeS004G002082P04LogY * q11EdgeS004G002082P04LogY) = N3.frac (21623006545301182089649) (1553909992104826855754161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G002082P04LogY ^ 2) = (q11EdgeS004G002082P04LogY * q11EdgeS004G002082P04LogY) := pow_two q11EdgeS004G002082P04LogY
  have hBridge8 : (q11EdgeS004G002082P04LogY ^ 2) = N3.frac (21623006545301182089649) (1553909992104826855754161) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G002082P04LogH2 = N3.frac (375193141585240510229739316406858588019775578339086309571683035472029450144) (1857303071538530500069721947678116600840189634479269508833855247309085264095) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G002082P04LogH3 = N3.frac (241665661877335797341232916320761853813017130020495) (1673342930649313581400273342332024280269155688047253) := rfl
  have hInt19 : (1553909992104826855754161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1673342930649313581400273342332024280269155688047253 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (371460614307706100013944389535623320168037926895853901766771049461817052819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (21623006545301182089649 : Int) * (241665661877335797341232916320761853813017130020495 : Int) * (371460614307706100013944389535623320168037926895853901766771049461817052819 : Int) = (746505455506882043158985374247053570347530288646481560982397202042479465 : Int) * 1553909992104826855754161 * 1673342930649313581400273342332024280269155688047253 := rfl
  have hBridge23 : ((q11EdgeS004G002082P04LogY ^ 2) * q11EdgeS004G002082P04LogH3) = N3.frac (746505455506882043158985374247053570347530288646481560982397202042479465) (371460614307706100013944389535623320168037926895853901766771049461817052819) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (371460614307706100013944389535623320168037926895853901766771049461817052819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1857303071538530500069721947678116600840189634479269508833855247309085264095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 371460614307706100013944389535623320168037926895853901766771049461817052819 + (746505455506882043158985374247053570347530288646481560982397202042479465 : Int) * 5) * (1857303071538530500069721947678116600840189634479269508833855247309085264095 : Int) = (375193141585240510229739316406858588019775578339086309571683035472029450144 : Int) * 5 * 371460614307706100013944389535623320168037926895853901766771049461817052819 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G002082P04LogY ^ 2) * q11EdgeS004G002082P04LogH3)) = N3.frac (375193141585240510229739316406858588019775578339086309571683035472029450144) (1857303071538530500069721947678116600840189634479269508833855247309085264095) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1857303071538530500069721947678116600840189634479269508833855247309085264095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1857303071538530500069721947678116600840189634479269508833855247309085264095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (375193141585240510229739316406858588019775578339086309571683035472029450144 : Int) * 1857303071538530500069721947678116600840189634479269508833855247309085264095 = (375193141585240510229739316406858588019775578339086309571683035472029450144 : Int) * 1857303071538530500069721947678116600840189634479269508833855247309085264095 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G002082P04LogY ^ 2) * q11EdgeS004G002082P04LogH3)) = q11EdgeS004G002082P04LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G002082P04LogY ^ 2) 2 3 q11EdgeS004G002082P04LogH3 q11EdgeS004G002082P04LogH2 q11EdgeS004G002082P04LogH3_exact hBridge32
theorem q11EdgeS004G002082P04LogH1_exact : hsum (q11EdgeS004G002082P04LogY ^ 2) 1 5 = q11EdgeS004G002082P04LogH1 := by
  have hBridge1 : q11EdgeS004G002082P04LogY = N3.frac (147047633593) (1246559261369) := rfl
  have hInt2 : (1246559261369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1246559261369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1553909992104826855754161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (147047633593 : Int) * (147047633593 : Int) * (1553909992104826855754161 : Int) = (21623006545301182089649 : Int) * 1246559261369 * 1246559261369 := rfl
  have hBridge6 : (q11EdgeS004G002082P04LogY * q11EdgeS004G002082P04LogY) = N3.frac (21623006545301182089649) (1553909992104826855754161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G002082P04LogY ^ 2) = (q11EdgeS004G002082P04LogY * q11EdgeS004G002082P04LogY) := pow_two q11EdgeS004G002082P04LogY
  have hBridge8 : (q11EdgeS004G002082P04LogY ^ 2) = N3.frac (21623006545301182089649) (1553909992104826855754161) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G002082P04LogH1 = N3.frac (970140070833152634758177187395364075229787468901142040250195107575482940308173500935962012744009221) (2886081801230708598227027336537182518749299357564408137430159576912186839409487065567790323080149295) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G002082P04LogH2 = N3.frac (375193141585240510229739316406858588019775578339086309571683035472029450144) (1857303071538530500069721947678116600840189634479269508833855247309085264095) := rfl
  have hInt19 : (1553909992104826855754161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1857303071538530500069721947678116600840189634479269508833855247309085264095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2886081801230708598227027336537182518749299357564408137430159576912186839409487065567790323080149295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (21623006545301182089649 : Int) * (375193141585240510229739316406858588019775578339086309571683035472029450144 : Int) * (2886081801230708598227027336537182518749299357564408137430159576912186839409487065567790323080149295 : Int) = (8112803756249768682501408549636568980021016379672661106808581938087327171677812413365238383959456 : Int) * 1553909992104826855754161 * 1857303071538530500069721947678116600840189634479269508833855247309085264095 := rfl
  have hBridge23 : ((q11EdgeS004G002082P04LogY ^ 2) * q11EdgeS004G002082P04LogH2) = N3.frac (8112803756249768682501408549636568980021016379672661106808581938087327171677812413365238383959456) (2886081801230708598227027336537182518749299357564408137430159576912186839409487065567790323080149295) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2886081801230708598227027336537182518749299357564408137430159576912186839409487065567790323080149295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2886081801230708598227027336537182518749299357564408137430159576912186839409487065567790323080149295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2886081801230708598227027336537182518749299357564408137430159576912186839409487065567790323080149295 + (8112803756249768682501408549636568980021016379672661106808581938087327171677812413365238383959456 : Int) * 3) * (2886081801230708598227027336537182518749299357564408137430159576912186839409487065567790323080149295 : Int) = (970140070833152634758177187395364075229787468901142040250195107575482940308173500935962012744009221 : Int) * 3 * 2886081801230708598227027336537182518749299357564408137430159576912186839409487065567790323080149295 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G002082P04LogY ^ 2) * q11EdgeS004G002082P04LogH2)) = N3.frac (970140070833152634758177187395364075229787468901142040250195107575482940308173500935962012744009221) (2886081801230708598227027336537182518749299357564408137430159576912186839409487065567790323080149295) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2886081801230708598227027336537182518749299357564408137430159576912186839409487065567790323080149295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2886081801230708598227027336537182518749299357564408137430159576912186839409487065567790323080149295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (970140070833152634758177187395364075229787468901142040250195107575482940308173500935962012744009221 : Int) * 2886081801230708598227027336537182518749299357564408137430159576912186839409487065567790323080149295 = (970140070833152634758177187395364075229787468901142040250195107575482940308173500935962012744009221 : Int) * 2886081801230708598227027336537182518749299357564408137430159576912186839409487065567790323080149295 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G002082P04LogY ^ 2) * q11EdgeS004G002082P04LogH2)) = q11EdgeS004G002082P04LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G002082P04LogY ^ 2) 1 4 q11EdgeS004G002082P04LogH2 q11EdgeS004G002082P04LogH1 q11EdgeS004G002082P04LogH2_exact hBridge32
theorem q11EdgeS004G002082P04LogH0_exact : hsum (q11EdgeS004G002082P04LogY ^ 2) 0 6 = q11EdgeS004G002082P04LogH0 := by
  have hBridge1 : q11EdgeS004G002082P04LogY = N3.frac (147047633593) (1246559261369) := rfl
  have hInt2 : (1246559261369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1246559261369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1553909992104826855754161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (147047633593 : Int) * (147047633593 : Int) * (1553909992104826855754161 : Int) = (21623006545301182089649 : Int) * 1246559261369 * 1246559261369 := rfl
  have hBridge6 : (q11EdgeS004G002082P04LogY * q11EdgeS004G002082P04LogY) = N3.frac (21623006545301182089649) (1553909992104826855754161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G002082P04LogY ^ 2) = (q11EdgeS004G002082P04LogY * q11EdgeS004G002082P04LogY) := pow_two q11EdgeS004G002082P04LogY
  have hBridge8 : (q11EdgeS004G002082P04LogY ^ 2) = N3.frac (21623006545301182089649) (1553909992104826855754161) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G002082P04LogH0 = N3.frac (4505688694065779080535757729376107561024417715904921509072360309311799415986702085241603098292182055967405597480452602119924) (4484711348964294868697611911773824874247976211870200278948321886501682652257603065011906861637700630075851921369765697466495) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G002082P04LogH1 = N3.frac (970140070833152634758177187395364075229787468901142040250195107575482940308173500935962012744009221) (2886081801230708598227027336537182518749299357564408137430159576912186839409487065567790323080149295) := rfl
  have hInt19 : (1553909992104826855754161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2886081801230708598227027336537182518749299357564408137430159576912186839409487065567790323080149295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (4484711348964294868697611911773824874247976211870200278948321886501682652257603065011906861637700630075851921369765697466495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (21623006545301182089649 : Int) * (970140070833152634758177187395364075229787468901142040250195107575482940308173500935962012744009221 : Int) * (4484711348964294868697611911773824874247976211870200278948321886501682652257603065011906861637700630075851921369765697466495 : Int) = (20977345101484211838145817602282686776441504034721230124038422810116763729099020229696236654481425891553676110686904653429 : Int) * 1553909992104826855754161 * 2886081801230708598227027336537182518749299357564408137430159576912186839409487065567790323080149295 := rfl
  have hBridge23 : ((q11EdgeS004G002082P04LogY ^ 2) * q11EdgeS004G002082P04LogH1) = N3.frac (20977345101484211838145817602282686776441504034721230124038422810116763729099020229696236654481425891553676110686904653429) (4484711348964294868697611911773824874247976211870200278948321886501682652257603065011906861637700630075851921369765697466495) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4484711348964294868697611911773824874247976211870200278948321886501682652257603065011906861637700630075851921369765697466495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (4484711348964294868697611911773824874247976211870200278948321886501682652257603065011906861637700630075851921369765697466495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 4484711348964294868697611911773824874247976211870200278948321886501682652257603065011906861637700630075851921369765697466495 + (20977345101484211838145817602282686776441504034721230124038422810116763729099020229696236654481425891553676110686904653429 : Int) * 1) * (4484711348964294868697611911773824874247976211870200278948321886501682652257603065011906861637700630075851921369765697466495 : Int) = (4505688694065779080535757729376107561024417715904921509072360309311799415986702085241603098292182055967405597480452602119924 : Int) * 1 * 4484711348964294868697611911773824874247976211870200278948321886501682652257603065011906861637700630075851921369765697466495 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G002082P04LogY ^ 2) * q11EdgeS004G002082P04LogH1)) = N3.frac (4505688694065779080535757729376107561024417715904921509072360309311799415986702085241603098292182055967405597480452602119924) (4484711348964294868697611911773824874247976211870200278948321886501682652257603065011906861637700630075851921369765697466495) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (4484711348964294868697611911773824874247976211870200278948321886501682652257603065011906861637700630075851921369765697466495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4484711348964294868697611911773824874247976211870200278948321886501682652257603065011906861637700630075851921369765697466495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (4505688694065779080535757729376107561024417715904921509072360309311799415986702085241603098292182055967405597480452602119924 : Int) * 4484711348964294868697611911773824874247976211870200278948321886501682652257603065011906861637700630075851921369765697466495 = (4505688694065779080535757729376107561024417715904921509072360309311799415986702085241603098292182055967405597480452602119924 : Int) * 4484711348964294868697611911773824874247976211870200278948321886501682652257603065011906861637700630075851921369765697466495 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G002082P04LogY ^ 2) * q11EdgeS004G002082P04LogH1)) = q11EdgeS004G002082P04LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G002082P04LogY ^ 2) 0 5 q11EdgeS004G002082P04LogH1 q11EdgeS004G002082P04LogH0 q11EdgeS004G002082P04LogH1_exact hBridge32
theorem q11EdgeS004G002082P04LogP0_exact : (q11EdgeS004G002082P04LogY ^ 2) ^ (0 : Nat) = q11EdgeS004G002082P04LogP0 := by
  have hBridge1 : q11EdgeS004G002082P04LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G002082P04LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS004G002082P04LogP1_exact : (q11EdgeS004G002082P04LogY ^ 2) ^ (1 : Nat) = q11EdgeS004G002082P04LogP1 := by
  have hBridge1 : q11EdgeS004G002082P04LogP1 = N3.frac (21623006545301182089649) (1553909992104826855754161) := rfl
  have hBridge2 : q11EdgeS004G002082P04LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G002082P04LogY = N3.frac (147047633593) (1246559261369) := rfl
  have hInt4 : (1246559261369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1246559261369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1553909992104826855754161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (147047633593 : Int) * (147047633593 : Int) * (1553909992104826855754161 : Int) = (21623006545301182089649 : Int) * 1246559261369 * 1246559261369 := rfl
  have hBridge8 : (q11EdgeS004G002082P04LogY * q11EdgeS004G002082P04LogY) = N3.frac (21623006545301182089649) (1553909992104826855754161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G002082P04LogY ^ 2) = (q11EdgeS004G002082P04LogY * q11EdgeS004G002082P04LogY) := pow_two q11EdgeS004G002082P04LogY
  have hBridge10 : (q11EdgeS004G002082P04LogY ^ 2) = N3.frac (21623006545301182089649) (1553909992104826855754161) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1553909992104826855754161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1553909992104826855754161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (21623006545301182089649 : Int) * (1553909992104826855754161 : Int) = (21623006545301182089649 : Int) * 1 * 1553909992104826855754161 := rfl
  have hBridge15 : (q11EdgeS004G002082P04LogP0 * (q11EdgeS004G002082P04LogY ^ 2)) = N3.frac (21623006545301182089649) (1553909992104826855754161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1553909992104826855754161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1553909992104826855754161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (21623006545301182089649 : Int) * 1553909992104826855754161 = (21623006545301182089649 : Int) * 1553909992104826855754161 := rfl
  have hBridge19 : (q11EdgeS004G002082P04LogP0 * (q11EdgeS004G002082P04LogY ^ 2)) = q11EdgeS004G002082P04LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G002082P04LogY ^ 2) 0 q11EdgeS004G002082P04LogP0 q11EdgeS004G002082P04LogP1 q11EdgeS004G002082P04LogP0_exact hBridge19
theorem q11EdgeS004G002082P04LogP2_exact : (q11EdgeS004G002082P04LogY ^ 2) ^ (2 : Nat) = q11EdgeS004G002082P04LogP2 := by
  have hBridge1 : q11EdgeS004G002082P04LogP2 = N3.frac (467554412058137761616524918156535338272943201) (2414636263563223061183655616640727677156068813921) := rfl
  have hBridge2 : q11EdgeS004G002082P04LogP1 = N3.frac (21623006545301182089649) (1553909992104826855754161) := rfl
  have hBridge3 : q11EdgeS004G002082P04LogY = N3.frac (147047633593) (1246559261369) := rfl
  have hInt4 : (1246559261369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1246559261369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1553909992104826855754161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (147047633593 : Int) * (147047633593 : Int) * (1553909992104826855754161 : Int) = (21623006545301182089649 : Int) * 1246559261369 * 1246559261369 := rfl
  have hBridge8 : (q11EdgeS004G002082P04LogY * q11EdgeS004G002082P04LogY) = N3.frac (21623006545301182089649) (1553909992104826855754161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G002082P04LogY ^ 2) = (q11EdgeS004G002082P04LogY * q11EdgeS004G002082P04LogY) := pow_two q11EdgeS004G002082P04LogY
  have hBridge10 : (q11EdgeS004G002082P04LogY ^ 2) = N3.frac (21623006545301182089649) (1553909992104826855754161) := hBridge9.trans hBridge8
  have hInt11 : (1553909992104826855754161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1553909992104826855754161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2414636263563223061183655616640727677156068813921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (21623006545301182089649 : Int) * (21623006545301182089649 : Int) * (2414636263563223061183655616640727677156068813921 : Int) = (467554412058137761616524918156535338272943201 : Int) * 1553909992104826855754161 * 1553909992104826855754161 := rfl
  have hBridge15 : (q11EdgeS004G002082P04LogP1 * (q11EdgeS004G002082P04LogY ^ 2)) = N3.frac (467554412058137761616524918156535338272943201) (2414636263563223061183655616640727677156068813921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2414636263563223061183655616640727677156068813921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2414636263563223061183655616640727677156068813921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (467554412058137761616524918156535338272943201 : Int) * 2414636263563223061183655616640727677156068813921 = (467554412058137761616524918156535338272943201 : Int) * 2414636263563223061183655616640727677156068813921 := rfl
  have hBridge19 : (q11EdgeS004G002082P04LogP1 * (q11EdgeS004G002082P04LogY ^ 2)) = q11EdgeS004G002082P04LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G002082P04LogY ^ 2) 1 q11EdgeS004G002082P04LogP1 q11EdgeS004G002082P04LogP2 q11EdgeS004G002082P04LogP1_exact hBridge19
theorem q11EdgeS004G002082P04LogP3_exact : (q11EdgeS004G002082P04LogY ^ 2) ^ (3 : Nat) = q11EdgeS004G002082P04LogP3 := by
  have hBridge1 : q11EdgeS004G002082P04LogP3 = N3.frac (10109932112217558754794047619373533353059703845703208664994667026449) (3752127417249556565797418076117407274424625524200544462290616661230475281) := rfl
  have hBridge2 : q11EdgeS004G002082P04LogP2 = N3.frac (467554412058137761616524918156535338272943201) (2414636263563223061183655616640727677156068813921) := rfl
  have hBridge3 : q11EdgeS004G002082P04LogY = N3.frac (147047633593) (1246559261369) := rfl
  have hInt4 : (1246559261369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1246559261369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1553909992104826855754161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (147047633593 : Int) * (147047633593 : Int) * (1553909992104826855754161 : Int) = (21623006545301182089649 : Int) * 1246559261369 * 1246559261369 := rfl
  have hBridge8 : (q11EdgeS004G002082P04LogY * q11EdgeS004G002082P04LogY) = N3.frac (21623006545301182089649) (1553909992104826855754161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G002082P04LogY ^ 2) = (q11EdgeS004G002082P04LogY * q11EdgeS004G002082P04LogY) := pow_two q11EdgeS004G002082P04LogY
  have hBridge10 : (q11EdgeS004G002082P04LogY ^ 2) = N3.frac (21623006545301182089649) (1553909992104826855754161) := hBridge9.trans hBridge8
  have hInt11 : (2414636263563223061183655616640727677156068813921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1553909992104826855754161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3752127417249556565797418076117407274424625524200544462290616661230475281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (467554412058137761616524918156535338272943201 : Int) * (21623006545301182089649 : Int) * (3752127417249556565797418076117407274424625524200544462290616661230475281 : Int) = (10109932112217558754794047619373533353059703845703208664994667026449 : Int) * 2414636263563223061183655616640727677156068813921 * 1553909992104826855754161 := rfl
  have hBridge15 : (q11EdgeS004G002082P04LogP2 * (q11EdgeS004G002082P04LogY ^ 2)) = N3.frac (10109932112217558754794047619373533353059703845703208664994667026449) (3752127417249556565797418076117407274424625524200544462290616661230475281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3752127417249556565797418076117407274424625524200544462290616661230475281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3752127417249556565797418076117407274424625524200544462290616661230475281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (10109932112217558754794047619373533353059703845703208664994667026449 : Int) * 3752127417249556565797418076117407274424625524200544462290616661230475281 = (10109932112217558754794047619373533353059703845703208664994667026449 : Int) * 3752127417249556565797418076117407274424625524200544462290616661230475281 := rfl
  have hBridge19 : (q11EdgeS004G002082P04LogP2 * (q11EdgeS004G002082P04LogY ^ 2)) = q11EdgeS004G002082P04LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G002082P04LogY ^ 2) 2 q11EdgeS004G002082P04LogP2 q11EdgeS004G002082P04LogP3 q11EdgeS004G002082P04LogP2_exact hBridge19
theorem q11EdgeS004G002082P04LogP4_exact : (q11EdgeS004G002082P04LogY ^ 2) ^ (4 : Nat) = q11EdgeS004G002082P04LogP4 := by
  have hBridge1 : q11EdgeS004G002082P04LogP4 = N3.frac (218607128235030877898600954509833886151615506582961270382786371358589792521171866972126401) (5830468285314562824701065326337742462119796681948299267535675912953912806887852657712707723394241) := rfl
  have hBridge2 : q11EdgeS004G002082P04LogP3 = N3.frac (10109932112217558754794047619373533353059703845703208664994667026449) (3752127417249556565797418076117407274424625524200544462290616661230475281) := rfl
  have hBridge3 : q11EdgeS004G002082P04LogY = N3.frac (147047633593) (1246559261369) := rfl
  have hInt4 : (1246559261369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1246559261369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1553909992104826855754161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (147047633593 : Int) * (147047633593 : Int) * (1553909992104826855754161 : Int) = (21623006545301182089649 : Int) * 1246559261369 * 1246559261369 := rfl
  have hBridge8 : (q11EdgeS004G002082P04LogY * q11EdgeS004G002082P04LogY) = N3.frac (21623006545301182089649) (1553909992104826855754161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G002082P04LogY ^ 2) = (q11EdgeS004G002082P04LogY * q11EdgeS004G002082P04LogY) := pow_two q11EdgeS004G002082P04LogY
  have hBridge10 : (q11EdgeS004G002082P04LogY ^ 2) = N3.frac (21623006545301182089649) (1553909992104826855754161) := hBridge9.trans hBridge8
  have hInt11 : (3752127417249556565797418076117407274424625524200544462290616661230475281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1553909992104826855754161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5830468285314562824701065326337742462119796681948299267535675912953912806887852657712707723394241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (10109932112217558754794047619373533353059703845703208664994667026449 : Int) * (21623006545301182089649 : Int) * (5830468285314562824701065326337742462119796681948299267535675912953912806887852657712707723394241 : Int) = (218607128235030877898600954509833886151615506582961270382786371358589792521171866972126401 : Int) * 3752127417249556565797418076117407274424625524200544462290616661230475281 * 1553909992104826855754161 := rfl
  have hBridge15 : (q11EdgeS004G002082P04LogP3 * (q11EdgeS004G002082P04LogY ^ 2)) = N3.frac (218607128235030877898600954509833886151615506582961270382786371358589792521171866972126401) (5830468285314562824701065326337742462119796681948299267535675912953912806887852657712707723394241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5830468285314562824701065326337742462119796681948299267535675912953912806887852657712707723394241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5830468285314562824701065326337742462119796681948299267535675912953912806887852657712707723394241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (218607128235030877898600954509833886151615506582961270382786371358589792521171866972126401 : Int) * 5830468285314562824701065326337742462119796681948299267535675912953912806887852657712707723394241 = (218607128235030877898600954509833886151615506582961270382786371358589792521171866972126401 : Int) * 5830468285314562824701065326337742462119796681948299267535675912953912806887852657712707723394241 := rfl
  have hBridge19 : (q11EdgeS004G002082P04LogP3 * (q11EdgeS004G002082P04LogY ^ 2)) = q11EdgeS004G002082P04LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G002082P04LogY ^ 2) 3 q11EdgeS004G002082P04LogP3 q11EdgeS004G002082P04LogP4 q11EdgeS004G002082P04LogP3_exact hBridge19
theorem q11EdgeS004G002082P04LogP5_exact : (q11EdgeS004G002082P04LogY ^ 2) ^ (5 : Nat) = q11EdgeS004G002082P04LogP5 := by
  have hBridge1 : q11EdgeS004G002082P04LogP5 = N3.frac (4726943364675567522772537794718924992532024721517876056078352354215910919100429527425486396359230220890141723249) (9060022927200595694338609922775403786359547902768081371612771487882187176277985989923044164924647737526973578524779186801) := rfl
  have hBridge2 : q11EdgeS004G002082P04LogP4 = N3.frac (218607128235030877898600954509833886151615506582961270382786371358589792521171866972126401) (5830468285314562824701065326337742462119796681948299267535675912953912806887852657712707723394241) := rfl
  have hBridge3 : q11EdgeS004G002082P04LogY = N3.frac (147047633593) (1246559261369) := rfl
  have hInt4 : (1246559261369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1246559261369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1553909992104826855754161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (147047633593 : Int) * (147047633593 : Int) * (1553909992104826855754161 : Int) = (21623006545301182089649 : Int) * 1246559261369 * 1246559261369 := rfl
  have hBridge8 : (q11EdgeS004G002082P04LogY * q11EdgeS004G002082P04LogY) = N3.frac (21623006545301182089649) (1553909992104826855754161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G002082P04LogY ^ 2) = (q11EdgeS004G002082P04LogY * q11EdgeS004G002082P04LogY) := pow_two q11EdgeS004G002082P04LogY
  have hBridge10 : (q11EdgeS004G002082P04LogY ^ 2) = N3.frac (21623006545301182089649) (1553909992104826855754161) := hBridge9.trans hBridge8
  have hInt11 : (5830468285314562824701065326337742462119796681948299267535675912953912806887852657712707723394241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1553909992104826855754161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (9060022927200595694338609922775403786359547902768081371612771487882187176277985989923044164924647737526973578524779186801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (218607128235030877898600954509833886151615506582961270382786371358589792521171866972126401 : Int) * (21623006545301182089649 : Int) * (9060022927200595694338609922775403786359547902768081371612771487882187176277985989923044164924647737526973578524779186801 : Int) = (4726943364675567522772537794718924992532024721517876056078352354215910919100429527425486396359230220890141723249 : Int) * 5830468285314562824701065326337742462119796681948299267535675912953912806887852657712707723394241 * 1553909992104826855754161 := rfl
  have hBridge15 : (q11EdgeS004G002082P04LogP4 * (q11EdgeS004G002082P04LogY ^ 2)) = N3.frac (4726943364675567522772537794718924992532024721517876056078352354215910919100429527425486396359230220890141723249) (9060022927200595694338609922775403786359547902768081371612771487882187176277985989923044164924647737526973578524779186801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (9060022927200595694338609922775403786359547902768081371612771487882187176277985989923044164924647737526973578524779186801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (9060022927200595694338609922775403786359547902768081371612771487882187176277985989923044164924647737526973578524779186801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (4726943364675567522772537794718924992532024721517876056078352354215910919100429527425486396359230220890141723249 : Int) * 9060022927200595694338609922775403786359547902768081371612771487882187176277985989923044164924647737526973578524779186801 = (4726943364675567522772537794718924992532024721517876056078352354215910919100429527425486396359230220890141723249 : Int) * 9060022927200595694338609922775403786359547902768081371612771487882187176277985989923044164924647737526973578524779186801 := rfl
  have hBridge19 : (q11EdgeS004G002082P04LogP4 * (q11EdgeS004G002082P04LogY ^ 2)) = q11EdgeS004G002082P04LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G002082P04LogY ^ 2) 4 q11EdgeS004G002082P04LogP4 q11EdgeS004G002082P04LogP5 q11EdgeS004G002082P04LogP4_exact hBridge19
theorem q11EdgeS004G002082P04LogP6_exact : (q11EdgeS004G002082P04LogY ^ 2) ^ (6 : Nat) = q11EdgeS004G002082P04LogP6 := by
  have hBridge1 : q11EdgeS004G002082P04LogP6 = N3.frac (102210727313647789026725483758910812876008322701340523220260681193704661016961219869371252900647568785465025831387470401776895665549601) (14078460155275827954303992141955634548173173638963350702811877540302569700237847449660699679040382650404862657961206378249636478267632337152028961) := rfl
  have hBridge2 : q11EdgeS004G002082P04LogP5 = N3.frac (4726943364675567522772537794718924992532024721517876056078352354215910919100429527425486396359230220890141723249) (9060022927200595694338609922775403786359547902768081371612771487882187176277985989923044164924647737526973578524779186801) := rfl
  have hBridge3 : q11EdgeS004G002082P04LogY = N3.frac (147047633593) (1246559261369) := rfl
  have hInt4 : (1246559261369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1246559261369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1553909992104826855754161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (147047633593 : Int) * (147047633593 : Int) * (1553909992104826855754161 : Int) = (21623006545301182089649 : Int) * 1246559261369 * 1246559261369 := rfl
  have hBridge8 : (q11EdgeS004G002082P04LogY * q11EdgeS004G002082P04LogY) = N3.frac (21623006545301182089649) (1553909992104826855754161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G002082P04LogY ^ 2) = (q11EdgeS004G002082P04LogY * q11EdgeS004G002082P04LogY) := pow_two q11EdgeS004G002082P04LogY
  have hBridge10 : (q11EdgeS004G002082P04LogY ^ 2) = N3.frac (21623006545301182089649) (1553909992104826855754161) := hBridge9.trans hBridge8
  have hInt11 : (9060022927200595694338609922775403786359547902768081371612771487882187176277985989923044164924647737526973578524779186801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1553909992104826855754161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (14078460155275827954303992141955634548173173638963350702811877540302569700237847449660699679040382650404862657961206378249636478267632337152028961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (4726943364675567522772537794718924992532024721517876056078352354215910919100429527425486396359230220890141723249 : Int) * (21623006545301182089649 : Int) * (14078460155275827954303992141955634548173173638963350702811877540302569700237847449660699679040382650404862657961206378249636478267632337152028961 : Int) = (102210727313647789026725483758910812876008322701340523220260681193704661016961219869371252900647568785465025831387470401776895665549601 : Int) * 9060022927200595694338609922775403786359547902768081371612771487882187176277985989923044164924647737526973578524779186801 * 1553909992104826855754161 := rfl
  have hBridge15 : (q11EdgeS004G002082P04LogP5 * (q11EdgeS004G002082P04LogY ^ 2)) = N3.frac (102210727313647789026725483758910812876008322701340523220260681193704661016961219869371252900647568785465025831387470401776895665549601) (14078460155275827954303992141955634548173173638963350702811877540302569700237847449660699679040382650404862657961206378249636478267632337152028961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (14078460155275827954303992141955634548173173638963350702811877540302569700237847449660699679040382650404862657961206378249636478267632337152028961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (14078460155275827954303992141955634548173173638963350702811877540302569700237847449660699679040382650404862657961206378249636478267632337152028961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (102210727313647789026725483758910812876008322701340523220260681193704661016961219869371252900647568785465025831387470401776895665549601 : Int) * 14078460155275827954303992141955634548173173638963350702811877540302569700237847449660699679040382650404862657961206378249636478267632337152028961 = (102210727313647789026725483758910812876008322701340523220260681193704661016961219869371252900647568785465025831387470401776895665549601 : Int) * 14078460155275827954303992141955634548173173638963350702811877540302569700237847449660699679040382650404862657961206378249636478267632337152028961 := rfl
  have hBridge19 : (q11EdgeS004G002082P04LogP5 * (q11EdgeS004G002082P04LogY ^ 2)) = q11EdgeS004G002082P04LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G002082P04LogY ^ 2) 5 q11EdgeS004G002082P04LogP5 q11EdgeS004G002082P04LogP6 q11EdgeS004G002082P04LogP5_exact hBridge19
def q11EdgeS004G002082P04LogPositive : QI := ⟨((1022739711369 : Rat) / 1099511627776), ((511369855687 : Rat) / 549755813888)⟩
theorem q11EdgeS004G002082P04LogPositive_exact : logPos q11EdgeS004G002082P04LogArgument q11EdgeS004G002082P04LogK = q11EdgeS004G002082P04LogPositive := by
  refine q11LogPos082_exact q11EdgeS004G002082P04LogArgument q11EdgeS004G002082P04LogK q11EdgeS004G002082P04LogDown q11EdgeS004G002082P04LogUp q11EdgeS004G002082P04LogY q11EdgeS004G002082P04LogH0 q11EdgeS004G002082P04LogP6 q11EdgeS004G002082P04LogPositive
    q11EdgeS004G002082P04LogDown_exact q11EdgeS004G002082P04LogUp_exact q11EdgeS004G002082P04LogY_exact q11EdgeS004G002082P04LogH0_exact q11EdgeS004G002082P04LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G002082P04LogDown = N3.frac (696803447481) (549755813888) := rfl
  have hBridge5 : q11EdgeS004G002082P04LogUp = N3.frac (1393606894963) (1099511627776) := rfl
  have hBridge6 : q11EdgeS004G002082P04LogY = N3.frac (147047633593) (1246559261369) := rfl
  have hBridge7 : q11EdgeS004G002082P04LogH0 = N3.frac (4505688694065779080535757729376107561024417715904921509072360309311799415986702085241603098292182055967405597480452602119924) (4484711348964294868697611911773824874247976211870200278948321886501682652257603065011906861637700630075851921369765697466495) := rfl
  have hBridge8 : q11EdgeS004G002082P04LogP6 = N3.frac (102210727313647789026725483758910812876008322701340523220260681193704661016961219869371252900647568785465025831387470401776895665549601) (14078460155275827954303992141955634548173173638963350702811877540302569700237847449660699679040382650404862657961206378249636478267632337152028961) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (696803447481 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 696803447480 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS004G002082P04LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (1246559261369 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1246559261368 rfl
  have hInt15 : (0 : Int) * 1246559261369 ≤ (147047633593 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 147047633593 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS004G002082P04LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (1246559261369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (4484711348964294868697611911773824874247976211870200278948321886501682652257603065011906861637700630075851921369765697466495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (5590458466618103014677611943754995129830516536011999509827917890959594178373878557035633104633314979110899877546114594562427121825331655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (147047633593 : Int) * (4505688694065779080535757729376107561024417715904921509072360309311799415986702085241603098292182055967405597480452602119924 : Int) * (5590458466618103014677611943754995129830516536011999509827917890959594178373878557035633104633314979110899877546114594562427121825331655 : Int) = (662550860169107355674706540723915517122075464014564866491497064087357626513523954791056305277602351022344477449122838216333999397006932 : Int) * 1246559261369 * 4484711348964294868697611911773824874247976211870200278948321886501682652257603065011906861637700630075851921369765697466495 := rfl
  have hBridge21 : (q11EdgeS004G002082P04LogY * q11EdgeS004G002082P04LogH0) = N3.frac (662550860169107355674706540723915517122075464014564866491497064087357626513523954791056305277602351022344477449122838216333999397006932) (5590458466618103014677611943754995129830516536011999509827917890959594178373878557035633104633314979110899877546114594562427121825331655) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (5590458466618103014677611943754995129830516536011999509827917890959594178373878557035633104633314979110899877546114594562427121825331655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (5590458466618103014677611943754995129830516536011999509827917890959594178373878557035633104633314979110899877546114594562427121825331655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (662550860169107355674706540723915517122075464014564866491497064087357626513523954791056305277602351022344477449122838216333999397006932 : Int) * (5590458466618103014677611943754995129830516536011999509827917890959594178373878557035633104633314979110899877546114594562427121825331655 : Int) = (1325101720338214711349413081447831034244150928029129732982994128174715253027047909582112610555204702044688954898245676432667998794013864 : Int) * 1 * 5590458466618103014677611943754995129830516536011999509827917890959594178373878557035633104633314979110899877546114594562427121825331655 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS004G002082P04LogY * q11EdgeS004G002082P04LogH0)) = N3.frac (1325101720338214711349413081447831034244150928029129732982994128174715253027047909582112610555204702044688954898245676432667998794013864) (5590458466618103014677611943754995129830516536011999509827917890959594178373878557035633104633314979110899877546114594562427121825331655) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (1246559261369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (14078460155275827954303992141955634548173173638963350702811877540302569700237847449660699679040382650404862657961206378249636478267632337152028961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (17549634892373533143177106728964195997538449379686736330958481097999651814301130860467542201572314767411808143714011510327038475442058186900692398683856507609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (147047633593 : Int) * (102210727313647789026725483758910812876008322701340523220260681193704661016961219869371252900647568785465025831387470401776895665549601 : Int) * (17549634892373533143177106728964195997538449379686736330958481097999651814301130860467542201572314767411808143714011510327038475442058186900692398683856507609 : Int) = (15029845579291317269056495020375989560557058377005225228415801082116468851478384217641615319821762127191325142570144946451621449960727600815346393 : Int) * 1246559261369 * 14078460155275827954303992141955634548173173638963350702811877540302569700237847449660699679040382650404862657961206378249636478267632337152028961 := rfl
  have hBridge31 : (q11EdgeS004G002082P04LogY * q11EdgeS004G002082P04LogP6) = N3.frac (15029845579291317269056495020375989560557058377005225228415801082116468851478384217641615319821762127191325142570144946451621449960727600815346393) (17549634892373533143177106728964195997538449379686736330958481097999651814301130860467542201572314767411808143714011510327038475442058186900692398683856507609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (1246559261369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1246559261369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1553909992104826855754161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (147047633593 : Int) * (147047633593 : Int) * (1553909992104826855754161 : Int) = (21623006545301182089649 : Int) * 1246559261369 * 1246559261369 := rfl
  have hBridge36 : (q11EdgeS004G002082P04LogY * q11EdgeS004G002082P04LogY) = N3.frac (21623006545301182089649) (1553909992104826855754161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS004G002082P04LogY ^ 2) = (q11EdgeS004G002082P04LogY * q11EdgeS004G002082P04LogY) := pow_two q11EdgeS004G002082P04LogY
  have hBridge38 : (q11EdgeS004G002082P04LogY ^ 2) = N3.frac (21623006545301182089649) (1553909992104826855754161) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1553909992104826855754161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1553909992104826855754161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 1553909992104826855754161 - (21623006545301182089649 : Int) * 1) * (1553909992104826855754161 : Int) = (1532286985559525673664512 : Int) * 1 * 1553909992104826855754161 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS004G002082P04LogY ^ 2)) = N3.frac (1532286985559525673664512) (1553909992104826855754161) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (17549634892373533143177106728964195997538449379686736330958481097999651814301130860467542201572314767411808143714011510327038475442058186900692398683856507609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (1553909992104826855754161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (17305427781232285362439873963912080075817145068802287105453287151831468708700483836232624402767648536244598710173950968858805061150612152686160463213077987328 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (1532286985559525673664512 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (15029845579291317269056495020375989560557058377005225228415801082116468851478384217641615319821762127191325142570144946451621449960727600815346393 : Int) * 1553909992104826855754161 * (17305427781232285362439873963912080075817145068802287105453287151831468708700483836232624402767648536244598710173950968858805061150612152686160463213077987328 : Int) = (15029845579291317269056495020375989560557058377005225228415801082116468851478384217641615319821762127191325142570144946451621449960727600815346393 : Int) * 17549634892373533143177106728964195997538449379686736330958481097999651814301130860467542201572314767411808143714011510327038475442058186900692398683856507609 * (1532286985559525673664512 : Int) := rfl
  have hBridge49 : ((q11EdgeS004G002082P04LogY * q11EdgeS004G002082P04LogP6) / ((1 : Rat) - (q11EdgeS004G002082P04LogY ^ 2))) = N3.frac (15029845579291317269056495020375989560557058377005225228415801082116468851478384217641615319821762127191325142570144946451621449960727600815346393) (17305427781232285362439873963912080075817145068802287105453287151831468708700483836232624402767648536244598710173950968858805061150612152686160463213077987328) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (17305427781232285362439873963912080075817145068802287105453287151831468708700483836232624402767648536244598710173950968858805061150612152686160463213077987328 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (8652713890616142681219936981956040037908572534401143552726643575915734354350241918116312201383824268122299355086975484429402530575306076343080231606538993664 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (15029845579291317269056495020375989560557058377005225228415801082116468851478384217641615319821762127191325142570144946451621449960727600815346393 : Int) * (8652713890616142681219936981956040037908572534401143552726643575915734354350241918116312201383824268122299355086975484429402530575306076343080231606538993664 : Int) = (15029845579291317269056495020375989560557058377005225228415801082116468851478384217641615319821762127191325142570144946451621449960727600815346393 : Int) * 1 * 17305427781232285362439873963912080075817145068802287105453287151831468708700483836232624402767648536244598710173950968858805061150612152686160463213077987328 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS004G002082P04LogY * q11EdgeS004G002082P04LogP6) / ((1 : Rat) - (q11EdgeS004G002082P04LogY ^ 2)))) = N3.frac (15029845579291317269056495020375989560557058377005225228415801082116468851478384217641615319821762127191325142570144946451621449960727600815346393) (8652713890616142681219936981956040037908572534401143552726643575915734354350241918116312201383824268122299355086975484429402530575306076343080231606538993664) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge60 : (q11EdgeS004G002082P04LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS004G002082P04LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge61 : (q11EdgeS004G002082P04LogK : Rat) = N3.frac (1) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS004G002082P04LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((1393606894963 : Int) * 549755813888 - (696803447481 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge70 : (q11EdgeS004G002082P04LogUp - q11EdgeS004G002082P04LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1393606894962 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (696803447481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 549755813888 * (1393606894962 : Int) = (1 : Int) * 1099511627776 * (696803447481 : Int) := rfl
  have hBridge76 : ((q11EdgeS004G002082P04LogUp - q11EdgeS004G002082P04LogDown) / q11EdgeS004G002082P04LogDown) = N3.frac (1) (1393606894962) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (5590458466618103014677611943754995129830516536011999509827917890959594178373878557035633104633314979110899877546114594562427121825331655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (8652713890616142681219936981956040037908572534401143552726643575915734354350241918116312201383824268122299355086975484429402530575306076343080231606538993664 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (1427697791951663542401289602022746606254914468176188686199896190026096168467789916489191513228331004240179393589350954930851417544925502596608238215078933954560 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((1325101720338214711349413081447831034244150928029129732982994128174715253027047909582112610555204702044688954898245676432667998794013864 : Int) * 8652713890616142681219936981956040037908572534401143552726643575915734354350241918116312201383824268122299355086975484429402530575306076343080231606538993664 - (15029845579291317269056495020375989560557058377005225228415801082116468851478384217641615319821762127191325142570144946451621449960727600815346393 : Int) * 5590458466618103014677611943754995129830516536011999509827917890959594178373878557035633104633314979110899877546114594562427121825331655) * (1427697791951663542401289602022746606254914468176188686199896190026096168467789916489191513228331004240179393589350954930851417544925502596608238215078933954560 : Int) = (338406020100317514326497069394426557833592034855760232246642425815919914911505544716020832102388826243695476514582281328230310883957977771617965419288503310883 : Int) * 5590458466618103014677611943754995129830516536011999509827917890959594178373878557035633104633314979110899877546114594562427121825331655 * 8652713890616142681219936981956040037908572534401143552726643575915734354350241918116312201383824268122299355086975484429402530575306076343080231606538993664 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS004G002082P04LogY * q11EdgeS004G002082P04LogH0)) - ((2 : Rat) * ((q11EdgeS004G002082P04LogY * q11EdgeS004G002082P04LogP6) / ((1 : Rat) - (q11EdgeS004G002082P04LogY ^ 2))))) = N3.frac (338406020100317514326497069394426557833592034855760232246642425815919914911505544716020832102388826243695476514582281328230310883957977771617965419288503310883) (1427697791951663542401289602022746606254914468176188686199896190026096168467789916489191513228331004240179393589350954930851417544925502596608238215078933954560) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS004G002082P04LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (1427697791951663542401289602022746606254914468176188686199896190026096168467789916489191513228331004240179393589350954930851417544925502596608238215078933954560 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (136155871577421526184205017282747898698321768586748951549520129206285111281184188507956649134476757453935565337119193547330037836544561633740257092960256000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((338406020100317514326497069394426557833592034855760232246642425815919914911505544716020832102388826243695476514582281328230310883957977771617965419288503310883 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 1427697791951663542401289602022746606254914468176188686199896190026096168467789916489191513228331004240179393589350954930851417544925502596608238215078933954560) * (136155871577421526184205017282747898698321768586748951549520129206285111281184188507956649134476757453935565337119193547330037836544561633740257092960256000000000000000000000 : Int) = (126648971489264724437628108974226385993786620819557181615237365702746218731994714214347287517855843558325969563952690438826905503195346073435403476000856088730442963510952627 : Int) * 1427697791951663542401289602022746606254914468176188686199896190026096168467789916489191513228331004240179393589350954930851417544925502596608238215078933954560 * 1000000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS004G002082P04LogY * q11EdgeS004G002082P04LogH0)) - ((2 : Rat) * ((q11EdgeS004G002082P04LogY * q11EdgeS004G002082P04LogP6) / ((1 : Rat) - (q11EdgeS004G002082P04LogY ^ 2))))) + ((q11EdgeS004G002082P04LogK : Rat) * L2.lo)) = N3.frac (126648971489264724437628108974226385993786620819557181615237365702746218731994714214347287517855843558325969563952690438826905503195346073435403476000856088730442963510952627) (136155871577421526184205017282747898698321768586748951549520129206285111281184188507956649134476757453935565337119193547330037836544561633740257092960256000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (5590458466618103014677611943754995129830516536011999509827917890959594178373878557035633104633314979110899877546114594562427121825331655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (8652713890616142681219936981956040037908572534401143552726643575915734354350241918116312201383824268122299355086975484429402530575306076343080231606538993664 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1427697791951663542401289602022746606254914468176188686199896190026096168467789916489191513228331004240179393589350954930851417544925502596608238215078933954560 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((1325101720338214711349413081447831034244150928029129732982994128174715253027047909582112610555204702044688954898245676432667998794013864 : Int) * 8652713890616142681219936981956040037908572534401143552726643575915734354350241918116312201383824268122299355086975484429402530575306076343080231606538993664 + (15029845579291317269056495020375989560557058377005225228415801082116468851478384217641615319821762127191325142570144946451621449960727600815346393 : Int) * 5590458466618103014677611943754995129830516536011999509827917890959594178373878557035633104633314979110899877546114594562427121825331655) * (1427697791951663542401289602022746606254914468176188686199896190026096168467789916489191513228331004240179393589350954930851417544925502596608238215078933954560 : Int) = (338406020105277363367663204093215201190316111410744061511054150141297129268603979437008698894210559299236658016555418625278458716287012850105005527557567620573 : Int) * 5590458466618103014677611943754995129830516536011999509827917890959594178373878557035633104633314979110899877546114594562427121825331655 * 8652713890616142681219936981956040037908572534401143552726643575915734354350241918116312201383824268122299355086975484429402530575306076343080231606538993664 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS004G002082P04LogY * q11EdgeS004G002082P04LogH0)) + ((2 : Rat) * ((q11EdgeS004G002082P04LogY * q11EdgeS004G002082P04LogP6) / ((1 : Rat) - (q11EdgeS004G002082P04LogY ^ 2))))) = N3.frac (338406020105277363367663204093215201190316111410744061511054150141297129268603979437008698894210559299236658016555418625278458716287012850105005527557567620573) (1427697791951663542401289602022746606254914468176188686199896190026096168467789916489191513228331004240179393589350954930851417544925502596608238215078933954560) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (1427697791951663542401289602022746606254914468176188686199896190026096168467789916489191513228331004240179393589350954930851417544925502596608238215078933954560 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1393606894962 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1427697791951663542401289602022746606254914468176188686199896190026096168467789916489191513228331004240179393589350954930851417544925502596608238215078933954560 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((338406020105277363367663204093215201190316111410744061511054150141297129268603979437008698894210559299236658016555418625278458716287012850105005527557567620573 : Int) * 1393606894962 + (1 : Int) * 1427697791951663542401289602022746606254914468176188686199896190026096168467789916489191513228331004240179393589350954930851417544925502596608238215078933954560) * (1427697791951663542401289602022746606254914468176188686199896190026096168467789916489191513228331004240179393589350954930851417544925502596608238215078933954560 : Int) = (338406020106301825715770769327118106845006530419565878792972389892050363953593622148626738312371357801255006129935610118875939971348940270632929038280919295453 : Int) * 1427697791951663542401289602022746606254914468176188686199896190026096168467789916489191513228331004240179393589350954930851417544925502596608238215078933954560 * 1393606894962 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS004G002082P04LogY * q11EdgeS004G002082P04LogH0)) + ((2 : Rat) * ((q11EdgeS004G002082P04LogY * q11EdgeS004G002082P04LogP6) / ((1 : Rat) - (q11EdgeS004G002082P04LogY ^ 2))))) + ((q11EdgeS004G002082P04LogUp - q11EdgeS004G002082P04LogDown) / q11EdgeS004G002082P04LogDown)) = N3.frac (338406020106301825715770769327118106845006530419565878792972389892050363953593622148626738312371357801255006129935610118875939971348940270632929038280919295453) (1427697791951663542401289602022746606254914468176188686199896190026096168467789916489191513228331004240179393589350954930851417544925502596608238215078933954560) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS004G002082P04LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (1427697791951663542401289602022746606254914468176188686199896190026096168467789916489191513228331004240179393589350954930851417544925502596608238215078933954560 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (136155871577421526184205017282747898698321768586748951549520129206285111281184188507956649134476757453935565337119193547330037836544561633740257092960256000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((338406020106301825715770769327118106845006530419565878792972389892050363953593622148626738312371357801255006129935610118875939971348940270632929038280919295453 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 1427697791951663542401289602022746606254914468176188686199896190026096168467789916489191513228331004240179393589350954930851417544925502596608238215078933954560) * (136155871577421526184205017282747898698321768586748951549520129206285111281184188507956649134476757453935565337119193547330037836544561633740257092960256000000000000000000000 : Int) = (126648971489835432845097038048002937483980539540358381828916190942338450265835654081617948145073167002124866461133405980178777802483171987240965975670631239712976250389069133 : Int) * 1427697791951663542401289602022746606254914468176188686199896190026096168467789916489191513228331004240179393589350954930851417544925502596608238215078933954560 * 500000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS004G002082P04LogY * q11EdgeS004G002082P04LogH0)) + ((2 : Rat) * ((q11EdgeS004G002082P04LogY * q11EdgeS004G002082P04LogP6) / ((1 : Rat) - (q11EdgeS004G002082P04LogY ^ 2))))) + ((q11EdgeS004G002082P04LogUp - q11EdgeS004G002082P04LogDown) / q11EdgeS004G002082P04LogDown)) + ((q11EdgeS004G002082P04LogK : Rat) * L2.hi)) = N3.frac (126648971489835432845097038048002937483980539540358381828916190942338450265835654081617948145073167002124866461133405980178777802483171987240965975670631239712976250389069133) (136155871577421526184205017282747898698321768586748951549520129206285111281184188507956649134476757453935565337119193547330037836544561633740257092960256000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (136155871577421526184205017282747898698321768586748951549520129206285111281184188507956649134476757453935565337119193547330037836544561633740257092960256000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (1022739711369 : Int) * 136155871577421526184205017282747898698321768586748951549520129206285111281184188507956649134476757453935565337119193547330037836544561633740257092960256000000000000000000000 ≤ (126648971489264724437628108974226385993786620819557181615237365702746218731994714214347287517855843558325969563952690438826905503195346073435403476000856088730442963510952627 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 30949648911252980305124716445158470220574187460914633553067339004088162090840976368802630851511386865930406502832484191813164912468877115002605661179568095452894917193367552 rfl
  have hInt114 : (126648971489264724437628108974226385993786620819557181615237365702746218731994714214347287517855843558325969563952690438826905503195346073435403476000856088730442963510952627 : Int) * 1099511627776 < ((1022739711369 : Int)+1) * 136155871577421526184205017282747898698321768586748951549520129206285111281184188507956649134476757453935565337119193547330037836544561633740257092960256000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 105206222666168545879080300837589428477747581125834317996452790202196949190343212139154018282965370588005158834286709355516872924075684518737651431780687904547105082806632447 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS004G002082P04LogY * q11EdgeS004G002082P04LogH0)) - ((2 : Rat) * ((q11EdgeS004G002082P04LogY * q11EdgeS004G002082P04LogP6) / ((1 : Rat) - (q11EdgeS004G002082P04LogY ^ 2))))) + ((q11EdgeS004G002082P04LogK : Rat) * L2.lo))) = N3.frac (1022739711369) 1099511627776 := root129_rdn_cert (1022739711369 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (136155871577421526184205017282747898698321768586748951549520129206285111281184188507956649134476757453935565337119193547330037836544561633740257092960256000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((1022739711374 : Int)-1) * 136155871577421526184205017282747898698321768586748951549520129206285111281184188507956649134476757453935565337119193547330037836544561633740257092960256000000000000000000000 < (126648971489835432845097038048002937483980539540358381828916190942338450265835654081617948145073167002124866461133405980178777802483171987240965975670631239712976250389069133 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 113826692683177757619852771997160950031654430950402987802474518436676739898601674935568463310815537662552395262573861377734329594759325355259516014059884094914355742227038207 rfl
  have hInt118 : (126648971489835432845097038048002937483980539540358381828916190942338450265835654081617948145073167002124866461133405980178777802483171987240965975670631239712976250389069133 : Int) * 1099511627776 ≤ (1022739711374 : Int) * 136155871577421526184205017282747898698321768586748951549520129206285111281184188507956649134476757453935565337119193547330037836544561633740257092960256000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 22329178894243768564352245285586948666667337636345963747045610769608371382582513572388185823661219791383170074545332169595708241785236278480741078900371905085644257772961792 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS004G002082P04LogY * q11EdgeS004G002082P04LogH0)) + ((2 : Rat) * ((q11EdgeS004G002082P04LogY * q11EdgeS004G002082P04LogP6) / ((1 : Rat) - (q11EdgeS004G002082P04LogY ^ 2))))) + ((q11EdgeS004G002082P04LogUp - q11EdgeS004G002082P04LogDown) / q11EdgeS004G002082P04LogDown)) + ((q11EdgeS004G002082P04LogK : Rat) * L2.hi))) = N3.frac (1022739711374) 1099511627776 := root129_rup_cert (1022739711374 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS004G002082P04LogPositive.lo = N3.frac (1022739711369) (1099511627776) := rfl
  have hBridge121 : q11EdgeS004G002082P04LogPositive.hi = N3.frac (511369855687) (549755813888) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1022739711369 : Int) * 1099511627776 = (1022739711369 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS004G002082P04LogY * q11EdgeS004G002082P04LogH0)) - ((2 : Rat) * ((q11EdgeS004G002082P04LogY * q11EdgeS004G002082P04LogP6) / ((1 : Rat) - (q11EdgeS004G002082P04LogY ^ 2))))) + ((q11EdgeS004G002082P04LogK : Rat) * L2.lo))) = q11EdgeS004G002082P04LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1022739711374 : Int) * 549755813888 = (511369855687 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS004G002082P04LogY * q11EdgeS004G002082P04LogH0)) + ((2 : Rat) * ((q11EdgeS004G002082P04LogY * q11EdgeS004G002082P04LogP6) / ((1 : Rat) - (q11EdgeS004G002082P04LogY ^ 2))))) + ((q11EdgeS004G002082P04LogUp - q11EdgeS004G002082P04LogDown) / q11EdgeS004G002082P04LogDown)) + ((q11EdgeS004G002082P04LogK : Rat) * L2.hi))) = q11EdgeS004G002082P04LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS004G002082P04LogValue : QI := ⟨((1022739711369 : Rat) / 1099511627776), ((511369855687 : Rat) / 549755813888)⟩
theorem q11EdgeS004G002082P04LogValue_exact : logI q11EdgeS004G002082P04LogArgument = q11EdgeS004G002082P04LogValue := by
  refine q11LogI082_exact q11EdgeS004G002082P04LogArgument q11EdgeS004G002082P04LogK q11EdgeS004G002082P04LogPositive q11EdgeS004G002082P04LogValue q11EdgeS004G002082P04LogK_exact q11EdgeS004G002082P04LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G002082P04LogArgument = N3.frac (116353723915151604265783893861949121086121) (45899698416464698554626229918678025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (45899698416464698554626229918678025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 45899698416464698554626229918678024999999 rfl
  have hInt7 : (0 : Int) * 45899698416464698554626229918678025000000 < (116353723915151604265783893861949121086121 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 116353723915151604265783893861949121086120 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS004G002082P04LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G002082P04LogPositive.lo = N3.frac (1022739711369) (1099511627776) := rfl
  have hBridge10 : q11EdgeS004G002082P04LogPositive.hi = N3.frac (511369855687) (549755813888) := rfl
  have hBridge11 : q11EdgeS004G002082P04LogValue.lo = N3.frac (1022739711369) (1099511627776) := rfl
  have hBridge12 : q11EdgeS004G002082P04LogValue.hi = N3.frac (511369855687) (549755813888) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1022739711369 : Int) * 1099511627776 = (1022739711369 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS004G002082P04LogPositive.lo = q11EdgeS004G002082P04LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (511369855687 : Int) * 549755813888 = (511369855687 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS004G002082P04LogPositive.hi = q11EdgeS004G002082P04LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS004G002082P04AtanMagnitude : Rat := ((318459217452706913011 : Rat) / 122218864070000000000)
def q11EdgeS004G002082P04AtanReduced : Rat := ((122218864070000000000 : Rat) / 318459217452706913011)
def q11EdgeS004G002082P04AtanRatio : Rat := ((-74021489312706913011 : Rat) / 759137298975413826022)
def q11EdgeS004G002082P04AtanDown : Rat := ((-107210498437 : Rat) / 1099511627776)
def q11EdgeS004G002082P04AtanUp : Rat := ((-26802624609 : Rat) / 274877906944)
def q11EdgeS004G002082P04AtanIndex : Nat := 2
theorem q11EdgeS004G002082P04AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS004G002082P04AtanArgument = q11EdgeS004G002082P04AtanMagnitude := by
  have hBridge1 : q11EdgeS004G002082P04AtanArgument = N3.frac (318459217452706913011) (122218864070000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (122218864070000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 122218864069999999999 rfl
  have hInt5 : (0 : Int) * 122218864070000000000 ≤ (318459217452706913011 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 318459217452706913011 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS004G002082P04AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G002082P04AtanMagnitude = N3.frac (318459217452706913011) (122218864070000000000) := rfl
  have hInt8 : (122218864070000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (122218864070000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (318459217452706913011 : Int) * 122218864070000000000 = (318459217452706913011 : Int) * 122218864070000000000 := rfl
  have hBridge11 : q11EdgeS004G002082P04AtanArgument = q11EdgeS004G002082P04AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G002082P04AtanReduced_exact : q11AtanPArg082 q11EdgeS004G002082P04AtanMagnitude = q11EdgeS004G002082P04AtanReduced := by
  have hBridge1 : q11EdgeS004G002082P04AtanMagnitude = N3.frac (318459217452706913011) (122218864070000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (122218864070000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 122218864069999999999 rfl
  have hInt5 : (1 : Int) * 122218864070000000000 < (318459217452706913011 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 196240353382706913010 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS004G002082P04AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (122218864070000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (318459217452706913011 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (318459217452706913011 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 122218864070000000000 * (318459217452706913011 : Int) = (122218864070000000000 : Int) * 1 * (318459217452706913011 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS004G002082P04AtanMagnitude) = N3.frac (122218864070000000000) (318459217452706913011) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS004G002082P04AtanReduced = N3.frac (122218864070000000000) (318459217452706913011) := rfl
  have hInt14 : (318459217452706913011 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (318459217452706913011 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (122218864070000000000 : Int) * 318459217452706913011 = (122218864070000000000 : Int) * 318459217452706913011 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS004G002082P04AtanMagnitude) = q11EdgeS004G002082P04AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS004G002082P04AtanIndex_exact : atIdx q11EdgeS004G002082P04AtanReduced = q11EdgeS004G002082P04AtanIndex := by
  have hBridge1 : q11EdgeS004G002082P04AtanReduced = N3.frac (122218864070000000000) (318459217452706913011) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (318459217452706913011 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 318459217452706913010 rfl
  have hInt12 : (1 : Int) * 318459217452706913011 ≤ (122218864070000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 659291695107293086989 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS004G002082P04AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt23 : 0 < (318459217452706913011 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 318459217452706913010 rfl
  have hInt24 : (3 : Int) * 318459217452706913011 ≤ (122218864070000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 22373260201879260967 rfl
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS004G002082P04AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := rfl
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (318459217452706913011 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 318459217452706913010 rfl
  have hInt35 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt36 : (122218864070000000000 : Int) * 8 < (5 : Int) * 318459217452706913011 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 614545174703534565054 rfl
  have hBridge37 : q11EdgeS004G002082P04AtanReduced < ((5 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge33] using N3.lt hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_pos hBridge37, q11EdgeS004G002082P04AtanIndex]
theorem q11EdgeS004G002082P04AtanRatio_exact : (q11EdgeS004G002082P04AtanReduced - (q11EdgeS004G002082P04AtanIndex : Rat) / 4) / (1 + q11EdgeS004G002082P04AtanReduced * ((q11EdgeS004G002082P04AtanIndex : Rat) / 4)) = q11EdgeS004G002082P04AtanRatio := by
  have hBridge1 : q11EdgeS004G002082P04AtanReduced = N3.frac (122218864070000000000) (318459217452706913011) := rfl
  have hBridge2 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge3 : (q11EdgeS004G002082P04AtanIndex : Rat) = (2 : Rat) := by simp only [q11EdgeS004G002082P04AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS004G002082P04AtanIndex : Rat) = N3.frac (2) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2 : Int) * 1 * (2 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS004G002082P04AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (2) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (318459217452706913011 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (636918434905413826022 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((122218864070000000000 : Int) * 2 - (1 : Int) * 318459217452706913011) * (636918434905413826022 : Int) = (-74021489312706913011 : Int) * 318459217452706913011 * 2 := rfl
  have hBridge16 : (q11EdgeS004G002082P04AtanReduced - ((q11EdgeS004G002082P04AtanIndex : Rat) / (4 : Rat))) = N3.frac (-74021489312706913011) (636918434905413826022) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (318459217452706913011 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (318459217452706913011 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (122218864070000000000 : Int) * (1 : Int) * (318459217452706913011 : Int) = (61109432035000000000 : Int) * 318459217452706913011 * 2 := rfl
  have hBridge22 : (q11EdgeS004G002082P04AtanReduced * ((q11EdgeS004G002082P04AtanIndex : Rat) / (4 : Rat))) = N3.frac (61109432035000000000) (318459217452706913011) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (318459217452706913011 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (318459217452706913011 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 318459217452706913011 + (61109432035000000000 : Int) * 1) * (318459217452706913011 : Int) = (379568649487706913011 : Int) * 1 * 318459217452706913011 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS004G002082P04AtanReduced * ((q11EdgeS004G002082P04AtanIndex : Rat) / (4 : Rat)))) = N3.frac (379568649487706913011) (318459217452706913011) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (636918434905413826022 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (318459217452706913011 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (759137298975413826022 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (379568649487706913011 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-74021489312706913011 : Int) * 318459217452706913011 * (759137298975413826022 : Int) = (-74021489312706913011 : Int) * 636918434905413826022 * (379568649487706913011 : Int) := rfl
  have hBridge33 : ((q11EdgeS004G002082P04AtanReduced - ((q11EdgeS004G002082P04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G002082P04AtanReduced * ((q11EdgeS004G002082P04AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-74021489312706913011) (759137298975413826022) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS004G002082P04AtanRatio = N3.frac (-74021489312706913011) (759137298975413826022) := rfl
  have hInt35 : (759137298975413826022 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (759137298975413826022 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-74021489312706913011 : Int) * 759137298975413826022 = (-74021489312706913011 : Int) * 759137298975413826022 := rfl
  have hBridge38 : ((q11EdgeS004G002082P04AtanReduced - ((q11EdgeS004G002082P04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G002082P04AtanReduced * ((q11EdgeS004G002082P04AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS004G002082P04AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS004G002082P04AtanDown_exact : rdn q11EdgeS004G002082P04AtanRatio = q11EdgeS004G002082P04AtanDown := by
  have hBridge1 : q11EdgeS004G002082P04AtanRatio = N3.frac (-74021489312706913011) (759137298975413826022) := rfl
  have hInt2 : 0 < (759137298975413826022 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-107210498437 : Int) * 759137298975413826022 ≤ (-74021489312706913011 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 653840290627177534078 rfl
  have hInt4 : (-74021489312706913011 : Int) * 1099511627776 < ((-107210498437 : Int)+1) * 759137298975413826022 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 105297008348236291943 rfl
  have hBridge5 : (rdn q11EdgeS004G002082P04AtanRatio) = N3.frac (-107210498437) 1099511627776 := root129_rdn_cert (-107210498437 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G002082P04AtanDown = N3.frac (-107210498437) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-107210498437 : Int) * 1099511627776 = (-107210498437 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS004G002082P04AtanRatio) = q11EdgeS004G002082P04AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS004G002082P04AtanUp_exact : rup q11EdgeS004G002082P04AtanRatio = q11EdgeS004G002082P04AtanUp := by
  have hBridge1 : q11EdgeS004G002082P04AtanRatio = N3.frac (-74021489312706913011) (759137298975413826022) := rfl
  have hInt2 : 0 < (759137298975413826022 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-107210498436 : Int)-1) * 759137298975413826022 < (-74021489312706913011 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 653840290627177534077 rfl
  have hInt4 : (-74021489312706913011 : Int) * 1099511627776 ≤ (-107210498436 : Int) * 759137298975413826022 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 105297008348236291944 rfl
  have hBridge5 : (rup q11EdgeS004G002082P04AtanRatio) = N3.frac (-107210498436) 1099511627776 := root129_rup_cert (-107210498436 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G002082P04AtanUp = N3.frac (-26802624609) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-107210498436 : Int) * 274877906944 = (-26802624609 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS004G002082P04AtanRatio) = q11EdgeS004G002082P04AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS004G002082P04AtanH0 : Rat := ((1274185690149509382767426460488638729150478740965115651382569372148087776532545818332112246628468369381945452697499985324859 : Rat) / (495 * 2 ^ 400))
def q11EdgeS004G002082P04AtanH1 : Rat := ((350440892823351593323129967213682349448071465917937139365129424223985847598689930410469889324950669 : Rat) / (495 * 2 ^ 320))
def q11EdgeS004G002082P04AtanH2 : Rat := ((173738672151014759970026423768074335791705034196008814595345668080393546859 : Rat) / (495 * 2 ^ 240))
def q11EdgeS004G002082P04AtanH3 : Rat := ((143627031527615701796317316136448902100147550563279 : Rat) / (693 * 2 ^ 160))
def q11EdgeS004G002082P04AtanH4 : Rat := ((13194737196984931106781215 : Rat) / (99 * 2 ^ 80))
def q11EdgeS004G002082P04AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G002082P04AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G002082P04AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G002082P04AtanP1 : Rat := ((11494090975109979442969 : Rat) / (1 * 2 ^ 80))
def q11EdgeS004G002082P04AtanP2 : Rat := ((132114127344104678070743115687425771523534961 : Rat) / (1 * 2 ^ 160))
def q11EdgeS004G002082P04AtanP3 : Rat := ((1518531798790404137801849021446468878890269807196770412484577139209 : Rat) / (1 * 2 ^ 240))
def q11EdgeS004G002082P04AtanP4 : Rat := ((17454142643894307398272571410778279457947938588167734643555625259814319695848717389271521 : Rat) / (1 * 2 ^ 320))
def q11EdgeS004G002082P04AtanP5 : Rat := ((200619503441467794405837458499241712680215962603662330098416061959750653623460372289870478790788160816275385849 : Rat) / (1 * 2 ^ 400))
def q11EdgeS004G002082P04AtanP6 : Rat := ((2305938823937620437670501825577578232068914615083152385925447837550203202507302880790782187402812430633767756216687572059978565145681 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS004G002082P04AtanH6_exact : hsum (-q11EdgeS004G002082P04AtanDown ^ 2) 6 0 = q11EdgeS004G002082P04AtanH6 := by
  have hBridge1 : q11EdgeS004G002082P04AtanDown = N3.frac (-107210498437) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-107210498437 : Int) * (-107210498437 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11494090975109979442969 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G002082P04AtanDown * q11EdgeS004G002082P04AtanDown) = N3.frac (11494090975109979442969) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G002082P04AtanDown ^ 2) = (q11EdgeS004G002082P04AtanDown * q11EdgeS004G002082P04AtanDown) := pow_two q11EdgeS004G002082P04AtanDown
  have hBridge8 : (q11EdgeS004G002082P04AtanDown ^ 2) = N3.frac (11494090975109979442969) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G002082P04AtanDown ^ 2)) = N3.frac (-11494090975109979442969) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (11494090975109979442969) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G002082P04AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS004G002082P04AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS004G002082P04AtanH5_exact : hsum (-q11EdgeS004G002082P04AtanDown ^ 2) 5 1 = q11EdgeS004G002082P04AtanH5 := by
  have hBridge1 : q11EdgeS004G002082P04AtanDown = N3.frac (-107210498437) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-107210498437 : Int) * (-107210498437 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11494090975109979442969 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G002082P04AtanDown * q11EdgeS004G002082P04AtanDown) = N3.frac (11494090975109979442969) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G002082P04AtanDown ^ 2) = (q11EdgeS004G002082P04AtanDown * q11EdgeS004G002082P04AtanDown) := pow_two q11EdgeS004G002082P04AtanDown
  have hBridge8 : (q11EdgeS004G002082P04AtanDown ^ 2) = N3.frac (11494090975109979442969) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G002082P04AtanDown ^ 2)) = N3.frac (-11494090975109979442969) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (11494090975109979442969) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G002082P04AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G002082P04AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-11494090975109979442969 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS004G002082P04AtanDown ^ 2)) * q11EdgeS004G002082P04AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G002082P04AtanDown ^ 2)) * q11EdgeS004G002082P04AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G002082P04AtanDown ^ 2)) * q11EdgeS004G002082P04AtanH6)) = q11EdgeS004G002082P04AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G002082P04AtanDown ^ 2) 5 0 q11EdgeS004G002082P04AtanH6 q11EdgeS004G002082P04AtanH5 q11EdgeS004G002082P04AtanH6_exact hBridge33
private theorem root158SharedFracBridge_b4a97ba66ca2467b : q11EdgeS004G002082P04AtanH4 = N3.frac (13194737196984931106781215) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS004G002082P04AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G002082P04AtanH4_exact : hsum (-q11EdgeS004G002082P04AtanDown ^ 2) 4 2 = q11EdgeS004G002082P04AtanH4 := by
  have hBridge1 : q11EdgeS004G002082P04AtanDown = N3.frac (-107210498437) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-107210498437 : Int) * (-107210498437 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11494090975109979442969 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G002082P04AtanDown * q11EdgeS004G002082P04AtanDown) = N3.frac (11494090975109979442969) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G002082P04AtanDown ^ 2) = (q11EdgeS004G002082P04AtanDown * q11EdgeS004G002082P04AtanDown) := pow_two q11EdgeS004G002082P04AtanDown
  have hBridge8 : (q11EdgeS004G002082P04AtanDown ^ 2) = N3.frac (11494090975109979442969) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G002082P04AtanDown ^ 2)) = N3.frac (-11494090975109979442969) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (11494090975109979442969) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G002082P04AtanH4 = N3.frac (13194737196984931106781215) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_b4a97ba66ca2467b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G002082P04AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-11494090975109979442969 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-11494090975109979442969 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS004G002082P04AtanDown ^ 2)) * q11EdgeS004G002082P04AtanH5) = N3.frac (-11494090975109979442969) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-11494090975109979442969 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13194737196984931106781215 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G002082P04AtanDown ^ 2)) * q11EdgeS004G002082P04AtanH5)) = N3.frac (13194737196984931106781215) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13194737196984931106781215 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13194737196984931106781215 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G002082P04AtanDown ^ 2)) * q11EdgeS004G002082P04AtanH5)) = q11EdgeS004G002082P04AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G002082P04AtanDown ^ 2) 4 1 q11EdgeS004G002082P04AtanH5 q11EdgeS004G002082P04AtanH4 q11EdgeS004G002082P04AtanH5_exact hBridge33
private theorem root158SharedFracBridge_873a8d5a31e3fd3a : q11EdgeS004G002082P04AtanH3 = N3.frac (143627031527615701796317316136448902100147550563279) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS004G002082P04AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G002082P04AtanH3_exact : hsum (-q11EdgeS004G002082P04AtanDown ^ 2) 3 3 = q11EdgeS004G002082P04AtanH3 := by
  have hBridge1 : q11EdgeS004G002082P04AtanDown = N3.frac (-107210498437) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-107210498437 : Int) * (-107210498437 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11494090975109979442969 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G002082P04AtanDown * q11EdgeS004G002082P04AtanDown) = N3.frac (11494090975109979442969) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G002082P04AtanDown ^ 2) = (q11EdgeS004G002082P04AtanDown * q11EdgeS004G002082P04AtanDown) := pow_two q11EdgeS004G002082P04AtanDown
  have hBridge8 : (q11EdgeS004G002082P04AtanDown ^ 2) = N3.frac (11494090975109979442969) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G002082P04AtanDown ^ 2)) = N3.frac (-11494090975109979442969) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (11494090975109979442969) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G002082P04AtanH3 = N3.frac (143627031527615701796317316136448902100147550563279) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_873a8d5a31e3fd3a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G002082P04AtanH4 = N3.frac (13194737196984931106781215) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_b4a97ba66ca2467b
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-11494090975109979442969 : Int) * (13194737196984931106781215 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-151661509734812443692497471780445263684253027335 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G002082P04AtanDown ^ 2)) * q11EdgeS004G002082P04AtanH4) = N3.frac (-151661509734812443692497471780445263684253027335) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-151661509734812443692497471780445263684253027335 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (143627031527615701796317316136448902100147550563279 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G002082P04AtanDown ^ 2)) * q11EdgeS004G002082P04AtanH4)) = N3.frac (143627031527615701796317316136448902100147550563279) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (143627031527615701796317316136448902100147550563279 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (143627031527615701796317316136448902100147550563279 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G002082P04AtanDown ^ 2)) * q11EdgeS004G002082P04AtanH4)) = q11EdgeS004G002082P04AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G002082P04AtanDown ^ 2) 3 2 q11EdgeS004G002082P04AtanH4 q11EdgeS004G002082P04AtanH3 q11EdgeS004G002082P04AtanH4_exact hBridge33
private theorem root158SharedFracBridge_eefa4c72feed97c7 : q11EdgeS004G002082P04AtanH2 = N3.frac (173738672151014759970026423768074335791705034196008814595345668080393546859) (((495 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS004G002082P04AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G002082P04AtanH2_exact : hsum (-q11EdgeS004G002082P04AtanDown ^ 2) 2 4 = q11EdgeS004G002082P04AtanH2 := by
  have hBridge1 : q11EdgeS004G002082P04AtanDown = N3.frac (-107210498437) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-107210498437 : Int) * (-107210498437 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11494090975109979442969 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G002082P04AtanDown * q11EdgeS004G002082P04AtanDown) = N3.frac (11494090975109979442969) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G002082P04AtanDown ^ 2) = (q11EdgeS004G002082P04AtanDown * q11EdgeS004G002082P04AtanDown) := pow_two q11EdgeS004G002082P04AtanDown
  have hBridge8 : (q11EdgeS004G002082P04AtanDown ^ 2) = N3.frac (11494090975109979442969) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G002082P04AtanDown ^ 2)) = N3.frac (-11494090975109979442969) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (11494090975109979442969) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G002082P04AtanH2 = N3.frac (173738672151014759970026423768074335791705034196008814595345668080393546859) (((495 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_eefa4c72feed97c7
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G002082P04AtanH3 = N3.frac (143627031527615701796317316136448902100147550563279) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_873a8d5a31e3fd3a
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((99 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-11494090975109979442969 : Int) * (143627031527615701796317316136448902100147550563279 : Int) * (((99 * 2 ^ 240 : Nat) : Int) : Int) = (-235837452409057731744005761094919455043174318935492451738669169515162193 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G002082P04AtanDown ^ 2)) * q11EdgeS004G002082P04AtanH3) = N3.frac (-235837452409057731744005761094919455043174318935492451738669169515162193) (((99 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((495 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 240 : Nat) : Int) + (-235837452409057731744005761094919455043174318935492451738669169515162193 : Int) * 5) * (((495 * 2 ^ 240 : Nat) : Int) : Int) = (173738672151014759970026423768074335791705034196008814595345668080393546859 : Int) * 5 * ((99 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G002082P04AtanDown ^ 2)) * q11EdgeS004G002082P04AtanH3)) = N3.frac (173738672151014759970026423768074335791705034196008814595345668080393546859) (((495 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (173738672151014759970026423768074335791705034196008814595345668080393546859 : Int) * ((495 * 2 ^ 240 : Nat) : Int) = (173738672151014759970026423768074335791705034196008814595345668080393546859 : Int) * ((495 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G002082P04AtanDown ^ 2)) * q11EdgeS004G002082P04AtanH3)) = q11EdgeS004G002082P04AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G002082P04AtanDown ^ 2) 2 3 q11EdgeS004G002082P04AtanH3 q11EdgeS004G002082P04AtanH2 q11EdgeS004G002082P04AtanH3_exact hBridge33
private theorem root158SharedFracBridge_467f0a2a28a6c096 : q11EdgeS004G002082P04AtanH1 = N3.frac (350440892823351593323129967213682349448071465917937139365129424223985847598689930410469889324950669) (((495 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS004G002082P04AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G002082P04AtanH1_exact : hsum (-q11EdgeS004G002082P04AtanDown ^ 2) 1 5 = q11EdgeS004G002082P04AtanH1 := by
  have hBridge1 : q11EdgeS004G002082P04AtanDown = N3.frac (-107210498437) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-107210498437 : Int) * (-107210498437 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11494090975109979442969 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G002082P04AtanDown * q11EdgeS004G002082P04AtanDown) = N3.frac (11494090975109979442969) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G002082P04AtanDown ^ 2) = (q11EdgeS004G002082P04AtanDown * q11EdgeS004G002082P04AtanDown) := pow_two q11EdgeS004G002082P04AtanDown
  have hBridge8 : (q11EdgeS004G002082P04AtanDown ^ 2) = N3.frac (11494090975109979442969) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G002082P04AtanDown ^ 2)) = N3.frac (-11494090975109979442969) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (11494090975109979442969) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G002082P04AtanH1 = N3.frac (350440892823351593323129967213682349448071465917937139365129424223985847598689930410469889324950669) (((495 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_467f0a2a28a6c096
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G002082P04AtanH2 = N3.frac (173738672151014759970026423768074335791705034196008814595345668080393546859) (((495 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_eefa4c72feed97c7
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((495 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt22 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt23 : (-11494090975109979442969 : Int) * (173738672151014759970026423768074335791705034196008814595345668080393546859 : Int) * (((495 * 2 ^ 320 : Nat) : Int) : Int) = (-1996968103598570272048614304293749461374780270910567676132441066680407155115760343318855019584371 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((495 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G002082P04AtanDown ^ 2)) * q11EdgeS004G002082P04AtanH2) = N3.frac (-1996968103598570272048614304293749461374780270910567676132441066680407155115760343318855019584371) (((495 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt27 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((495 * 2 ^ 320 : Nat) : Int) + (-1996968103598570272048614304293749461374780270910567676132441066680407155115760343318855019584371 : Int) * 3) * (((495 * 2 ^ 320 : Nat) : Int) : Int) = (350440892823351593323129967213682349448071465917937139365129424223985847598689930410469889324950669 : Int) * 3 * ((495 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G002082P04AtanDown ^ 2)) * q11EdgeS004G002082P04AtanH2)) = N3.frac (350440892823351593323129967213682349448071465917937139365129424223985847598689930410469889324950669) (((495 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (350440892823351593323129967213682349448071465917937139365129424223985847598689930410469889324950669 : Int) * ((495 * 2 ^ 320 : Nat) : Int) = (350440892823351593323129967213682349448071465917937139365129424223985847598689930410469889324950669 : Int) * ((495 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G002082P04AtanDown ^ 2)) * q11EdgeS004G002082P04AtanH2)) = q11EdgeS004G002082P04AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G002082P04AtanDown ^ 2) 1 4 q11EdgeS004G002082P04AtanH2 q11EdgeS004G002082P04AtanH1 q11EdgeS004G002082P04AtanH2_exact hBridge33
private theorem root158SharedFracBridge_74f7f1d0e2f518fb : q11EdgeS004G002082P04AtanH0 = N3.frac (1274185690149509382767426460488638729150478740965115651382569372148087776532545818332112246628468369381945452697499985324859) (((495 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS004G002082P04AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G002082P04AtanH0_exact : hsum (-q11EdgeS004G002082P04AtanDown ^ 2) 0 6 = q11EdgeS004G002082P04AtanH0 := by
  have hBridge1 : q11EdgeS004G002082P04AtanDown = N3.frac (-107210498437) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-107210498437 : Int) * (-107210498437 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11494090975109979442969 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G002082P04AtanDown * q11EdgeS004G002082P04AtanDown) = N3.frac (11494090975109979442969) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G002082P04AtanDown ^ 2) = (q11EdgeS004G002082P04AtanDown * q11EdgeS004G002082P04AtanDown) := pow_two q11EdgeS004G002082P04AtanDown
  have hBridge8 : (q11EdgeS004G002082P04AtanDown ^ 2) = N3.frac (11494090975109979442969) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G002082P04AtanDown ^ 2)) = N3.frac (-11494090975109979442969) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (11494090975109979442969) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G002082P04AtanH0 = N3.frac (1274185690149509382767426460488638729150478740965115651382569372148087776532545818332112246628468369381945452697499985324859) (((495 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_74f7f1d0e2f518fb
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G002082P04AtanH1 = N3.frac (350440892823351593323129967213682349448071465917937139365129424223985847598689930410469889324950669) (((495 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_467f0a2a28a6c096
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt22 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt23 : (-11494090975109979442969 : Int) * (350440892823351593323129967213682349448071465917937139365129424223985847598689930410469889324950669 : Int) * (((495 * 2 ^ 400 : Nat) : Int) : Int) = (-4027999503510369112253529652852148642725626485349987468607009339532796365790573009562203245199857178826617429010023896261 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((495 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G002082P04AtanDown ^ 2)) * q11EdgeS004G002082P04AtanH1) = N3.frac (-4027999503510369112253529652852148642725626485349987468607009339532796365790573009562203245199857178826617429010023896261) (((495 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt27 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((495 * 2 ^ 400 : Nat) : Int) + (-4027999503510369112253529652852148642725626485349987468607009339532796365790573009562203245199857178826617429010023896261 : Int) * 1) * (((495 * 2 ^ 400 : Nat) : Int) : Int) = (1274185690149509382767426460488638729150478740965115651382569372148087776532545818332112246628468369381945452697499985324859 : Int) * 1 * ((495 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G002082P04AtanDown ^ 2)) * q11EdgeS004G002082P04AtanH1)) = N3.frac (1274185690149509382767426460488638729150478740965115651382569372148087776532545818332112246628468369381945452697499985324859) (((495 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (1274185690149509382767426460488638729150478740965115651382569372148087776532545818332112246628468369381945452697499985324859 : Int) * ((495 * 2 ^ 400 : Nat) : Int) = (1274185690149509382767426460488638729150478740965115651382569372148087776532545818332112246628468369381945452697499985324859 : Int) * ((495 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G002082P04AtanDown ^ 2)) * q11EdgeS004G002082P04AtanH1)) = q11EdgeS004G002082P04AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G002082P04AtanDown ^ 2) 0 5 q11EdgeS004G002082P04AtanH1 q11EdgeS004G002082P04AtanH0 q11EdgeS004G002082P04AtanH1_exact hBridge33
theorem q11EdgeS004G002082P04AtanP0_exact : (q11EdgeS004G002082P04AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS004G002082P04AtanP0 := by
  have hBridge1 : q11EdgeS004G002082P04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G002082P04AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_33965c6cd85cebc1 : q11EdgeS004G002082P04AtanP1 = N3.frac (11494090975109979442969) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS004G002082P04AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G002082P04AtanP1_exact : (q11EdgeS004G002082P04AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS004G002082P04AtanP1 := by
  have hBridge1 : q11EdgeS004G002082P04AtanP1 = N3.frac (11494090975109979442969) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_33965c6cd85cebc1
  have hBridge2 : q11EdgeS004G002082P04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G002082P04AtanDown = N3.frac (-107210498437) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-107210498437 : Int) * (-107210498437 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11494090975109979442969 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G002082P04AtanDown * q11EdgeS004G002082P04AtanDown) = N3.frac (11494090975109979442969) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G002082P04AtanDown ^ 2) = (q11EdgeS004G002082P04AtanDown * q11EdgeS004G002082P04AtanDown) := pow_two q11EdgeS004G002082P04AtanDown
  have hBridge10 : (q11EdgeS004G002082P04AtanDown ^ 2) = N3.frac (11494090975109979442969) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (11494090975109979442969 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11494090975109979442969 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G002082P04AtanP0 * (q11EdgeS004G002082P04AtanDown ^ 2)) = N3.frac (11494090975109979442969) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (11494090975109979442969 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (11494090975109979442969 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G002082P04AtanP0 * (q11EdgeS004G002082P04AtanDown ^ 2)) = q11EdgeS004G002082P04AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G002082P04AtanDown ^ 2) 0 q11EdgeS004G002082P04AtanP0 q11EdgeS004G002082P04AtanP1 q11EdgeS004G002082P04AtanP0_exact hBridge19
private theorem root158SharedFracBridge_215c5bcc586b2d21 : q11EdgeS004G002082P04AtanP2 = N3.frac (132114127344104678070743115687425771523534961) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS004G002082P04AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G002082P04AtanP2_exact : (q11EdgeS004G002082P04AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS004G002082P04AtanP2 := by
  have hBridge1 : q11EdgeS004G002082P04AtanP2 = N3.frac (132114127344104678070743115687425771523534961) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_215c5bcc586b2d21
  have hBridge2 : q11EdgeS004G002082P04AtanP1 = N3.frac (11494090975109979442969) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_33965c6cd85cebc1
  have hBridge3 : q11EdgeS004G002082P04AtanDown = N3.frac (-107210498437) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-107210498437 : Int) * (-107210498437 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11494090975109979442969 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G002082P04AtanDown * q11EdgeS004G002082P04AtanDown) = N3.frac (11494090975109979442969) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G002082P04AtanDown ^ 2) = (q11EdgeS004G002082P04AtanDown * q11EdgeS004G002082P04AtanDown) := pow_two q11EdgeS004G002082P04AtanDown
  have hBridge10 : (q11EdgeS004G002082P04AtanDown ^ 2) = N3.frac (11494090975109979442969) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (11494090975109979442969 : Int) * (11494090975109979442969 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (132114127344104678070743115687425771523534961 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G002082P04AtanP1 * (q11EdgeS004G002082P04AtanDown ^ 2)) = N3.frac (132114127344104678070743115687425771523534961) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (132114127344104678070743115687425771523534961 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (132114127344104678070743115687425771523534961 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G002082P04AtanP1 * (q11EdgeS004G002082P04AtanDown ^ 2)) = q11EdgeS004G002082P04AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G002082P04AtanDown ^ 2) 1 q11EdgeS004G002082P04AtanP1 q11EdgeS004G002082P04AtanP2 q11EdgeS004G002082P04AtanP1_exact hBridge19
private theorem root158SharedFracBridge_765e393a68cb8e95 : q11EdgeS004G002082P04AtanP3 = N3.frac (1518531798790404137801849021446468878890269807196770412484577139209) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS004G002082P04AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G002082P04AtanP3_exact : (q11EdgeS004G002082P04AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS004G002082P04AtanP3 := by
  have hBridge1 : q11EdgeS004G002082P04AtanP3 = N3.frac (1518531798790404137801849021446468878890269807196770412484577139209) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_765e393a68cb8e95
  have hBridge2 : q11EdgeS004G002082P04AtanP2 = N3.frac (132114127344104678070743115687425771523534961) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_215c5bcc586b2d21
  have hBridge3 : q11EdgeS004G002082P04AtanDown = N3.frac (-107210498437) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-107210498437 : Int) * (-107210498437 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11494090975109979442969 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G002082P04AtanDown * q11EdgeS004G002082P04AtanDown) = N3.frac (11494090975109979442969) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G002082P04AtanDown ^ 2) = (q11EdgeS004G002082P04AtanDown * q11EdgeS004G002082P04AtanDown) := pow_two q11EdgeS004G002082P04AtanDown
  have hBridge10 : (q11EdgeS004G002082P04AtanDown ^ 2) = N3.frac (11494090975109979442969) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (132114127344104678070743115687425771523534961 : Int) * (11494090975109979442969 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (1518531798790404137801849021446468878890269807196770412484577139209 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G002082P04AtanP2 * (q11EdgeS004G002082P04AtanDown ^ 2)) = N3.frac (1518531798790404137801849021446468878890269807196770412484577139209) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1518531798790404137801849021446468878890269807196770412484577139209 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (1518531798790404137801849021446468878890269807196770412484577139209 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G002082P04AtanP2 * (q11EdgeS004G002082P04AtanDown ^ 2)) = q11EdgeS004G002082P04AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G002082P04AtanDown ^ 2) 2 q11EdgeS004G002082P04AtanP2 q11EdgeS004G002082P04AtanP3 q11EdgeS004G002082P04AtanP2_exact hBridge19
private theorem root158SharedFracBridge_45926b6110aaf1fd : q11EdgeS004G002082P04AtanP4 = N3.frac (17454142643894307398272571410778279457947938588167734643555625259814319695848717389271521) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS004G002082P04AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G002082P04AtanP4_exact : (q11EdgeS004G002082P04AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS004G002082P04AtanP4 := by
  have hBridge1 : q11EdgeS004G002082P04AtanP4 = N3.frac (17454142643894307398272571410778279457947938588167734643555625259814319695848717389271521) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_45926b6110aaf1fd
  have hBridge2 : q11EdgeS004G002082P04AtanP3 = N3.frac (1518531798790404137801849021446468878890269807196770412484577139209) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_765e393a68cb8e95
  have hBridge3 : q11EdgeS004G002082P04AtanDown = N3.frac (-107210498437) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-107210498437 : Int) * (-107210498437 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11494090975109979442969 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G002082P04AtanDown * q11EdgeS004G002082P04AtanDown) = N3.frac (11494090975109979442969) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G002082P04AtanDown ^ 2) = (q11EdgeS004G002082P04AtanDown * q11EdgeS004G002082P04AtanDown) := pow_two q11EdgeS004G002082P04AtanDown
  have hBridge10 : (q11EdgeS004G002082P04AtanDown ^ 2) = N3.frac (11494090975109979442969) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1518531798790404137801849021446468878890269807196770412484577139209 : Int) * (11494090975109979442969 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (17454142643894307398272571410778279457947938588167734643555625259814319695848717389271521 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G002082P04AtanP3 * (q11EdgeS004G002082P04AtanDown ^ 2)) = N3.frac (17454142643894307398272571410778279457947938588167734643555625259814319695848717389271521) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (17454142643894307398272571410778279457947938588167734643555625259814319695848717389271521 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (17454142643894307398272571410778279457947938588167734643555625259814319695848717389271521 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G002082P04AtanP3 * (q11EdgeS004G002082P04AtanDown ^ 2)) = q11EdgeS004G002082P04AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G002082P04AtanDown ^ 2) 3 q11EdgeS004G002082P04AtanP3 q11EdgeS004G002082P04AtanP4 q11EdgeS004G002082P04AtanP3_exact hBridge19
private theorem root158SharedFracBridge_5c7cbe1090f349db : q11EdgeS004G002082P04AtanP5 = N3.frac (200619503441467794405837458499241712680215962603662330098416061959750653623460372289870478790788160816275385849) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS004G002082P04AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G002082P04AtanP5_exact : (q11EdgeS004G002082P04AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS004G002082P04AtanP5 := by
  have hBridge1 : q11EdgeS004G002082P04AtanP5 = N3.frac (200619503441467794405837458499241712680215962603662330098416061959750653623460372289870478790788160816275385849) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_5c7cbe1090f349db
  have hBridge2 : q11EdgeS004G002082P04AtanP4 = N3.frac (17454142643894307398272571410778279457947938588167734643555625259814319695848717389271521) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_45926b6110aaf1fd
  have hBridge3 : q11EdgeS004G002082P04AtanDown = N3.frac (-107210498437) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-107210498437 : Int) * (-107210498437 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11494090975109979442969 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G002082P04AtanDown * q11EdgeS004G002082P04AtanDown) = N3.frac (11494090975109979442969) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G002082P04AtanDown ^ 2) = (q11EdgeS004G002082P04AtanDown * q11EdgeS004G002082P04AtanDown) := pow_two q11EdgeS004G002082P04AtanDown
  have hBridge10 : (q11EdgeS004G002082P04AtanDown ^ 2) = N3.frac (11494090975109979442969) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (17454142643894307398272571410778279457947938588167734643555625259814319695848717389271521 : Int) * (11494090975109979442969 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (200619503441467794405837458499241712680215962603662330098416061959750653623460372289870478790788160816275385849 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G002082P04AtanP4 * (q11EdgeS004G002082P04AtanDown ^ 2)) = N3.frac (200619503441467794405837458499241712680215962603662330098416061959750653623460372289870478790788160816275385849) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (200619503441467794405837458499241712680215962603662330098416061959750653623460372289870478790788160816275385849 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (200619503441467794405837458499241712680215962603662330098416061959750653623460372289870478790788160816275385849 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G002082P04AtanP4 * (q11EdgeS004G002082P04AtanDown ^ 2)) = q11EdgeS004G002082P04AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G002082P04AtanDown ^ 2) 4 q11EdgeS004G002082P04AtanP4 q11EdgeS004G002082P04AtanP5 q11EdgeS004G002082P04AtanP4_exact hBridge19
private theorem root158SharedFracBridge_fc488d3943dd97fc : q11EdgeS004G002082P04AtanP6 = N3.frac (2305938823937620437670501825577578232068914615083152385925447837550203202507302880790782187402812430633767756216687572059978565145681) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS004G002082P04AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G002082P04AtanP6_exact : (q11EdgeS004G002082P04AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS004G002082P04AtanP6 := by
  have hBridge1 : q11EdgeS004G002082P04AtanP6 = N3.frac (2305938823937620437670501825577578232068914615083152385925447837550203202507302880790782187402812430633767756216687572059978565145681) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_fc488d3943dd97fc
  have hBridge2 : q11EdgeS004G002082P04AtanP5 = N3.frac (200619503441467794405837458499241712680215962603662330098416061959750653623460372289870478790788160816275385849) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_5c7cbe1090f349db
  have hBridge3 : q11EdgeS004G002082P04AtanDown = N3.frac (-107210498437) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-107210498437 : Int) * (-107210498437 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11494090975109979442969 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G002082P04AtanDown * q11EdgeS004G002082P04AtanDown) = N3.frac (11494090975109979442969) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G002082P04AtanDown ^ 2) = (q11EdgeS004G002082P04AtanDown * q11EdgeS004G002082P04AtanDown) := pow_two q11EdgeS004G002082P04AtanDown
  have hBridge10 : (q11EdgeS004G002082P04AtanDown ^ 2) = N3.frac (11494090975109979442969) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (200619503441467794405837458499241712680215962603662330098416061959750653623460372289870478790788160816275385849 : Int) * (11494090975109979442969 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (2305938823937620437670501825577578232068914615083152385925447837550203202507302880790782187402812430633767756216687572059978565145681 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G002082P04AtanP5 * (q11EdgeS004G002082P04AtanDown ^ 2)) = N3.frac (2305938823937620437670501825577578232068914615083152385925447837550203202507302880790782187402812430633767756216687572059978565145681) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2305938823937620437670501825577578232068914615083152385925447837550203202507302880790782187402812430633767756216687572059978565145681 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (2305938823937620437670501825577578232068914615083152385925447837550203202507302880790782187402812430633767756216687572059978565145681 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G002082P04AtanP5 * (q11EdgeS004G002082P04AtanDown ^ 2)) = q11EdgeS004G002082P04AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G002082P04AtanDown ^ 2) 5 q11EdgeS004G002082P04AtanP5 q11EdgeS004G002082P04AtanP6 q11EdgeS004G002082P04AtanP5_exact hBridge19
def q11EdgeS004G002082P04AtanSeries : QI := ⟨((-2146906070208625004860050965821840735217402430335270121315015814616380288834712090877348824841180925187120562299983176241123631047385624784689425048658165905819 : Rat) / (6435 * 2 ^ 520)), ((-2146906070188291804296594769757522968177710235466083137369286233082760283683798484658595705901624470720390700369017662867699562150875539940932688442539666032229 : Rat) / (6435 * 2 ^ 520))⟩
def q11EdgeS004G002082P04AtanShifted : QI := ⟨((771894857514019209251452819797975054054404793636015300286919194894698065736288863464715029192086281763214649717853760262105801665151938544238633764129656552760442473497978709 : Rat) / (613689422607421875 * 2 ^ 520)), ((154378971503191666873665954632961328632338754074230483279397197850625234223949215037583405850092870000379177913671035549355355275092997848780190906163554681200605281962067183 : Rat) / (122737884521484375 * 2 ^ 520))⟩
def q11EdgeS004G002082P04AtanPositive : QI := ⟨((507374542167108245411276006163192912994216469180967418374539440054306684467042260751233906941332482899240159971981910005222622309470776305708488293225443722898963853242104593 : Rat) / (122737884521484375 * 2 ^ 520)), ((2536872710837480352183789118463701990545138760489517008255021040413105088678831005456220845254972523115218961232469564136417064163847356756676918755751721719886487740041697451 : Rat) / (613689422607421875 * 2 ^ 520))⟩
def q11EdgeS004G002082P04AtanValue : QI := ⟨((331048884461 : Rat) / 274877906944), ((662097768923 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_a838228727b44286 : q11EdgeS004G002082P04AtanSeries.lo = N3.frac (-2146906070208625004860050965821840735217402430335270121315015814616380288834712090877348824841180925187120562299983176241123631047385624784689425048658165905819) (((6435 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G002082P04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_44fe01806673d93c : q11EdgeS004G002082P04AtanSeries.hi = N3.frac (-2146906070188291804296594769757522968177710235466083137369286233082760283683798484658595705901624470720390700369017662867699562150875539940932688442539666032229) (((6435 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G002082P04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G002082P04AtanSeries_exact : atser q11EdgeS004G002082P04AtanRatio = q11EdgeS004G002082P04AtanSeries := by
  refine q11Atser082_exact q11EdgeS004G002082P04AtanRatio q11EdgeS004G002082P04AtanDown q11EdgeS004G002082P04AtanUp q11EdgeS004G002082P04AtanH0 q11EdgeS004G002082P04AtanP6 q11EdgeS004G002082P04AtanSeries
    q11EdgeS004G002082P04AtanDown_exact q11EdgeS004G002082P04AtanUp_exact q11EdgeS004G002082P04AtanH0_exact q11EdgeS004G002082P04AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G002082P04AtanDown = N3.frac (-107210498437) (1099511627776) := rfl
  have hBridge5 : q11EdgeS004G002082P04AtanUp = N3.frac (-26802624609) (274877906944) := rfl
  have hBridge6 : q11EdgeS004G002082P04AtanH0 = N3.frac (1274185690149509382767426460488638729150478740965115651382569372148087776532545818332112246628468369381945452697499985324859) (((495 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_74f7f1d0e2f518fb
  have hBridge7 : q11EdgeS004G002082P04AtanP6 = N3.frac (2305938823937620437670501825577578232068914615083152385925447837550203202507302880790782187402812430633767756216687572059978565145681) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_fc488d3943dd97fc
  have hInt8 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-107210498437 : Int) * 1 < (0 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 107210498436 rfl
  have hBridge11 : q11EdgeS004G002082P04AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt14 : (((495 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt15 : (-107210498437 : Int) * (1274185690149509382767426460488638729150478740965115651382569372148087776532545818332112246628468369381945452697499985324859 : Int) * (((495 * 2 ^ 440 : Nat) : Int) : Int) = (-136606082942221741977504009276729644727845067396042259414075190561726635898481308735925805964069966635327001612444579610478318756745383 : Int) * 1099511627776 * ((495 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS004G002082P04AtanDown * q11EdgeS004G002082P04AtanH0) = N3.frac (-136606082942221741977504009276729644727845067396042259414075190561726635898481308735925805964069966635327001612444579610478318756745383) (((495 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS004G002082P04AtanDown) = N3.frac (107210498437) (1099511627776) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-107210498437) (1099511627776))
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (107210498437 : Int) * (2305938823937620437670501825577578232068914615083152385925447837550203202507302880790782187402812430633767756216687572059978565145681 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (247220850679581874118372591892090597671469593616658765496293046186201090351441589982105751026556663183865728947290179977653656828804535527800597 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS004G002082P04AtanDown) * q11EdgeS004G002082P04AtanP6) = N3.frac (247220850679581874118372591892090597671469593616658765496293046186201090351441589982105751026556663183865728947290179977653656828804535527800597) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (247220850679581874118372591892090597671469593616658765496293046186201090351441589982105751026556663183865728947290179977653656828804535527800597 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (247220850679581874118372591892090597671469593616658765496293046186201090351441589982105751026556663183865728947290179977653656828804535527800597 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS004G002082P04AtanDown) * q11EdgeS004G002082P04AtanP6) / (13 : Rat)) = N3.frac (247220850679581874118372591892090597671469593616658765496293046186201090351441589982105751026556663183865728947290179977653656828804535527800597) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((495 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt33 : ((-136606082942221741977504009276729644727845067396042259414075190561726635898481308735925805964069966635327001612444579610478318756745383 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (247220850679581874118372591892090597671469593616658765496293046186201090351441589982105751026556663183865728947290179977653656828804535527800597 : Int) * ((495 * 2 ^ 440 : Nat) : Int)) * (((6435 * 2 ^ 520 : Nat) : Int) : Int) = (-2146906070208625004860050965821840735217402430335270121315015814616380288834712090877348824841180925187120562299983176241123631047385624784689425048658165905819 : Int) * ((495 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS004G002082P04AtanDown * q11EdgeS004G002082P04AtanH0) - (((-q11EdgeS004G002082P04AtanDown) * q11EdgeS004G002082P04AtanP6) / (13 : Rat))) = N3.frac (-2146906070208625004860050965821840735217402430335270121315015814616380288834712090877348824841180925187120562299983176241123631047385624784689425048658165905819) (((6435 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((495 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt36 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt38 : ((-136606082942221741977504009276729644727845067396042259414075190561726635898481308735925805964069966635327001612444579610478318756745383 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (247220850679581874118372591892090597671469593616658765496293046186201090351441589982105751026556663183865728947290179977653656828804535527800597 : Int) * ((495 * 2 ^ 440 : Nat) : Int)) * (((6435 * 2 ^ 520 : Nat) : Int) : Int) = (-2146906070208380256217878179766463546351429260643575366417335322438538958718987751797900897667098640493604271203431149169465813769207747664428908558485643314789 : Int) * ((495 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS004G002082P04AtanDown * q11EdgeS004G002082P04AtanH0) + (((-q11EdgeS004G002082P04AtanDown) * q11EdgeS004G002082P04AtanP6) / (13 : Rat))) = N3.frac (-2146906070208380256217878179766463546351429260643575366417335322438538958718987751797900897667098640493604271203431149169465813769207747664428908558485643314789) (((6435 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-26802624609 : Int) * 1099511627776 - (-107210498437 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge44 : (q11EdgeS004G002082P04AtanUp - q11EdgeS004G002082P04AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt48 : ((-2146906070208380256217878179766463546351429260643575366417335322438538958718987751797900897667098640493604271203431149169465813769207747664428908558485643314789 : Int) * 1099511627776 + (1 : Int) * ((6435 * 2 ^ 520 : Nat) : Int)) * (((6435 * 2 ^ 520 : Nat) : Int) : Int) = (-2146906070188291804296594769757522968177710235466083137369286233082760283683798484658595705901624470720390700369017662867699562150875539940932688442539666032229 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS004G002082P04AtanDown * q11EdgeS004G002082P04AtanH0) + (((-q11EdgeS004G002082P04AtanDown) * q11EdgeS004G002082P04AtanP6) / (13 : Rat))) + (q11EdgeS004G002082P04AtanUp - q11EdgeS004G002082P04AtanDown)) = N3.frac (-2146906070188291804296594769757522968177710235466083137369286233082760283683798484658595705901624470720390700369017662867699562150875539940932688442539666032229) (((6435 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS004G002082P04AtanSeries.lo = N3.frac (-2146906070208625004860050965821840735217402430335270121315015814616380288834712090877348824841180925187120562299983176241123631047385624784689425048658165905819) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a838228727b44286
  have hBridge53 : q11EdgeS004G002082P04AtanSeries.hi = N3.frac (-2146906070188291804296594769757522968177710235466083137369286233082760283683798484658595705901624470720390700369017662867699562150875539940932688442539666032229) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_44fe01806673d93c
  have hInt54 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt55 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt56 : (-2146906070208625004860050965821840735217402430335270121315015814616380288834712090877348824841180925187120562299983176241123631047385624784689425048658165905819 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) = (-2146906070208625004860050965821840735217402430335270121315015814616380288834712090877348824841180925187120562299983176241123631047385624784689425048658165905819 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS004G002082P04AtanDown * q11EdgeS004G002082P04AtanH0) - (((-q11EdgeS004G002082P04AtanDown) * q11EdgeS004G002082P04AtanP6) / (13 : Rat))) = q11EdgeS004G002082P04AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt59 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt60 : (-2146906070188291804296594769757522968177710235466083137369286233082760283683798484658595705901624470720390700369017662867699562150875539940932688442539666032229 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) = (-2146906070188291804296594769757522968177710235466083137369286233082760283683798484658595705901624470720390700369017662867699562150875539940932688442539666032229 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS004G002082P04AtanDown * q11EdgeS004G002082P04AtanH0) + (((-q11EdgeS004G002082P04AtanDown) * q11EdgeS004G002082P04AtanP6) / (13 : Rat))) + (q11EdgeS004G002082P04AtanUp - q11EdgeS004G002082P04AtanDown)) = q11EdgeS004G002082P04AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_0165c70798968057 : q11EdgeS004G002082P04AtanShifted.lo = N3.frac (771894857514019209251452819797975054054404793636015300286919194894698065736288863464715029192086281763214649717853760262105801665151938544238633764129656552760442473497978709) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G002082P04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_963b886f8448603f : q11EdgeS004G002082P04AtanShifted.hi = N3.frac (154378971503191666873665954632961328632338754074230483279397197850625234223949215037583405850092870000379177913671035549355355275092997848780190906163554681200605281962067183) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G002082P04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G002082P04AtanShifted_exact : atanS q11EdgeS004G002082P04AtanReduced = q11EdgeS004G002082P04AtanShifted := by
  refine q11AtanS082_exact q11EdgeS004G002082P04AtanReduced q11EdgeS004G002082P04AtanRatio q11EdgeS004G002082P04AtanIndex q11EdgeS004G002082P04AtanSeries q11EdgeS004G002082P04AtanShifted
    q11EdgeS004G002082P04AtanIndex_exact q11EdgeS004G002082P04AtanRatio_exact q11EdgeS004G002082P04AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 2).lo = N3.frac (463647609000806116214) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 2).hi = N3.frac (463647609000806116215) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS004G002082P04AtanSeries.lo = N3.frac (-2146906070208625004860050965821840735217402430335270121315015814616380288834712090877348824841180925187120562299983176241123631047385624784689425048658165905819) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a838228727b44286
  have hBridge9 : q11EdgeS004G002082P04AtanSeries.hi = N3.frac (-2146906070188291804296594769757522968177710235466083137369286233082760283683798484658595705901624470720390700369017662867699562150875539940932688442539666032229) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_44fe01806673d93c
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt12 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt13 : ((463647609000806116214 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) + (-2146906070208625004860050965821840735217402430335270121315015814616380288834712090877348824841180925187120562299983176241123631047385624784689425048658165905819 : Int) * 1000000000000000000000) * (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) = (771894857514019209251452819797975054054404793636015300286919194894698065736288863464715029192086281763214649717853760262105801665151938544238633764129656552760442473497978709 : Int) * 1000000000000000000000 * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 2).lo + q11EdgeS004G002082P04AtanSeries.lo) = N3.frac (771894857514019209251452819797975054054404793636015300286919194894698065736288863464715029192086281763214649717853760262105801665151938544238633764129656552760442473497978709) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt17 : (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt18 : ((463647609000806116215 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) + (-2146906070188291804296594769757522968177710235466083137369286233082760283683798484658595705901624470720390700369017662867699562150875539940932688442539666032229 : Int) * 1000000000000000000000) * (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) = (154378971503191666873665954632961328632338754074230483279397197850625234223949215037583405850092870000379177913671035549355355275092997848780190906163554681200605281962067183 : Int) * 1000000000000000000000 * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 2).hi + q11EdgeS004G002082P04AtanSeries.hi) = N3.frac (154378971503191666873665954632961328632338754074230483279397197850625234223949215037583405850092870000379177913671035549355355275092997848780190906163554681200605281962067183) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS004G002082P04AtanShifted.lo = N3.frac (771894857514019209251452819797975054054404793636015300286919194894698065736288863464715029192086281763214649717853760262105801665151938544238633764129656552760442473497978709) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0165c70798968057
  have hBridge21 : q11EdgeS004G002082P04AtanShifted.hi = N3.frac (154378971503191666873665954632961328632338754074230483279397197850625234223949215037583405850092870000379177913671035549355355275092997848780190906163554681200605281962067183) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_963b886f8448603f
  have hInt22 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt23 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt24 : (771894857514019209251452819797975054054404793636015300286919194894698065736288863464715029192086281763214649717853760262105801665151938544238633764129656552760442473497978709 : Int) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) = (771894857514019209251452819797975054054404793636015300286919194894698065736288863464715029192086281763214649717853760262105801665151938544238633764129656552760442473497978709 : Int) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 2).lo + q11EdgeS004G002082P04AtanSeries.lo) = q11EdgeS004G002082P04AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt27 : (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt28 : (154378971503191666873665954632961328632338754074230483279397197850625234223949215037583405850092870000379177913671035549355355275092997848780190906163554681200605281962067183 : Int) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) = (154378971503191666873665954632961328632338754074230483279397197850625234223949215037583405850092870000379177913671035549355355275092997848780190906163554681200605281962067183 : Int) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 2).hi + q11EdgeS004G002082P04AtanSeries.hi) = q11EdgeS004G002082P04AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS004G002082P04AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_583fdd274027c5cf : q11EdgeS004G002082P04AtanPositive.lo = N3.frac (507374542167108245411276006163192912994216469180967418374539440054306684467042260751233906941332482899240159971981910005222622309470776305708488293225443722898963853242104593) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G002082P04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_94bb401a0d132fbc : q11EdgeS004G002082P04AtanPositive.hi = N3.frac (2536872710837480352183789118463701990545138760489517008255021040413105088678831005456220845254972523115218961232469564136417064163847356756676918755751721719886487740041697451) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G002082P04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G002082P04AtanPositive_exact : atanP q11EdgeS004G002082P04AtanMagnitude = q11EdgeS004G002082P04AtanPositive := by
  refine q11AtanP082_exact q11EdgeS004G002082P04AtanMagnitude q11EdgeS004G002082P04AtanReduced q11EdgeS004G002082P04AtanShifted q11EdgeS004G002082P04AtanPositive
    q11EdgeS004G002082P04AtanReduced_exact q11EdgeS004G002082P04AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G002082P04AtanMagnitude = N3.frac (318459217452706913011) (122218864070000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (122218864070000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 122218864069999999999 rfl
  have hInt7 : (1 : Int) * 122218864070000000000 < (318459217452706913011 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 196240353382706913010 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS004G002082P04AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS004G002082P04AtanShifted.lo = N3.frac (771894857514019209251452819797975054054404793636015300286919194894698065736288863464715029192086281763214649717853760262105801665151938544238633764129656552760442473497978709) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0165c70798968057
  have hBridge24 : q11EdgeS004G002082P04AtanShifted.hi = N3.frac (154378971503191666873665954632961328632338754074230483279397197850625234223949215037583405850092870000379177913671035549355355275092997848780190906163554681200605281962067183) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_963b886f8448603f
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt32 : (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt33 : ((157079632679489661923 : Int) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) - (154378971503191666873665954632961328632338754074230483279397197850625234223949215037583405850092870000379177913671035549355355275092997848780190906163554681200605281962067183 : Int) * 100000000000000000000) * (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) = (507374542167108245411276006163192912994216469180967418374539440054306684467042260751233906941332482899240159971981910005222622309470776305708488293225443722898963853242104593 : Int) * 100000000000000000000 * ((122737884521484375 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G002082P04AtanShifted.hi) = N3.frac (507374542167108245411276006163192912994216469180967418374539440054306684467042260751233906941332482899240159971981910005222622309470776305708488293225443722898963853242104593) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt42 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt43 : ((314159265358979323847 : Int) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) - (771894857514019209251452819797975054054404793636015300286919194894698065736288863464715029192086281763214649717853760262105801665151938544238633764129656552760442473497978709 : Int) * 200000000000000000000) * (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) = (2536872710837480352183789118463701990545138760489517008255021040413105088678831005456220845254972523115218961232469564136417064163847356756676918755751721719886487740041697451 : Int) * 200000000000000000000 * ((613689422607421875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G002082P04AtanShifted.lo) = N3.frac (2536872710837480352183789118463701990545138760489517008255021040413105088678831005456220845254972523115218961232469564136417064163847356756676918755751721719886487740041697451) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS004G002082P04AtanPositive.lo = N3.frac (507374542167108245411276006163192912994216469180967418374539440054306684467042260751233906941332482899240159971981910005222622309470776305708488293225443722898963853242104593) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_583fdd274027c5cf
  have hBridge46 : q11EdgeS004G002082P04AtanPositive.hi = N3.frac (2536872710837480352183789118463701990545138760489517008255021040413105088678831005456220845254972523115218961232469564136417064163847356756676918755751721719886487740041697451) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_94bb401a0d132fbc
  have hInt47 : (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt48 : (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt49 : (507374542167108245411276006163192912994216469180967418374539440054306684467042260751233906941332482899240159971981910005222622309470776305708488293225443722898963853242104593 : Int) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) = (507374542167108245411276006163192912994216469180967418374539440054306684467042260751233906941332482899240159971981910005222622309470776305708488293225443722898963853242104593 : Int) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G002082P04AtanShifted.hi) = q11EdgeS004G002082P04AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt52 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt53 : (2536872710837480352183789118463701990545138760489517008255021040413105088678831005456220845254972523115218961232469564136417064163847356756676918755751721719886487740041697451 : Int) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) = (2536872710837480352183789118463701990545138760489517008255021040413105088678831005456220845254972523115218961232469564136417064163847356756676918755751721719886487740041697451 : Int) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G002082P04AtanShifted.lo) = q11EdgeS004G002082P04AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS004G002082P04AtanValue_exact : atanI q11EdgeS004G002082P04AtanArgument = q11EdgeS004G002082P04AtanValue := by
  refine q11AtanI082_exact q11EdgeS004G002082P04AtanArgument q11EdgeS004G002082P04AtanMagnitude q11EdgeS004G002082P04AtanPositive q11EdgeS004G002082P04AtanValue
    q11EdgeS004G002082P04AtanMagnitude_exact q11EdgeS004G002082P04AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G002082P04AtanArgument = N3.frac (318459217452706913011) (122218864070000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (122218864070000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 122218864069999999999 rfl
  have hInt7 : (0 : Int) * 122218864070000000000 ≤ (318459217452706913011 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 318459217452706913011 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS004G002082P04AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G002082P04AtanPositive.lo = N3.frac (507374542167108245411276006163192912994216469180967418374539440054306684467042260751233906941332482899240159971981910005222622309470776305708488293225443722898963853242104593) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_583fdd274027c5cf
  have hBridge10 : q11EdgeS004G002082P04AtanPositive.hi = N3.frac (2536872710837480352183789118463701990545138760489517008255021040413105088678831005456220845254972523115218961232469564136417064163847356756676918755751721719886487740041697451) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_94bb401a0d132fbc
  have hInt11 : 0 < ((122737884521484375 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt12 : (1324195537844 : Int) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) ≤ (507374542167108245411276006163192912994216469180967418374539440054306684467042260751233906941332482899240159971981910005222622309470776305708488293225443722898963853242104593 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 286565533750724312057601823006557197740027907099492867293043967230876804829184948244484856411044267626219215290370178013429062500535762946377806690075459062011596069475975168 rfl
  have hInt13 : (507374542167108245411276006163192912994216469180967418374539440054306684467042260751233906941332482899240159971981910005222622309470776305708488293225443722898963853242104593 : Int) * 1099511627776 < ((1324195537844 : Int)+1) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 134719837485509146613095690975154813150253924226249571113455631843095614768096666968992004471299597399099900956846803125457198416919687139585574810677232137988403930524024831 rfl
  have hBridge14 : (rdn q11EdgeS004G002082P04AtanPositive.lo) = N3.frac (1324195537844) 1099511627776 := root129_rdn_cert (1324195537844 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((613689422607421875 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt16 : ((1324195537846 : Int)-1) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) < (2536872710837480352183789118463701990545138760489517008255021040413105088678831005456220845254972523115218961232469564136417064163847356756676918755751721719886487740041697451 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1458491437871363619953353221490645569504452232333206772063394989218574294286487628849566591375528054654607989885593339860229221284673640844014131170974125000714298463119998975 rfl
  have hInt17 : (2536872710837480352183789118463701990545138760489517008255021040413105088678831005456220845254972523115218961232469564136417064163847356756676918755751721719886487740041697451 : Int) * 1099511627776 ≤ (1324195537846 : Int) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 647935418309803673400134348417914484946956924295505419969103006151287803699920447217817713036191270471987591350491565834202083302603609585802776332789330999285701536880001024 rfl
  have hBridge18 : (rup q11EdgeS004G002082P04AtanPositive.hi) = N3.frac (1324195537846) 1099511627776 := root129_rup_cert (1324195537846 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS004G002082P04AtanValue.lo = N3.frac (331048884461) (274877906944) := rfl
  have hBridge20 : q11EdgeS004G002082P04AtanValue.hi = N3.frac (662097768923) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1324195537844 : Int) * 274877906944 = (331048884461 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS004G002082P04AtanPositive.lo) = q11EdgeS004G002082P04AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1324195537846 : Int) * 549755813888 = (662097768923 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS004G002082P04AtanPositive.hi) = q11EdgeS004G002082P04AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS004G002082P04 : EV := ⟨⟨((-118825796727 : Rat) / 1099511627776), ((-118825796721 : Rat) / 1099511627776)⟩, ⟨((1022739711369 : Rat) / 2199023255552), ((511369855687 : Rat) / 1099511627776)⟩, ⟨((331048884461 : Rat) / 274877906944), ((662097768923 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS004G002082P04AtU_exact : edge q11EdgeS004G002082P04U q11EdgeS004G002082Y = q11EdgeS004G002082P04 := by
  refine q11Edge082_exact q11EdgeS004G002082P04U q11EdgeS004G002082Y q11EdgeS004G002082P04LogArgument q11EdgeS004G002082P04AtanArgument q11EdgeS004G002082P04LogValue q11EdgeS004G002082P04AtanValue q11EdgeS004G002082P04
    q11EdgeS004G002082P04LogArgument_exact q11EdgeS004G002082P04AtanArgument_exact q11EdgeS004G002082P04LogValue_exact q11EdgeS004G002082P04AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G002082P04U = N3.frac (318459217452706913011) (214242149019432445000) := rfl
  have hBridge5 : q11EdgeS004G002082Y = N3.frac (24443772814000000) (42848429803886489) := rfl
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
  have hInt17 : 0 < (214242149019432445000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 214242149019432444999 rfl
  have hInt18 : (0 : Int) * 214242149019432445000 ≤ (318459217452706913011 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 318459217452706913011 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS004G002082P04U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (42848429803886489 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 42848429803886488 rfl
  have hInt22 : (0 : Int) * 42848429803886489 ≤ (24443772814000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 24443772814000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS004G002082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS004G002082P04LogValue.lo = N3.frac (1022739711369) (1099511627776) := rfl
  have hBridge25 : q11EdgeS004G002082P04LogValue.hi = N3.frac (511369855687) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1022739711369 : Int) * (2199023255552 : Int) = (1022739711369 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G002082P04LogValue.lo) = N3.frac (1022739711369) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (511369855687 : Int) * (1099511627776 : Int) = (511369855687 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G002082P04LogValue.hi) = N3.frac (511369855687) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS004G002082P04AtanValue.lo = N3.frac (331048884461) (274877906944) := rfl
  have hBridge37 : q11EdgeS004G002082P04AtanValue.hi = N3.frac (662097768923) (549755813888) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1022739711369 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1176283544183 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G002082P04LogValue.lo) - (1 : Rat)) = N3.frac (-1176283544183) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (214242149019432445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (471123468013169059715235184640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (318459217452706913011 : Int) * (-1176283544183 : Int) * (471123468013169059715235184640000 : Int) = (-374598336983014776823724156065013 : Int) * 214242149019432445000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS004G002082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G002082P04LogValue.lo) - (1 : Rat))) = N3.frac (-374598336983014776823724156065013) (471123468013169059715235184640000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (42848429803886489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (92016302346322081975631872 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (24443772814000000 : Int) * (331048884461 : Int) * (92016302346322081975631872 : Int) = (63219404078850147212921875 : Int) * 42848429803886489 * 274877906944 := rfl
  have hBridge52 : (q11EdgeS004G002082Y * q11EdgeS004G002082P04AtanValue.lo) = N3.frac (63219404078850147212921875) (92016302346322081975631872) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (471123468013169059715235184640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (92016302346322081975631872 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (471123468013169059715235184640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-374598336983014776823724156065013 : Int) * 92016302346322081975631872 + (63219404078850147212921875 : Int) * 471123468013169059715235184640000) * (471123468013169059715235184640000 : Int) = (-50914988099302023093564156065013 : Int) * 471123468013169059715235184640000 * 92016302346322081975631872 := rfl
  have hBridge57 : ((q11EdgeS004G002082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G002082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS004G002082Y * q11EdgeS004G002082P04AtanValue.lo)) = N3.frac (-50914988099302023093564156065013) (471123468013169059715235184640000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((511369855687 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-588141772089 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G002082P04LogValue.hi) - (1 : Rat)) = N3.frac (-588141772089) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (214242149019432445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (235561734006584529857617592320000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (318459217452706913011 : Int) * (-588141772089 : Int) * (235561734006584529857617592320000 : Int) = (-187299168490711240368230310749979 : Int) * 214242149019432445000 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS004G002082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G002082P04LogValue.hi) - (1 : Rat))) = N3.frac (-187299168490711240368230310749979) (235561734006584529857617592320000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (42848429803886489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (184032604692644163951263744 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (24443772814000000 : Int) * (662097768923 : Int) * (184032604692644163951263744 : Int) = (126438808157891261400953125 : Int) * 42848429803886489 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS004G002082Y * q11EdgeS004G002082P04AtanValue.hi) = N3.frac (126438808157891261400953125) (184032604692644163951263744) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (235561734006584529857617592320000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (184032604692644163951263744 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (235561734006584529857617592320000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-187299168490711240368230310749979 : Int) * 184032604692644163951263744 + (126438808157891261400953125 : Int) * 235561734006584529857617592320000) * (235561734006584529857617592320000 : Int) = (-25457494048610425775010310749979 : Int) * 235561734006584529857617592320000 * 184032604692644163951263744 := rfl
  have hBridge77 : ((q11EdgeS004G002082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G002082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS004G002082Y * q11EdgeS004G002082P04AtanValue.hi)) = N3.frac (-25457494048610425775010310749979) (235561734006584529857617592320000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (471123468013169059715235184640000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-118825796727 : Int) * 471123468013169059715235184640000 ≤ (-50914988099302023093564156065013 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 192877507753592170500806160678912 rfl
  have hInt80 : (-50914988099302023093564156065013 : Int) * 1099511627776 < ((-118825796727 : Int)+1) * 471123468013169059715235184640000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 278245960259576889214429023961087 rfl
  have hBridge81 : (rdn ((q11EdgeS004G002082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G002082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS004G002082Y * q11EdgeS004G002082P04AtanValue.lo))) = N3.frac (-118825796727) 1099511627776 := root129_rdn_cert (-118825796727 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (235561734006584529857617592320000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-118825796721 : Int)-1) * 235561734006584529857617592320000 < (-25457494048610425775010310749979 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 62766239605194512334386727223295 rfl
  have hInt84 : (-25457494048610425775010310749979 : Int) * 1099511627776 ≤ (-118825796721 : Int) * 235561734006584529857617592320000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 172795494401390017523230865096704 rfl
  have hBridge85 : (rup ((q11EdgeS004G002082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G002082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS004G002082Y * q11EdgeS004G002082P04AtanValue.hi))) = N3.frac (-118825796721) 1099511627776 := root129_rup_cert (-118825796721 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS004G002082P04.g.lo = N3.frac (-118825796727) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-118825796727 : Int) * 1099511627776 = (-118825796727 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS004G002082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G002082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS004G002082Y * q11EdgeS004G002082P04AtanValue.lo))) = q11EdgeS004G002082P04.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS004G002082P04.g.hi = N3.frac (-118825796721) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-118825796721 : Int) * 1099511627776 = (-118825796721 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS004G002082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G002082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS004G002082Y * q11EdgeS004G002082P04AtanValue.hi))) = q11EdgeS004G002082P04.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS004G002082P04.l.lo = N3.frac (1022739711369) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1022739711369 : Int) * 2199023255552 = (1022739711369 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G002082P04LogValue.lo) = q11EdgeS004G002082P04.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS004G002082P04.l.hi = N3.frac (511369855687) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (511369855687 : Int) * 1099511627776 = (511369855687 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G002082P04LogValue.hi) = q11EdgeS004G002082P04.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS004G002082P04.a.lo = N3.frac (331048884461) (274877906944) := rfl
  have hInt107 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (331048884461 : Int) * 274877906944 = (331048884461 : Int) * 274877906944 := rfl
  have hBridge110 : q11EdgeS004G002082P04AtanValue.lo = q11EdgeS004G002082P04.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS004G002082P04.a.hi = N3.frac (662097768923) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (662097768923 : Int) * 549755813888 = (662097768923 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS004G002082P04AtanValue.hi = q11EdgeS004G002082P04.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS004G002082P04_exact : edge (q11EdgeS004G002082X - pinnedEdge 4) q11EdgeS004G002082Y = q11EdgeS004G002082P04 := by
  rw [q11EdgeS004G002082P04U_exact]
  exact q11EdgeS004G002082P04AtU_exact

end Li2Lean.P0.Q11Data
end
