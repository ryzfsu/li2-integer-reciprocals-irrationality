/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S002G021.Coordinates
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
def q11EdgeS002G021082P06U : Rat := ((6997004476815157848921 : Rat) / 5030425598317546645000)
def q11EdgeS002G021082P06LogArgument : Rat := ((49755846049256592616980519859449511860864241 : Rat) / 25305181700208447147234873291750756025000000)
def q11EdgeS002G021082P06AtanArgument : Rat := ((6997004476815157848921 : Rat) / 893182176650000000000)
theorem q11EdgeS002G021082P06U_exact : q11EdgeS002G021082X - pinnedEdge 6 = q11EdgeS002G021082P06U := by
  have hBridge1 : q11EdgeS002G021082X = N3.frac (12027430075132704493921) (5030425598317546645000) := rfl
  have hBridge2 : pinnedEdge 6 = N3.frac (32) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5030425598317546645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5030425598317546645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12027430075132704493921 : Int) * 32 - (32 : Int) * 5030425598317546645000) * (5030425598317546645000 : Int) = (6997004476815157848921 : Int) * 5030425598317546645000 * 32 := rfl
  have hBridge7 : (q11EdgeS002G021082X - pinnedEdge 6) = N3.frac (6997004476815157848921) (5030425598317546645000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS002G021082P06U = N3.frac (6997004476815157848921) (5030425598317546645000) := rfl
  have hInt9 : (5030425598317546645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5030425598317546645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (6997004476815157848921 : Int) * 5030425598317546645000 = (6997004476815157848921 : Int) * 5030425598317546645000 := rfl
  have hBridge12 : (q11EdgeS002G021082X - pinnedEdge 6) = q11EdgeS002G021082P06U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS002G021082P06LogArgument_exact : q11EdgeS002G021082P06U ^ 2 + q11EdgeS002G021082Y ^ 2 = q11EdgeS002G021082P06LogArgument := by
  have hBridge1 : q11EdgeS002G021082P06U = N3.frac (6997004476815157848921) (5030425598317546645000) := rfl
  have hInt2 : (5030425598317546645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5030425598317546645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (25305181700208447147234873291750756025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (6997004476815157848921 : Int) * (6997004476815157848921 : Int) * (25305181700208447147234873291750756025000000 : Int) = (48958071648571360811758019859449511860864241 : Int) * 5030425598317546645000 * 5030425598317546645000 := rfl
  have hBridge6 : (q11EdgeS002G021082P06U * q11EdgeS002G021082P06U) = N3.frac (48958071648571360811758019859449511860864241) (25305181700208447147234873291750756025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G021082P06U ^ 2) = (q11EdgeS002G021082P06U * q11EdgeS002G021082P06U) := pow_two q11EdgeS002G021082P06U
  have hBridge8 : (q11EdgeS002G021082P06U ^ 2) = N3.frac (48958071648571360811758019859449511860864241) (25305181700208447147234873291750756025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G021082Y = N3.frac (178636435330000000) (1006085119663509329) := rfl
  have hInt10 : (1006085119663509329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1006085119663509329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1012207268008337885889394931670030241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (178636435330000000 : Int) * (178636435330000000 : Int) * (1012207268008337885889394931670030241 : Int) = (31910976027409272208900000000000000 : Int) * 1006085119663509329 * 1006085119663509329 := rfl
  have hBridge14 : (q11EdgeS002G021082Y * q11EdgeS002G021082Y) = N3.frac (31910976027409272208900000000000000) (1012207268008337885889394931670030241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS002G021082Y ^ 2) = (q11EdgeS002G021082Y * q11EdgeS002G021082Y) := pow_two q11EdgeS002G021082Y
  have hBridge16 : (q11EdgeS002G021082Y ^ 2) = N3.frac (31910976027409272208900000000000000) (1012207268008337885889394931670030241) := hBridge15.trans hBridge14
  have hInt17 : (25305181700208447147234873291750756025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1012207268008337885889394931670030241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (25305181700208447147234873291750756025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((48958071648571360811758019859449511860864241 : Int) * 1012207268008337885889394931670030241 + (31910976027409272208900000000000000 : Int) * 25305181700208447147234873291750756025000000) * (25305181700208447147234873291750756025000000 : Int) = (49755846049256592616980519859449511860864241 : Int) * 25305181700208447147234873291750756025000000 * 1012207268008337885889394931670030241 := rfl
  have hBridge21 : ((q11EdgeS002G021082P06U ^ 2) + (q11EdgeS002G021082Y ^ 2)) = N3.frac (49755846049256592616980519859449511860864241) (25305181700208447147234873291750756025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS002G021082P06LogArgument = N3.frac (49755846049256592616980519859449511860864241) (25305181700208447147234873291750756025000000) := rfl
  have hInt23 : (25305181700208447147234873291750756025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (25305181700208447147234873291750756025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (49755846049256592616980519859449511860864241 : Int) * 25305181700208447147234873291750756025000000 = (49755846049256592616980519859449511860864241 : Int) * 25305181700208447147234873291750756025000000 := rfl
  have hBridge26 : ((q11EdgeS002G021082P06U ^ 2) + (q11EdgeS002G021082Y ^ 2)) = q11EdgeS002G021082P06LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS002G021082P06AtanArgument_exact : q11EdgeS002G021082P06U / q11EdgeS002G021082Y = q11EdgeS002G021082P06AtanArgument := by
  have hBridge1 : q11EdgeS002G021082P06U = N3.frac (6997004476815157848921) (5030425598317546645000) := rfl
  have hBridge2 : q11EdgeS002G021082Y = N3.frac (178636435330000000) (1006085119663509329) := rfl
  have hInt3 : (5030425598317546645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1006085119663509329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (893182176650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (178636435330000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (6997004476815157848921 : Int) * 1006085119663509329 * (893182176650000000000 : Int) = (6997004476815157848921 : Int) * 5030425598317546645000 * (178636435330000000 : Int) := rfl
  have hBridge8 : (q11EdgeS002G021082P06U / q11EdgeS002G021082Y) = N3.frac (6997004476815157848921) (893182176650000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS002G021082P06AtanArgument = N3.frac (6997004476815157848921) (893182176650000000000) := rfl
  have hInt10 : (893182176650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (893182176650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6997004476815157848921 : Int) * 893182176650000000000 = (6997004476815157848921 : Int) * 893182176650000000000 := rfl
  have hBridge13 : (q11EdgeS002G021082P06U / q11EdgeS002G021082Y) = q11EdgeS002G021082P06AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS002G021082P06LogK : Int := 1
def q11EdgeS002G021082P06LogDown : Rat := ((270236803321 : Rat) / 274877906944)
def q11EdgeS002G021082P06LogUp : Rat := ((1080947213285 : Rat) / 1099511627776)
def q11EdgeS002G021082P06LogY : Rat := ((-4641103623 : Rat) / 545114710265)
theorem q11EdgeS002G021082P06LogK_exact : logRed q11EdgeS002G021082P06LogArgument = q11EdgeS002G021082P06LogK := by
  have hBridge1 : q11EdgeS002G021082P06LogArgument = N3.frac (49755846049256592616980519859449511860864241) (25305181700208447147234873291750756025000000) := rfl
  have hInt2 : (25305181700208447147234873291750756025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (8207412473903393476869098660250069577249361 : Int) * 49755846049256592616980519859449511860864241 + (-16137673159285063953760323850852441659695881 : Int) * 25305181700208447147234873291750756025000000 = 1 := rfl
  have hBridge4 : q11EdgeS002G021082P06LogArgument.num = (49755846049256592616980519859449511860864241 : Int) ∧ q11EdgeS002G021082P06LogArgument.den = (25305181700208447147234873291750756025000000 : Nat) := N3.canonical hInt2 (8207412473903393476869098660250069577249361) (-16137673159285063953760323850852441659695881) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 145 ≤ 49755846049256592616980519859449511860864241 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (49755846049256592616980519859449511860864241 : Nat) < 2 ^ (145 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 49755846049256592616980519859449511860864241 = 145 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 25305181700208447147234873291750756025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (25305181700208447147234873291750756025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 25305181700208447147234873291750756025000000 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (25305181700208447147234873291750756025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (50610363400416894294469746583501512050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (49755846049256592616980519859449511860864241 : Int) * 1 * (50610363400416894294469746583501512050000000 : Int) = (49755846049256592616980519859449511860864241 : Int) * 25305181700208447147234873291750756025000000 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS002G021082P06LogArgument / pow2z (1 : Int)) = N3.frac (49755846049256592616980519859449511860864241) (50610363400416894294469746583501512050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (50610363400416894294469746583501512050000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 50610363400416894294469746583501512049999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (49755846049256592616980519859449511860864241 : Int) * 3 ≤ (4 : Int) * 50610363400416894294469746583501512050000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 53173915453897799326937426755657512617407277 rfl
  have hBridge42 : (q11EdgeS002G021082P06LogArgument / pow2z (1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (50610363400416894294469746583501512050000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 50610363400416894294469746583501512049999999 rfl
  have hInt45 : (2 : Int) * 50610363400416894294469746583501512050000000 ≤ (49755846049256592616980519859449511860864241 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 48046811346935989262002066411345511482592723 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS002G021082P06LogArgument / pow2z (1 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (145 : Int) - 144 = 1 := rfl
  have he : (Nat.log2 q11EdgeS002G021082P06LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS002G021082P06LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 49755846049256592616980519859449511860864241 : Int) - (Nat.log2 25305181700208447147234873291750756025000000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS002G021082P06LogArgument (1) he hBridge42 hBridge46
theorem q11EdgeS002G021082P06LogDown_exact : rdn (q11EdgeS002G021082P06LogArgument / pow2z q11EdgeS002G021082P06LogK) = q11EdgeS002G021082P06LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G021082P06LogK = pow2z (1 : Int) := by simp only [q11EdgeS002G021082P06LogK]
  have hBridge8 : pow2z q11EdgeS002G021082P06LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G021082P06LogArgument = N3.frac (49755846049256592616980519859449511860864241) (25305181700208447147234873291750756025000000) := rfl
  have hInt10 : (25305181700208447147234873291750756025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (50610363400416894294469746583501512050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (49755846049256592616980519859449511860864241 : Int) * 1 * (50610363400416894294469746583501512050000000 : Int) = (49755846049256592616980519859449511860864241 : Int) * 25305181700208447147234873291750756025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS002G021082P06LogArgument / pow2z q11EdgeS002G021082P06LogK) = N3.frac (49755846049256592616980519859449511860864241) (50610363400416894294469746583501512050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (50610363400416894294469746583501512050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1080947213284 : Int) * 50610363400416894294469746583501512050000000 ≤ (49755846049256592616980519859449511860864241 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 18986691554483226864388259979614379860758016 rfl
  have hInt18 : (49755846049256592616980519859449511860864241 : Int) * 1099511627776 < ((1080947213284 : Int)+1) * 50610363400416894294469746583501512050000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 31623671845933667430081486603887132189241983 rfl
  have hBridge19 : (rdn (q11EdgeS002G021082P06LogArgument / pow2z q11EdgeS002G021082P06LogK)) = N3.frac (1080947213284) 1099511627776 := root129_rdn_cert (1080947213284 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G021082P06LogDown = N3.frac (270236803321) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1080947213284 : Int) * 274877906944 = (270236803321 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS002G021082P06LogArgument / pow2z q11EdgeS002G021082P06LogK)) = q11EdgeS002G021082P06LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G021082P06LogUp_exact : rup (q11EdgeS002G021082P06LogArgument / pow2z q11EdgeS002G021082P06LogK) = q11EdgeS002G021082P06LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G021082P06LogK = pow2z (1 : Int) := by simp only [q11EdgeS002G021082P06LogK]
  have hBridge8 : pow2z q11EdgeS002G021082P06LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G021082P06LogArgument = N3.frac (49755846049256592616980519859449511860864241) (25305181700208447147234873291750756025000000) := rfl
  have hInt10 : (25305181700208447147234873291750756025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (50610363400416894294469746583501512050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (49755846049256592616980519859449511860864241 : Int) * 1 * (50610363400416894294469746583501512050000000 : Int) = (49755846049256592616980519859449511860864241 : Int) * 25305181700208447147234873291750756025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS002G021082P06LogArgument / pow2z q11EdgeS002G021082P06LogK) = N3.frac (49755846049256592616980519859449511860864241) (50610363400416894294469746583501512050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (50610363400416894294469746583501512050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1080947213285 : Int)-1) * 50610363400416894294469746583501512050000000 < (49755846049256592616980519859449511860864241 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 18986691554483226864388259979614379860758015 rfl
  have hInt18 : (49755846049256592616980519859449511860864241 : Int) * 1099511627776 ≤ (1080947213285 : Int) * 50610363400416894294469746583501512050000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 31623671845933667430081486603887132189241984 rfl
  have hBridge19 : (rup (q11EdgeS002G021082P06LogArgument / pow2z q11EdgeS002G021082P06LogK)) = N3.frac (1080947213285) 1099511627776 := root129_rup_cert (1080947213285 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G021082P06LogUp = N3.frac (1080947213285) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1080947213285 : Int) * 1099511627776 = (1080947213285 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS002G021082P06LogArgument / pow2z q11EdgeS002G021082P06LogK)) = q11EdgeS002G021082P06LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G021082P06LogY_exact : logCoordinate q11EdgeS002G021082P06LogDown = q11EdgeS002G021082P06LogY := by
  have hBridge1 : q11EdgeS002G021082P06LogDown = N3.frac (270236803321) (274877906944) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((270236803321 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (-4641103623 : Int) * 274877906944 * 1 := rfl
  have hBridge7 : (q11EdgeS002G021082P06LogDown - (1 : Rat)) = N3.frac (-4641103623) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((270236803321 : Int) * 1 + (1 : Int) * 274877906944) * (274877906944 : Int) = (545114710265 : Int) * 274877906944 * 1 := rfl
  have hBridge13 : (q11EdgeS002G021082P06LogDown + (1 : Rat)) = N3.frac (545114710265) (274877906944) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (545114710265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (545114710265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-4641103623 : Int) * 274877906944 * (545114710265 : Int) = (-4641103623 : Int) * 274877906944 * (545114710265 : Int) := rfl
  have hBridge19 : ((q11EdgeS002G021082P06LogDown - (1 : Rat)) / (q11EdgeS002G021082P06LogDown + (1 : Rat))) = N3.frac (-4641103623) (545114710265) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS002G021082P06LogDown = ((q11EdgeS002G021082P06LogDown - (1 : Rat)) / (q11EdgeS002G021082P06LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS002G021082P06LogDown = N3.frac (-4641103623) (545114710265) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS002G021082P06LogY = N3.frac (-4641103623) (545114710265) := rfl
  have hInt23 : (545114710265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (545114710265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-4641103623 : Int) * 545114710265 = (-4641103623 : Int) * 545114710265 := rfl
  have hBridge26 : logCoordinate q11EdgeS002G021082P06LogDown = q11EdgeS002G021082P06LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS002G021082P06LogH0 : Rat := ((178393997831584495474570797190838800857324591275698839657003970326291514426847596322868565522521464548798554018680117468 : Rat) / 178389687267509122804685401780312960956534557028165588582425279250396113811658120187123297200115587277247800046611328125)
def q11EdgeS002G021082P06LogH1 : Rat := ((600361493931122029407214666417667038152225686648431995698987774436498934269132453909009799101101 : Rat) / 1801006146827387596844298662466772814118337429836854346020738592450629892954782273223443902734375)
def q11EdgeS002G021082P06LogH2 : Rat := ((404083036891560098558119297851991398156504892918038673587141210937409248 : Rat) / 2020310572503972428115850761105928906271104187626210861867654115295828125)
def q11EdgeS002G021082P06LogH3 : Rat := ((971334420663428090071287024265605993784539817687 : Rat) / 6798957599164469098295221543638559784780524398125)
def q11EdgeS002G021082P06LogH4 : Rat := ((3268844379405798673607636 : Rat) / 29417854687382194740652275)
def q11EdgeS002G021082P06LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G021082P06LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G021082P06LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G021082P06LogP1 : Rat := ((21539842839423726129 : Rat) / 297150047347294896370225)
def q11EdgeS002G021082P06LogP2 : Rat := ((463964829547073568372055224294397324641 : Rat) / 88298150638499598679158721345955321880266550625)
def q11EdgeS002G021082P06LogP3 : Rat := ((9993729511463982236321116917134720832953693830557087244689 : Rat) / 26237799642908732832673386507869206574949405034106634569709793705140625)
def q11EdgeS002G021082P06LogP4 : Rat := ((215263363056645030499610310247947183004215646304766679391285733923778345778881 : Rat) / 7796563406179167085906054815873475385793668527432269896193673560392337198938451399235687890625)
def q11EdgeS002G021082P06LogP5 : Rat := ((4636739009325945323115481539985500257053428585920316257142146834167609953516942364794067736081649 : Rat) / 2316749185292326270190719503640428064370578662703449202369159470784365114437118443988614249352150484120101299306640625)
def q11EdgeS002G021082P06LogP6 : Rat := ((99874629548306125056619523930122747088633967706883374596908513601126324263798480164270829558869545335935181758706721 : Rat) / 688422130101421628148408648199375193991169689285865979801119203071533893580743310091392314697051022745918734958969474366388506504551025390625)
theorem q11EdgeS002G021082P06LogH6_exact : hsum (q11EdgeS002G021082P06LogY ^ 2) 6 0 = q11EdgeS002G021082P06LogH6 := by
  have hBridge1 : q11EdgeS002G021082P06LogY = N3.frac (-4641103623) (545114710265) := rfl
  have hInt2 : (545114710265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (545114710265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (297150047347294896370225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-4641103623 : Int) * (-4641103623 : Int) * (297150047347294896370225 : Int) = (21539842839423726129 : Int) * 545114710265 * 545114710265 := rfl
  have hBridge6 : (q11EdgeS002G021082P06LogY * q11EdgeS002G021082P06LogY) = N3.frac (21539842839423726129) (297150047347294896370225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G021082P06LogY ^ 2) = (q11EdgeS002G021082P06LogY * q11EdgeS002G021082P06LogY) := pow_two q11EdgeS002G021082P06LogY
  have hBridge8 : (q11EdgeS002G021082P06LogY ^ 2) = N3.frac (21539842839423726129) (297150047347294896370225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G021082P06LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS002G021082P06LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS002G021082P06LogH5_exact : hsum (q11EdgeS002G021082P06LogY ^ 2) 5 1 = q11EdgeS002G021082P06LogH5 := by
  have hBridge1 : q11EdgeS002G021082P06LogY = N3.frac (-4641103623) (545114710265) := rfl
  have hInt2 : (545114710265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (545114710265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (297150047347294896370225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-4641103623 : Int) * (-4641103623 : Int) * (297150047347294896370225 : Int) = (21539842839423726129 : Int) * 545114710265 * 545114710265 := rfl
  have hBridge6 : (q11EdgeS002G021082P06LogY * q11EdgeS002G021082P06LogY) = N3.frac (21539842839423726129) (297150047347294896370225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G021082P06LogY ^ 2) = (q11EdgeS002G021082P06LogY * q11EdgeS002G021082P06LogY) := pow_two q11EdgeS002G021082P06LogY
  have hBridge8 : (q11EdgeS002G021082P06LogY ^ 2) = N3.frac (21539842839423726129) (297150047347294896370225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G021082P06LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G021082P06LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (297150047347294896370225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (21539842839423726129 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 297150047347294896370225 * 1 := rfl
  have hBridge23 : ((q11EdgeS002G021082P06LogY ^ 2) * q11EdgeS002G021082P06LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G021082P06LogY ^ 2) * q11EdgeS002G021082P06LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G021082P06LogY ^ 2) * q11EdgeS002G021082P06LogH6)) = q11EdgeS002G021082P06LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G021082P06LogY ^ 2) 5 0 q11EdgeS002G021082P06LogH6 q11EdgeS002G021082P06LogH5 q11EdgeS002G021082P06LogH6_exact hBridge32
theorem q11EdgeS002G021082P06LogH4_exact : hsum (q11EdgeS002G021082P06LogY ^ 2) 4 2 = q11EdgeS002G021082P06LogH4 := by
  have hBridge1 : q11EdgeS002G021082P06LogY = N3.frac (-4641103623) (545114710265) := rfl
  have hInt2 : (545114710265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (545114710265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (297150047347294896370225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-4641103623 : Int) * (-4641103623 : Int) * (297150047347294896370225 : Int) = (21539842839423726129 : Int) * 545114710265 * 545114710265 := rfl
  have hBridge6 : (q11EdgeS002G021082P06LogY * q11EdgeS002G021082P06LogY) = N3.frac (21539842839423726129) (297150047347294896370225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G021082P06LogY ^ 2) = (q11EdgeS002G021082P06LogY * q11EdgeS002G021082P06LogY) := pow_two q11EdgeS002G021082P06LogY
  have hBridge8 : (q11EdgeS002G021082P06LogY ^ 2) = N3.frac (21539842839423726129) (297150047347294896370225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G021082P06LogH4 = N3.frac (3268844379405798673607636) (29417854687382194740652275) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G021082P06LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (297150047347294896370225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3268650520820243860072475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (21539842839423726129 : Int) * (1 : Int) * (3268650520820243860072475 : Int) = (21539842839423726129 : Int) * 297150047347294896370225 * 11 := rfl
  have hBridge23 : ((q11EdgeS002G021082P06LogY ^ 2) * q11EdgeS002G021082P06LogH5) = N3.frac (21539842839423726129) (3268650520820243860072475) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3268650520820243860072475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (29417854687382194740652275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3268650520820243860072475 + (21539842839423726129 : Int) * 9) * (29417854687382194740652275 : Int) = (3268844379405798673607636 : Int) * 9 * 3268650520820243860072475 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G021082P06LogY ^ 2) * q11EdgeS002G021082P06LogH5)) = N3.frac (3268844379405798673607636) (29417854687382194740652275) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (29417854687382194740652275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (29417854687382194740652275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3268844379405798673607636 : Int) * 29417854687382194740652275 = (3268844379405798673607636 : Int) * 29417854687382194740652275 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G021082P06LogY ^ 2) * q11EdgeS002G021082P06LogH5)) = q11EdgeS002G021082P06LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G021082P06LogY ^ 2) 4 1 q11EdgeS002G021082P06LogH5 q11EdgeS002G021082P06LogH4 q11EdgeS002G021082P06LogH5_exact hBridge32
theorem q11EdgeS002G021082P06LogH3_exact : hsum (q11EdgeS002G021082P06LogY ^ 2) 3 3 = q11EdgeS002G021082P06LogH3 := by
  have hBridge1 : q11EdgeS002G021082P06LogY = N3.frac (-4641103623) (545114710265) := rfl
  have hInt2 : (545114710265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (545114710265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (297150047347294896370225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-4641103623 : Int) * (-4641103623 : Int) * (297150047347294896370225 : Int) = (21539842839423726129 : Int) * 545114710265 * 545114710265 := rfl
  have hBridge6 : (q11EdgeS002G021082P06LogY * q11EdgeS002G021082P06LogY) = N3.frac (21539842839423726129) (297150047347294896370225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G021082P06LogY ^ 2) = (q11EdgeS002G021082P06LogY * q11EdgeS002G021082P06LogY) := pow_two q11EdgeS002G021082P06LogY
  have hBridge8 : (q11EdgeS002G021082P06LogY ^ 2) = N3.frac (21539842839423726129) (297150047347294896370225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G021082P06LogH3 = N3.frac (971334420663428090071287024265605993784539817687) (6798957599164469098295221543638559784780524398125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G021082P06LogH4 = N3.frac (3268844379405798673607636) (29417854687382194740652275) := rfl
  have hInt19 : (297150047347294896370225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (29417854687382194740652275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (971279657023495585470745934805508540682932056875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (21539842839423726129 : Int) * (3268844379405798673607636 : Int) * (971279657023495585470745934805508540682932056875 : Int) = (7823377133214942934441351442493300229680116 : Int) * 297150047347294896370225 * 29417854687382194740652275 := rfl
  have hBridge23 : ((q11EdgeS002G021082P06LogY ^ 2) * q11EdgeS002G021082P06LogH4) = N3.frac (7823377133214942934441351442493300229680116) (971279657023495585470745934805508540682932056875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (971279657023495585470745934805508540682932056875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (6798957599164469098295221543638559784780524398125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 971279657023495585470745934805508540682932056875 + (7823377133214942934441351442493300229680116 : Int) * 7) * (6798957599164469098295221543638559784780524398125 : Int) = (971334420663428090071287024265605993784539817687 : Int) * 7 * 971279657023495585470745934805508540682932056875 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G021082P06LogY ^ 2) * q11EdgeS002G021082P06LogH4)) = N3.frac (971334420663428090071287024265605993784539817687) (6798957599164469098295221543638559784780524398125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (6798957599164469098295221543638559784780524398125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (6798957599164469098295221543638559784780524398125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (971334420663428090071287024265605993784539817687 : Int) * 6798957599164469098295221543638559784780524398125 = (971334420663428090071287024265605993784539817687 : Int) * 6798957599164469098295221543638559784780524398125 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G021082P06LogY ^ 2) * q11EdgeS002G021082P06LogH4)) = q11EdgeS002G021082P06LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G021082P06LogY ^ 2) 3 2 q11EdgeS002G021082P06LogH4 q11EdgeS002G021082P06LogH3 q11EdgeS002G021082P06LogH4_exact hBridge32
theorem q11EdgeS002G021082P06LogH2_exact : hsum (q11EdgeS002G021082P06LogY ^ 2) 2 4 = q11EdgeS002G021082P06LogH2 := by
  have hBridge1 : q11EdgeS002G021082P06LogY = N3.frac (-4641103623) (545114710265) := rfl
  have hInt2 : (545114710265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (545114710265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (297150047347294896370225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-4641103623 : Int) * (-4641103623 : Int) * (297150047347294896370225 : Int) = (21539842839423726129 : Int) * 545114710265 * 545114710265 := rfl
  have hBridge6 : (q11EdgeS002G021082P06LogY * q11EdgeS002G021082P06LogY) = N3.frac (21539842839423726129) (297150047347294896370225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G021082P06LogY ^ 2) = (q11EdgeS002G021082P06LogY * q11EdgeS002G021082P06LogY) := pow_two q11EdgeS002G021082P06LogY
  have hBridge8 : (q11EdgeS002G021082P06LogY ^ 2) = N3.frac (21539842839423726129) (297150047347294896370225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G021082P06LogH2 = N3.frac (404083036891560098558119297851991398156504892918038673587141210937409248) (2020310572503972428115850761105928906271104187626210861867654115295828125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G021082P06LogH3 = N3.frac (971334420663428090071287024265605993784539817687) (6798957599164469098295221543638559784780524398125) := rfl
  have hInt19 : (297150047347294896370225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (6798957599164469098295221543638559784780524398125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2020310572503972428115850761105928906271104187626210861867654115295828125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (21539842839423726129 : Int) * (971334420663428090071287024265605993784539817687 : Int) * (2020310572503972428115850761105928906271104187626210861867654115295828125 : Int) = (20922390765612934949145630805616902284055392796501213610387878243623 : Int) * 297150047347294896370225 * 6798957599164469098295221543638559784780524398125 := rfl
  have hBridge23 : ((q11EdgeS002G021082P06LogY ^ 2) * q11EdgeS002G021082P06LogH3) = N3.frac (20922390765612934949145630805616902284055392796501213610387878243623) (2020310572503972428115850761105928906271104187626210861867654115295828125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2020310572503972428115850761105928906271104187626210861867654115295828125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2020310572503972428115850761105928906271104187626210861867654115295828125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2020310572503972428115850761105928906271104187626210861867654115295828125 + (20922390765612934949145630805616902284055392796501213610387878243623 : Int) * 5) * (2020310572503972428115850761105928906271104187626210861867654115295828125 : Int) = (404083036891560098558119297851991398156504892918038673587141210937409248 : Int) * 5 * 2020310572503972428115850761105928906271104187626210861867654115295828125 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G021082P06LogY ^ 2) * q11EdgeS002G021082P06LogH3)) = N3.frac (404083036891560098558119297851991398156504892918038673587141210937409248) (2020310572503972428115850761105928906271104187626210861867654115295828125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2020310572503972428115850761105928906271104187626210861867654115295828125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2020310572503972428115850761105928906271104187626210861867654115295828125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (404083036891560098558119297851991398156504892918038673587141210937409248 : Int) * 2020310572503972428115850761105928906271104187626210861867654115295828125 = (404083036891560098558119297851991398156504892918038673587141210937409248 : Int) * 2020310572503972428115850761105928906271104187626210861867654115295828125 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G021082P06LogY ^ 2) * q11EdgeS002G021082P06LogH3)) = q11EdgeS002G021082P06LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G021082P06LogY ^ 2) 2 3 q11EdgeS002G021082P06LogH3 q11EdgeS002G021082P06LogH2 q11EdgeS002G021082P06LogH3_exact hBridge32
theorem q11EdgeS002G021082P06LogH1_exact : hsum (q11EdgeS002G021082P06LogY ^ 2) 1 5 = q11EdgeS002G021082P06LogH1 := by
  have hBridge1 : q11EdgeS002G021082P06LogY = N3.frac (-4641103623) (545114710265) := rfl
  have hInt2 : (545114710265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (545114710265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (297150047347294896370225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-4641103623 : Int) * (-4641103623 : Int) * (297150047347294896370225 : Int) = (21539842839423726129 : Int) * 545114710265 * 545114710265 := rfl
  have hBridge6 : (q11EdgeS002G021082P06LogY * q11EdgeS002G021082P06LogY) = N3.frac (21539842839423726129) (297150047347294896370225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G021082P06LogY ^ 2) = (q11EdgeS002G021082P06LogY * q11EdgeS002G021082P06LogY) := pow_two q11EdgeS002G021082P06LogY
  have hBridge8 : (q11EdgeS002G021082P06LogY ^ 2) = N3.frac (21539842839423726129) (297150047347294896370225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G021082P06LogH1 = N3.frac (600361493931122029407214666417667038152225686648431995698987774436498934269132453909009799101101) (1801006146827387596844298662466772814118337429836854346020738592450629892954782273223443902734375) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G021082P06LogH2 = N3.frac (404083036891560098558119297851991398156504892918038673587141210937409248) (2020310572503972428115850761105928906271104187626210861867654115295828125) := rfl
  have hInt19 : (297150047347294896370225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2020310572503972428115850761105928906271104187626210861867654115295828125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (600335382275795865614766220822257604706112476612284782006912864150209964318260757741147967578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (21539842839423726129 : Int) * (404083036891560098558119297851991398156504892918038673587141210937409248 : Int) * (600335382275795865614766220822257604706112476612284782006912864150209964318260757741147967578125 : Int) = (8703885108721264149481865136477815371070012049071230691636762096323316957232055953943840992 : Int) * 297150047347294896370225 * 2020310572503972428115850761105928906271104187626210861867654115295828125 := rfl
  have hBridge23 : ((q11EdgeS002G021082P06LogY ^ 2) * q11EdgeS002G021082P06LogH2) = N3.frac (8703885108721264149481865136477815371070012049071230691636762096323316957232055953943840992) (600335382275795865614766220822257604706112476612284782006912864150209964318260757741147967578125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (600335382275795865614766220822257604706112476612284782006912864150209964318260757741147967578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1801006146827387596844298662466772814118337429836854346020738592450629892954782273223443902734375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 600335382275795865614766220822257604706112476612284782006912864150209964318260757741147967578125 + (8703885108721264149481865136477815371070012049071230691636762096323316957232055953943840992 : Int) * 3) * (1801006146827387596844298662466772814118337429836854346020738592450629892954782273223443902734375 : Int) = (600361493931122029407214666417667038152225686648431995698987774436498934269132453909009799101101 : Int) * 3 * 600335382275795865614766220822257604706112476612284782006912864150209964318260757741147967578125 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G021082P06LogY ^ 2) * q11EdgeS002G021082P06LogH2)) = N3.frac (600361493931122029407214666417667038152225686648431995698987774436498934269132453909009799101101) (1801006146827387596844298662466772814118337429836854346020738592450629892954782273223443902734375) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1801006146827387596844298662466772814118337429836854346020738592450629892954782273223443902734375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1801006146827387596844298662466772814118337429836854346020738592450629892954782273223443902734375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (600361493931122029407214666417667038152225686648431995698987774436498934269132453909009799101101 : Int) * 1801006146827387596844298662466772814118337429836854346020738592450629892954782273223443902734375 = (600361493931122029407214666417667038152225686648431995698987774436498934269132453909009799101101 : Int) * 1801006146827387596844298662466772814118337429836854346020738592450629892954782273223443902734375 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G021082P06LogY ^ 2) * q11EdgeS002G021082P06LogH2)) = q11EdgeS002G021082P06LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G021082P06LogY ^ 2) 1 4 q11EdgeS002G021082P06LogH2 q11EdgeS002G021082P06LogH1 q11EdgeS002G021082P06LogH2_exact hBridge32
theorem q11EdgeS002G021082P06LogH0_exact : hsum (q11EdgeS002G021082P06LogY ^ 2) 0 6 = q11EdgeS002G021082P06LogH0 := by
  have hBridge1 : q11EdgeS002G021082P06LogY = N3.frac (-4641103623) (545114710265) := rfl
  have hInt2 : (545114710265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (545114710265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (297150047347294896370225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-4641103623 : Int) * (-4641103623 : Int) * (297150047347294896370225 : Int) = (21539842839423726129 : Int) * 545114710265 * 545114710265 := rfl
  have hBridge6 : (q11EdgeS002G021082P06LogY * q11EdgeS002G021082P06LogY) = N3.frac (21539842839423726129) (297150047347294896370225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G021082P06LogY ^ 2) = (q11EdgeS002G021082P06LogY * q11EdgeS002G021082P06LogY) := pow_two q11EdgeS002G021082P06LogY
  have hBridge8 : (q11EdgeS002G021082P06LogY ^ 2) = N3.frac (21539842839423726129) (297150047347294896370225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G021082P06LogH0 = N3.frac (178393997831584495474570797190838800857324591275698839657003970326291514426847596322868565522521464548798554018680117468) (178389687267509122804685401780312960956534557028165588582425279250396113811658120187123297200115587277247800046611328125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G021082P06LogH1 = N3.frac (600361493931122029407214666417667038152225686648431995698987774436498934269132453909009799101101) (1801006146827387596844298662466772814118337429836854346020738592450629892954782273223443902734375) := rfl
  have hInt19 : (297150047347294896370225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1801006146827387596844298662466772814118337429836854346020738592450629892954782273223443902734375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (178389687267509122804685401780312960956534557028165588582425279250396113811658120187123297200115587277247800046611328125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (21539842839423726129 : Int) * (600361493931122029407214666417667038152225686648431995698987774436498934269132453909009799101101 : Int) * (178389687267509122804685401780312960956534557028165588582425279250396113811658120187123297200115587277247800046611328125 : Int) = (4310564075372669885395410525839900790034247533251074578691075895400615189476135745268322405877271550753972068789343 : Int) * 297150047347294896370225 * 1801006146827387596844298662466772814118337429836854346020738592450629892954782273223443902734375 := rfl
  have hBridge23 : ((q11EdgeS002G021082P06LogY ^ 2) * q11EdgeS002G021082P06LogH1) = N3.frac (4310564075372669885395410525839900790034247533251074578691075895400615189476135745268322405877271550753972068789343) (178389687267509122804685401780312960956534557028165588582425279250396113811658120187123297200115587277247800046611328125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (178389687267509122804685401780312960956534557028165588582425279250396113811658120187123297200115587277247800046611328125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (178389687267509122804685401780312960956534557028165588582425279250396113811658120187123297200115587277247800046611328125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 178389687267509122804685401780312960956534557028165588582425279250396113811658120187123297200115587277247800046611328125 + (4310564075372669885395410525839900790034247533251074578691075895400615189476135745268322405877271550753972068789343 : Int) * 1) * (178389687267509122804685401780312960956534557028165588582425279250396113811658120187123297200115587277247800046611328125 : Int) = (178393997831584495474570797190838800857324591275698839657003970326291514426847596322868565522521464548798554018680117468 : Int) * 1 * 178389687267509122804685401780312960956534557028165588582425279250396113811658120187123297200115587277247800046611328125 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G021082P06LogY ^ 2) * q11EdgeS002G021082P06LogH1)) = N3.frac (178393997831584495474570797190838800857324591275698839657003970326291514426847596322868565522521464548798554018680117468) (178389687267509122804685401780312960956534557028165588582425279250396113811658120187123297200115587277247800046611328125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (178389687267509122804685401780312960956534557028165588582425279250396113811658120187123297200115587277247800046611328125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (178389687267509122804685401780312960956534557028165588582425279250396113811658120187123297200115587277247800046611328125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (178393997831584495474570797190838800857324591275698839657003970326291514426847596322868565522521464548798554018680117468 : Int) * 178389687267509122804685401780312960956534557028165588582425279250396113811658120187123297200115587277247800046611328125 = (178393997831584495474570797190838800857324591275698839657003970326291514426847596322868565522521464548798554018680117468 : Int) * 178389687267509122804685401780312960956534557028165588582425279250396113811658120187123297200115587277247800046611328125 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G021082P06LogY ^ 2) * q11EdgeS002G021082P06LogH1)) = q11EdgeS002G021082P06LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G021082P06LogY ^ 2) 0 5 q11EdgeS002G021082P06LogH1 q11EdgeS002G021082P06LogH0 q11EdgeS002G021082P06LogH1_exact hBridge32
theorem q11EdgeS002G021082P06LogP0_exact : (q11EdgeS002G021082P06LogY ^ 2) ^ (0 : Nat) = q11EdgeS002G021082P06LogP0 := by
  have hBridge1 : q11EdgeS002G021082P06LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G021082P06LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS002G021082P06LogP1_exact : (q11EdgeS002G021082P06LogY ^ 2) ^ (1 : Nat) = q11EdgeS002G021082P06LogP1 := by
  have hBridge1 : q11EdgeS002G021082P06LogP1 = N3.frac (21539842839423726129) (297150047347294896370225) := rfl
  have hBridge2 : q11EdgeS002G021082P06LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G021082P06LogY = N3.frac (-4641103623) (545114710265) := rfl
  have hInt4 : (545114710265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (545114710265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (297150047347294896370225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-4641103623 : Int) * (-4641103623 : Int) * (297150047347294896370225 : Int) = (21539842839423726129 : Int) * 545114710265 * 545114710265 := rfl
  have hBridge8 : (q11EdgeS002G021082P06LogY * q11EdgeS002G021082P06LogY) = N3.frac (21539842839423726129) (297150047347294896370225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G021082P06LogY ^ 2) = (q11EdgeS002G021082P06LogY * q11EdgeS002G021082P06LogY) := pow_two q11EdgeS002G021082P06LogY
  have hBridge10 : (q11EdgeS002G021082P06LogY ^ 2) = N3.frac (21539842839423726129) (297150047347294896370225) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (297150047347294896370225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (297150047347294896370225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (21539842839423726129 : Int) * (297150047347294896370225 : Int) = (21539842839423726129 : Int) * 1 * 297150047347294896370225 := rfl
  have hBridge15 : (q11EdgeS002G021082P06LogP0 * (q11EdgeS002G021082P06LogY ^ 2)) = N3.frac (21539842839423726129) (297150047347294896370225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (297150047347294896370225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (297150047347294896370225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (21539842839423726129 : Int) * 297150047347294896370225 = (21539842839423726129 : Int) * 297150047347294896370225 := rfl
  have hBridge19 : (q11EdgeS002G021082P06LogP0 * (q11EdgeS002G021082P06LogY ^ 2)) = q11EdgeS002G021082P06LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G021082P06LogY ^ 2) 0 q11EdgeS002G021082P06LogP0 q11EdgeS002G021082P06LogP1 q11EdgeS002G021082P06LogP0_exact hBridge19
theorem q11EdgeS002G021082P06LogP2_exact : (q11EdgeS002G021082P06LogY ^ 2) ^ (2 : Nat) = q11EdgeS002G021082P06LogP2 := by
  have hBridge1 : q11EdgeS002G021082P06LogP2 = N3.frac (463964829547073568372055224294397324641) (88298150638499598679158721345955321880266550625) := rfl
  have hBridge2 : q11EdgeS002G021082P06LogP1 = N3.frac (21539842839423726129) (297150047347294896370225) := rfl
  have hBridge3 : q11EdgeS002G021082P06LogY = N3.frac (-4641103623) (545114710265) := rfl
  have hInt4 : (545114710265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (545114710265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (297150047347294896370225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-4641103623 : Int) * (-4641103623 : Int) * (297150047347294896370225 : Int) = (21539842839423726129 : Int) * 545114710265 * 545114710265 := rfl
  have hBridge8 : (q11EdgeS002G021082P06LogY * q11EdgeS002G021082P06LogY) = N3.frac (21539842839423726129) (297150047347294896370225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G021082P06LogY ^ 2) = (q11EdgeS002G021082P06LogY * q11EdgeS002G021082P06LogY) := pow_two q11EdgeS002G021082P06LogY
  have hBridge10 : (q11EdgeS002G021082P06LogY ^ 2) = N3.frac (21539842839423726129) (297150047347294896370225) := hBridge9.trans hBridge8
  have hInt11 : (297150047347294896370225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (297150047347294896370225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (88298150638499598679158721345955321880266550625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (21539842839423726129 : Int) * (21539842839423726129 : Int) * (88298150638499598679158721345955321880266550625 : Int) = (463964829547073568372055224294397324641 : Int) * 297150047347294896370225 * 297150047347294896370225 := rfl
  have hBridge15 : (q11EdgeS002G021082P06LogP1 * (q11EdgeS002G021082P06LogY ^ 2)) = N3.frac (463964829547073568372055224294397324641) (88298150638499598679158721345955321880266550625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (88298150638499598679158721345955321880266550625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (88298150638499598679158721345955321880266550625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (463964829547073568372055224294397324641 : Int) * 88298150638499598679158721345955321880266550625 = (463964829547073568372055224294397324641 : Int) * 88298150638499598679158721345955321880266550625 := rfl
  have hBridge19 : (q11EdgeS002G021082P06LogP1 * (q11EdgeS002G021082P06LogY ^ 2)) = q11EdgeS002G021082P06LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G021082P06LogY ^ 2) 1 q11EdgeS002G021082P06LogP1 q11EdgeS002G021082P06LogP2 q11EdgeS002G021082P06LogP1_exact hBridge19
theorem q11EdgeS002G021082P06LogP3_exact : (q11EdgeS002G021082P06LogY ^ 2) ^ (3 : Nat) = q11EdgeS002G021082P06LogP3 := by
  have hBridge1 : q11EdgeS002G021082P06LogP3 = N3.frac (9993729511463982236321116917134720832953693830557087244689) (26237799642908732832673386507869206574949405034106634569709793705140625) := rfl
  have hBridge2 : q11EdgeS002G021082P06LogP2 = N3.frac (463964829547073568372055224294397324641) (88298150638499598679158721345955321880266550625) := rfl
  have hBridge3 : q11EdgeS002G021082P06LogY = N3.frac (-4641103623) (545114710265) := rfl
  have hInt4 : (545114710265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (545114710265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (297150047347294896370225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-4641103623 : Int) * (-4641103623 : Int) * (297150047347294896370225 : Int) = (21539842839423726129 : Int) * 545114710265 * 545114710265 := rfl
  have hBridge8 : (q11EdgeS002G021082P06LogY * q11EdgeS002G021082P06LogY) = N3.frac (21539842839423726129) (297150047347294896370225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G021082P06LogY ^ 2) = (q11EdgeS002G021082P06LogY * q11EdgeS002G021082P06LogY) := pow_two q11EdgeS002G021082P06LogY
  have hBridge10 : (q11EdgeS002G021082P06LogY ^ 2) = N3.frac (21539842839423726129) (297150047347294896370225) := hBridge9.trans hBridge8
  have hInt11 : (88298150638499598679158721345955321880266550625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (297150047347294896370225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (26237799642908732832673386507869206574949405034106634569709793705140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (463964829547073568372055224294397324641 : Int) * (21539842839423726129 : Int) * (26237799642908732832673386507869206574949405034106634569709793705140625 : Int) = (9993729511463982236321116917134720832953693830557087244689 : Int) * 88298150638499598679158721345955321880266550625 * 297150047347294896370225 := rfl
  have hBridge15 : (q11EdgeS002G021082P06LogP2 * (q11EdgeS002G021082P06LogY ^ 2)) = N3.frac (9993729511463982236321116917134720832953693830557087244689) (26237799642908732832673386507869206574949405034106634569709793705140625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (26237799642908732832673386507869206574949405034106634569709793705140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (26237799642908732832673386507869206574949405034106634569709793705140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (9993729511463982236321116917134720832953693830557087244689 : Int) * 26237799642908732832673386507869206574949405034106634569709793705140625 = (9993729511463982236321116917134720832953693830557087244689 : Int) * 26237799642908732832673386507869206574949405034106634569709793705140625 := rfl
  have hBridge19 : (q11EdgeS002G021082P06LogP2 * (q11EdgeS002G021082P06LogY ^ 2)) = q11EdgeS002G021082P06LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G021082P06LogY ^ 2) 2 q11EdgeS002G021082P06LogP2 q11EdgeS002G021082P06LogP3 q11EdgeS002G021082P06LogP2_exact hBridge19
theorem q11EdgeS002G021082P06LogP4_exact : (q11EdgeS002G021082P06LogY ^ 2) ^ (4 : Nat) = q11EdgeS002G021082P06LogP4 := by
  have hBridge1 : q11EdgeS002G021082P06LogP4 = N3.frac (215263363056645030499610310247947183004215646304766679391285733923778345778881) (7796563406179167085906054815873475385793668527432269896193673560392337198938451399235687890625) := rfl
  have hBridge2 : q11EdgeS002G021082P06LogP3 = N3.frac (9993729511463982236321116917134720832953693830557087244689) (26237799642908732832673386507869206574949405034106634569709793705140625) := rfl
  have hBridge3 : q11EdgeS002G021082P06LogY = N3.frac (-4641103623) (545114710265) := rfl
  have hInt4 : (545114710265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (545114710265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (297150047347294896370225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-4641103623 : Int) * (-4641103623 : Int) * (297150047347294896370225 : Int) = (21539842839423726129 : Int) * 545114710265 * 545114710265 := rfl
  have hBridge8 : (q11EdgeS002G021082P06LogY * q11EdgeS002G021082P06LogY) = N3.frac (21539842839423726129) (297150047347294896370225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G021082P06LogY ^ 2) = (q11EdgeS002G021082P06LogY * q11EdgeS002G021082P06LogY) := pow_two q11EdgeS002G021082P06LogY
  have hBridge10 : (q11EdgeS002G021082P06LogY ^ 2) = N3.frac (21539842839423726129) (297150047347294896370225) := hBridge9.trans hBridge8
  have hInt11 : (26237799642908732832673386507869206574949405034106634569709793705140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (297150047347294896370225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (7796563406179167085906054815873475385793668527432269896193673560392337198938451399235687890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9993729511463982236321116917134720832953693830557087244689 : Int) * (21539842839423726129 : Int) * (7796563406179167085906054815873475385793668527432269896193673560392337198938451399235687890625 : Int) = (215263363056645030499610310247947183004215646304766679391285733923778345778881 : Int) * 26237799642908732832673386507869206574949405034106634569709793705140625 * 297150047347294896370225 := rfl
  have hBridge15 : (q11EdgeS002G021082P06LogP3 * (q11EdgeS002G021082P06LogY ^ 2)) = N3.frac (215263363056645030499610310247947183004215646304766679391285733923778345778881) (7796563406179167085906054815873475385793668527432269896193673560392337198938451399235687890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (7796563406179167085906054815873475385793668527432269896193673560392337198938451399235687890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (7796563406179167085906054815873475385793668527432269896193673560392337198938451399235687890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (215263363056645030499610310247947183004215646304766679391285733923778345778881 : Int) * 7796563406179167085906054815873475385793668527432269896193673560392337198938451399235687890625 = (215263363056645030499610310247947183004215646304766679391285733923778345778881 : Int) * 7796563406179167085906054815873475385793668527432269896193673560392337198938451399235687890625 := rfl
  have hBridge19 : (q11EdgeS002G021082P06LogP3 * (q11EdgeS002G021082P06LogY ^ 2)) = q11EdgeS002G021082P06LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G021082P06LogY ^ 2) 3 q11EdgeS002G021082P06LogP3 q11EdgeS002G021082P06LogP4 q11EdgeS002G021082P06LogP3_exact hBridge19
theorem q11EdgeS002G021082P06LogP5_exact : (q11EdgeS002G021082P06LogY ^ 2) ^ (5 : Nat) = q11EdgeS002G021082P06LogP5 := by
  have hBridge1 : q11EdgeS002G021082P06LogP5 = N3.frac (4636739009325945323115481539985500257053428585920316257142146834167609953516942364794067736081649) (2316749185292326270190719503640428064370578662703449202369159470784365114437118443988614249352150484120101299306640625) := rfl
  have hBridge2 : q11EdgeS002G021082P06LogP4 = N3.frac (215263363056645030499610310247947183004215646304766679391285733923778345778881) (7796563406179167085906054815873475385793668527432269896193673560392337198938451399235687890625) := rfl
  have hBridge3 : q11EdgeS002G021082P06LogY = N3.frac (-4641103623) (545114710265) := rfl
  have hInt4 : (545114710265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (545114710265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (297150047347294896370225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-4641103623 : Int) * (-4641103623 : Int) * (297150047347294896370225 : Int) = (21539842839423726129 : Int) * 545114710265 * 545114710265 := rfl
  have hBridge8 : (q11EdgeS002G021082P06LogY * q11EdgeS002G021082P06LogY) = N3.frac (21539842839423726129) (297150047347294896370225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G021082P06LogY ^ 2) = (q11EdgeS002G021082P06LogY * q11EdgeS002G021082P06LogY) := pow_two q11EdgeS002G021082P06LogY
  have hBridge10 : (q11EdgeS002G021082P06LogY ^ 2) = N3.frac (21539842839423726129) (297150047347294896370225) := hBridge9.trans hBridge8
  have hInt11 : (7796563406179167085906054815873475385793668527432269896193673560392337198938451399235687890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (297150047347294896370225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2316749185292326270190719503640428064370578662703449202369159470784365114437118443988614249352150484120101299306640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (215263363056645030499610310247947183004215646304766679391285733923778345778881 : Int) * (21539842839423726129 : Int) * (2316749185292326270190719503640428064370578662703449202369159470784365114437118443988614249352150484120101299306640625 : Int) = (4636739009325945323115481539985500257053428585920316257142146834167609953516942364794067736081649 : Int) * 7796563406179167085906054815873475385793668527432269896193673560392337198938451399235687890625 * 297150047347294896370225 := rfl
  have hBridge15 : (q11EdgeS002G021082P06LogP4 * (q11EdgeS002G021082P06LogY ^ 2)) = N3.frac (4636739009325945323115481539985500257053428585920316257142146834167609953516942364794067736081649) (2316749185292326270190719503640428064370578662703449202369159470784365114437118443988614249352150484120101299306640625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2316749185292326270190719503640428064370578662703449202369159470784365114437118443988614249352150484120101299306640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2316749185292326270190719503640428064370578662703449202369159470784365114437118443988614249352150484120101299306640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (4636739009325945323115481539985500257053428585920316257142146834167609953516942364794067736081649 : Int) * 2316749185292326270190719503640428064370578662703449202369159470784365114437118443988614249352150484120101299306640625 = (4636739009325945323115481539985500257053428585920316257142146834167609953516942364794067736081649 : Int) * 2316749185292326270190719503640428064370578662703449202369159470784365114437118443988614249352150484120101299306640625 := rfl
  have hBridge19 : (q11EdgeS002G021082P06LogP4 * (q11EdgeS002G021082P06LogY ^ 2)) = q11EdgeS002G021082P06LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G021082P06LogY ^ 2) 4 q11EdgeS002G021082P06LogP4 q11EdgeS002G021082P06LogP5 q11EdgeS002G021082P06LogP4_exact hBridge19
theorem q11EdgeS002G021082P06LogP6_exact : (q11EdgeS002G021082P06LogY ^ 2) ^ (6 : Nat) = q11EdgeS002G021082P06LogP6 := by
  have hBridge1 : q11EdgeS002G021082P06LogP6 = N3.frac (99874629548306125056619523930122747088633967706883374596908513601126324263798480164270829558869545335935181758706721) (688422130101421628148408648199375193991169689285865979801119203071533893580743310091392314697051022745918734958969474366388506504551025390625) := rfl
  have hBridge2 : q11EdgeS002G021082P06LogP5 = N3.frac (4636739009325945323115481539985500257053428585920316257142146834167609953516942364794067736081649) (2316749185292326270190719503640428064370578662703449202369159470784365114437118443988614249352150484120101299306640625) := rfl
  have hBridge3 : q11EdgeS002G021082P06LogY = N3.frac (-4641103623) (545114710265) := rfl
  have hInt4 : (545114710265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (545114710265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (297150047347294896370225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-4641103623 : Int) * (-4641103623 : Int) * (297150047347294896370225 : Int) = (21539842839423726129 : Int) * 545114710265 * 545114710265 := rfl
  have hBridge8 : (q11EdgeS002G021082P06LogY * q11EdgeS002G021082P06LogY) = N3.frac (21539842839423726129) (297150047347294896370225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G021082P06LogY ^ 2) = (q11EdgeS002G021082P06LogY * q11EdgeS002G021082P06LogY) := pow_two q11EdgeS002G021082P06LogY
  have hBridge10 : (q11EdgeS002G021082P06LogY ^ 2) = N3.frac (21539842839423726129) (297150047347294896370225) := hBridge9.trans hBridge8
  have hInt11 : (2316749185292326270190719503640428064370578662703449202369159470784365114437118443988614249352150484120101299306640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (297150047347294896370225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (688422130101421628148408648199375193991169689285865979801119203071533893580743310091392314697051022745918734958969474366388506504551025390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (4636739009325945323115481539985500257053428585920316257142146834167609953516942364794067736081649 : Int) * (21539842839423726129 : Int) * (688422130101421628148408648199375193991169689285865979801119203071533893580743310091392314697051022745918734958969474366388506504551025390625 : Int) = (99874629548306125056619523930122747088633967706883374596908513601126324263798480164270829558869545335935181758706721 : Int) * 2316749185292326270190719503640428064370578662703449202369159470784365114437118443988614249352150484120101299306640625 * 297150047347294896370225 := rfl
  have hBridge15 : (q11EdgeS002G021082P06LogP5 * (q11EdgeS002G021082P06LogY ^ 2)) = N3.frac (99874629548306125056619523930122747088633967706883374596908513601126324263798480164270829558869545335935181758706721) (688422130101421628148408648199375193991169689285865979801119203071533893580743310091392314697051022745918734958969474366388506504551025390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (688422130101421628148408648199375193991169689285865979801119203071533893580743310091392314697051022745918734958969474366388506504551025390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (688422130101421628148408648199375193991169689285865979801119203071533893580743310091392314697051022745918734958969474366388506504551025390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (99874629548306125056619523930122747088633967706883374596908513601126324263798480164270829558869545335935181758706721 : Int) * 688422130101421628148408648199375193991169689285865979801119203071533893580743310091392314697051022745918734958969474366388506504551025390625 = (99874629548306125056619523930122747088633967706883374596908513601126324263798480164270829558869545335935181758706721 : Int) * 688422130101421628148408648199375193991169689285865979801119203071533893580743310091392314697051022745918734958969474366388506504551025390625 := rfl
  have hBridge19 : (q11EdgeS002G021082P06LogP5 * (q11EdgeS002G021082P06LogY ^ 2)) = q11EdgeS002G021082P06LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G021082P06LogY ^ 2) 5 q11EdgeS002G021082P06LogP5 q11EdgeS002G021082P06LogP6 q11EdgeS002G021082P06LogP5_exact hBridge19
def q11EdgeS002G021082P06LogPositive : QI := ⟨((371700230283 : Rat) / 549755813888), ((92925057571 : Rat) / 137438953472)⟩
theorem q11EdgeS002G021082P06LogPositive_exact : logPos q11EdgeS002G021082P06LogArgument q11EdgeS002G021082P06LogK = q11EdgeS002G021082P06LogPositive := by
  refine q11LogPos082_exact q11EdgeS002G021082P06LogArgument q11EdgeS002G021082P06LogK q11EdgeS002G021082P06LogDown q11EdgeS002G021082P06LogUp q11EdgeS002G021082P06LogY q11EdgeS002G021082P06LogH0 q11EdgeS002G021082P06LogP6 q11EdgeS002G021082P06LogPositive
    q11EdgeS002G021082P06LogDown_exact q11EdgeS002G021082P06LogUp_exact q11EdgeS002G021082P06LogY_exact q11EdgeS002G021082P06LogH0_exact q11EdgeS002G021082P06LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G021082P06LogDown = N3.frac (270236803321) (274877906944) := rfl
  have hBridge5 : q11EdgeS002G021082P06LogUp = N3.frac (1080947213285) (1099511627776) := rfl
  have hBridge6 : q11EdgeS002G021082P06LogY = N3.frac (-4641103623) (545114710265) := rfl
  have hBridge7 : q11EdgeS002G021082P06LogH0 = N3.frac (178393997831584495474570797190838800857324591275698839657003970326291514426847596322868565522521464548798554018680117468) (178389687267509122804685401780312960956534557028165588582425279250396113811658120187123297200115587277247800046611328125) := rfl
  have hBridge8 : q11EdgeS002G021082P06LogP6 = N3.frac (99874629548306125056619523930122747088633967706883374596908513601126324263798480164270829558869545335935181758706721) (688422130101421628148408648199375193991169689285865979801119203071533893580743310091392314697051022745918734958969474366388506504551025390625) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt11 : (0 : Int) * 274877906944 < (270236803321 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 270236803320 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS002G021082P06LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (545114710265 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 545114710264 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-4641103623 : Int) * 1 < (0 : Int) * 545114710265 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4641103622 rfl
  have hBridge16 : q11EdgeS002G021082P06LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS002G021082P06LogY) = N3.frac (4641103623) (545114710265) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-4641103623) (545114710265))
  have hInt18 : (545114710265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (178389687267509122804685401780312960956534557028165588582425279250396113811658120187123297200115587277247800046611328125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (97242842689092195025920386975950414892845592312868604264551948169591393966923980965038263737072494083147254749017187625926220703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-4641103623 : Int) * (178393997831584495474570797190838800857324591275698839657003970326291514426847596322868565522521464548798554018680117468 : Int) * (97242842689092195025920386975950414892845592312868604264551948169591393966923980965038263737072494083147254749017187625926220703125 : Int) = (-827945029657620945777657631212400181067904666656640076589017204006736039760599147762906777199387257212695029353257502858800386564 : Int) * 545114710265 * 178389687267509122804685401780312960956534557028165588582425279250396113811658120187123297200115587277247800046611328125 := rfl
  have hBridge22 : (q11EdgeS002G021082P06LogY * q11EdgeS002G021082P06LogH0) = N3.frac (-827945029657620945777657631212400181067904666656640076589017204006736039760599147762906777199387257212695029353257502858800386564) (97242842689092195025920386975950414892845592312868604264551948169591393966923980965038263737072494083147254749017187625926220703125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (97242842689092195025920386975950414892845592312868604264551948169591393966923980965038263737072494083147254749017187625926220703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (97242842689092195025920386975950414892845592312868604264551948169591393966923980965038263737072494083147254749017187625926220703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-827945029657620945777657631212400181067904666656640076589017204006736039760599147762906777199387257212695029353257502858800386564 : Int) * (97242842689092195025920386975950414892845592312868604264551948169591393966923980965038263737072494083147254749017187625926220703125 : Int) = (-1655890059315241891555315262424800362135809333313280153178034408013472079521198295525813554398774514425390058706515005717600773128 : Int) * 1 * 97242842689092195025920386975950414892845592312868604264551948169591393966923980965038263737072494083147254749017187625926220703125 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS002G021082P06LogY * q11EdgeS002G021082P06LogH0)) = N3.frac (-1655890059315241891555315262424800362135809333313280153178034408013472079521198295525813554398774514425390058706515005717600773128) (97242842689092195025920386975950414892845592312868604264551948169591393966923980965038263737072494083147254749017187625926220703125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (545114710265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (688422130101421628148408648199375193991169689285865979801119203071533893580743310091392314697051022745918734958969474366388506504551025390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (375269029990250585892724348684022722826524634143514908338907436705066896468394232863806372296530669514063415918393971682213215177654400109719205322265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (4641103623 : Int) * (99874629548306125056619523930122747088633967706883374596908513601126324263798480164270829558869545335935181758706721 : Int) * (375269029990250585892724348684022722826524634143514908338907436705066896468394232863806372296530669514063415918393971682213215177654400109719205322265625 : Int) = (463528505042426410513367952644627880347771809645281431880178267073732160421387934032290982218884938642971524153497274627550183 : Int) * 545114710265 * 688422130101421628148408648199375193991169689285865979801119203071533893580743310091392314697051022745918734958969474366388506504551025390625 := rfl
  have hBridge32 : ((-q11EdgeS002G021082P06LogY) * q11EdgeS002G021082P06LogP6) = N3.frac (463528505042426410513367952644627880347771809645281431880178267073732160421387934032290982218884938642971524153497274627550183) (375269029990250585892724348684022722826524634143514908338907436705066896468394232863806372296530669514063415918393971682213215177654400109719205322265625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (545114710265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (545114710265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (297150047347294896370225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-4641103623 : Int) * (-4641103623 : Int) * (297150047347294896370225 : Int) = (21539842839423726129 : Int) * 545114710265 * 545114710265 := rfl
  have hBridge37 : (q11EdgeS002G021082P06LogY * q11EdgeS002G021082P06LogY) = N3.frac (21539842839423726129) (297150047347294896370225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS002G021082P06LogY ^ 2) = (q11EdgeS002G021082P06LogY * q11EdgeS002G021082P06LogY) := pow_two q11EdgeS002G021082P06LogY
  have hBridge39 : (q11EdgeS002G021082P06LogY ^ 2) = N3.frac (21539842839423726129) (297150047347294896370225) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (297150047347294896370225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (297150047347294896370225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 297150047347294896370225 - (21539842839423726129 : Int) * 1) * (297150047347294896370225 : Int) = (297128507504455472644096 : Int) * 1 * 297150047347294896370225 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS002G021082P06LogY ^ 2)) = N3.frac (297128507504455472644096) (297150047347294896370225) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (375269029990250585892724348684022722826524634143514908338907436705066896468394232863806372296530669514063415918393971682213215177654400109719205322265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (297150047347294896370225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (375241827450656016407610771182034275025100163486770602551040668158146183171851222670155405148387688219409767346088798253621474862911260616294400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (297128507504455472644096 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (463528505042426410513367952644627880347771809645281431880178267073732160421387934032290982218884938642971524153497274627550183 : Int) * 297150047347294896370225 * (375241827450656016407610771182034275025100163486770602551040668158146183171851222670155405148387688219409767346088798253621474862911260616294400000000000 : Int) = (463528505042426410513367952644627880347771809645281431880178267073732160421387934032290982218884938642971524153497274627550183 : Int) * 375269029990250585892724348684022722826524634143514908338907436705066896468394232863806372296530669514063415918393971682213215177654400109719205322265625 * (297128507504455472644096 : Int) := rfl
  have hBridge50 : (((-q11EdgeS002G021082P06LogY) * q11EdgeS002G021082P06LogP6) / ((1 : Rat) - (q11EdgeS002G021082P06LogY ^ 2))) = N3.frac (463528505042426410513367952644627880347771809645281431880178267073732160421387934032290982218884938642971524153497274627550183) (375241827450656016407610771182034275025100163486770602551040668158146183171851222670155405148387688219409767346088798253621474862911260616294400000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (375241827450656016407610771182034275025100163486770602551040668158146183171851222670155405148387688219409767346088798253621474862911260616294400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (187620913725328008203805385591017137512550081743385301275520334079073091585925611335077702574193844109704883673044399126810737431455630308147200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (463528505042426410513367952644627880347771809645281431880178267073732160421387934032290982218884938642971524153497274627550183 : Int) * (187620913725328008203805385591017137512550081743385301275520334079073091585925611335077702574193844109704883673044399126810737431455630308147200000000000 : Int) = (463528505042426410513367952644627880347771809645281431880178267073732160421387934032290982218884938642971524153497274627550183 : Int) * 1 * 375241827450656016407610771182034275025100163486770602551040668158146183171851222670155405148387688219409767346088798253621474862911260616294400000000000 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS002G021082P06LogY) * q11EdgeS002G021082P06LogP6) / ((1 : Rat) - (q11EdgeS002G021082P06LogY ^ 2)))) = N3.frac (463528505042426410513367952644627880347771809645281431880178267073732160421387934032290982218884938642971524153497274627550183) (187620913725328008203805385591017137512550081743385301275520334079073091585925611335077702574193844109704883673044399126810737431455630308147200000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge61 : (q11EdgeS002G021082P06LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS002G021082P06LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge62 : (q11EdgeS002G021082P06LogK : Rat) = N3.frac (1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS002G021082P06LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((1080947213285 : Int) * 274877906944 - (270236803321 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge71 : (q11EdgeS002G021082P06LogUp - q11EdgeS002G021082P06LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1080947213284 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (270236803321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 274877906944 * (1080947213284 : Int) = (1 : Int) * 1099511627776 * (270236803321 : Int) := rfl
  have hBridge77 : ((q11EdgeS002G021082P06LogUp - q11EdgeS002G021082P06LogDown) / q11EdgeS002G021082P06LogDown) = N3.frac (1) (1080947213284) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (97242842689092195025920386975950414892845592312868604264551948169591393966923980965038263737072494083147254749017187625926220703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (187620913725328008203805385591017137512550081743385301275520334079073091585925611335077702574193844109704883673044399126810737431455630308147200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (2889362071370051326338602938101663917693271258848133639643013144817725610423254414560196619642585199289455208564883746552885356444416706745466880000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-1655890059315241891555315262424800362135809333313280153178034408013472079521198295525813554398774514425390058706515005717600773128 : Int) * 187620913725328008203805385591017137512550081743385301275520334079073091585925611335077702574193844109704883673044399126810737431455630308147200000000000 - (463528505042426410513367952644627880347771809645281431880178267073732160421387934032290982218884938642971524153497274627550183 : Int) * 97242842689092195025920386975950414892845592312868604264551948169591393966923980965038263737072494083147254749017187625926220703125) * (2889362071370051326338602938101663917693271258848133639643013144817725610423254414560196619642585199289455208564883746552885356444416706745466880000000000 : Int) = (-49201214191580206810021731206540332410665844795645984184799655429393862111569532424551582343997936111783383303898443702248650429616956537311423662738047 : Int) * 97242842689092195025920386975950414892845592312868604264551948169591393966923980965038263737072494083147254749017187625926220703125 * 187620913725328008203805385591017137512550081743385301275520334079073091585925611335077702574193844109704883673044399126810737431455630308147200000000000 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS002G021082P06LogY * q11EdgeS002G021082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS002G021082P06LogY) * q11EdgeS002G021082P06LogP6) / ((1 : Rat) - (q11EdgeS002G021082P06LogY ^ 2))))) = N3.frac (-49201214191580206810021731206540332410665844795645984184799655429393862111569532424551582343997936111783383303898443702248650429616956537311423662738047) (2889362071370051326338602938101663917693271258848133639643013144817725610423254414560196619642585199289455208564883746552885356444416706745466880000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS002G021082P06LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (2889362071370051326338602938101663917693271258848133639643013144817725610423254414560196619642585199289455208564883746552885356444416706745466880000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (141082132391115787418877096586995308481116760685944025373194001211803008321447969460947100568485605434055430105707214187152605295137534509056000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-49201214191580206810021731206540332410665844795645984184799655429393862111569532424551582343997936111783383303898443702248650429616956537311423662738047 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 2889362071370051326338602938101663917693271258848133639643013144817725610423254414560196619642585199289455208564883746552885356444416706745466880000000000) * (141082132391115787418877096586995308481116760685944025373194001211803008321447969460947100568485605434055430105707214187152605295137534509056000000000000000000000 : Int) = (95388279257588591092182033569930802213526305383070854117750117307950079666223020920168654213858060978689713262455135622751203771353267019364900869791745907408477 : Int) * 2889362071370051326338602938101663917693271258848133639643013144817725610423254414560196619642585199289455208564883746552885356444416706745466880000000000 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS002G021082P06LogY * q11EdgeS002G021082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS002G021082P06LogY) * q11EdgeS002G021082P06LogP6) / ((1 : Rat) - (q11EdgeS002G021082P06LogY ^ 2))))) + ((q11EdgeS002G021082P06LogK : Rat) * L2.lo)) = N3.frac (95388279257588591092182033569930802213526305383070854117750117307950079666223020920168654213858060978689713262455135622751203771353267019364900869791745907408477) (141082132391115787418877096586995308481116760685944025373194001211803008321447969460947100568485605434055430105707214187152605295137534509056000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (97242842689092195025920386975950414892845592312868604264551948169591393966923980965038263737072494083147254749017187625926220703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (187620913725328008203805385591017137512550081743385301275520334079073091585925611335077702574193844109704883673044399126810737431455630308147200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (14446810356850256631693014690508319588466356294240668198215065724088628052116272072800983098212925996447276042824418732764426782222083533727334400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-1655890059315241891555315262424800362135809333313280153178034408013472079521198295525813554398774514425390058706515005717600773128 : Int) * 187620913725328008203805385591017137512550081743385301275520334079073091585925611335077702574193844109704883673044399126810737431455630308147200000000000 + (463528505042426410513367952644627880347771809645281431880178267073732160421387934032290982218884938642971524153497274627550183 : Int) * 97242842689092195025920386975950414892845592312868604264551948169591393966923980965038263737072494083147254749017187625926220703125) * (14446810356850256631693014690508319588466356294240668198215065724088628052116272072800983098212925996447276042824418732764426782222083533727334400000000000 : Int) = (-246006070957901034050108584649311885519662004919565213651304703590110625184507152575304782365236975665175075546680956802962701130470063047976825670962053 : Int) * 97242842689092195025920386975950414892845592312868604264551948169591393966923980965038263737072494083147254749017187625926220703125 * 187620913725328008203805385591017137512550081743385301275520334079073091585925611335077702574193844109704883673044399126810737431455630308147200000000000 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS002G021082P06LogY * q11EdgeS002G021082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS002G021082P06LogY) * q11EdgeS002G021082P06LogP6) / ((1 : Rat) - (q11EdgeS002G021082P06LogY ^ 2))))) = N3.frac (-246006070957901034050108584649311885519662004919565213651304703590110625184507152575304782365236975665175075546680956802962701130470063047976825670962053) (14446810356850256631693014690508319588466356294240668198215065724088628052116272072800983098212925996447276042824418732764426782222083533727334400000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (14446810356850256631693014690508319588466356294240668198215065724088628052116272072800983098212925996447276042824418732764426782222083533727334400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1080947213284 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (14446810356850256631693014690508319588466356294240668198215065724088628052116272072800983098212925996447276042824418732764426782222083533727334400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-246006070957901034050108584649311885519662004919565213651304703590110625184507152575304782365236975665175075546680956802962701130470063047976825670962053 : Int) * 1080947213284 + (1 : Int) * 14446810356850256631693014690508319588466356294240668198215065724088628052116272072800983098212925996447276042824418732764426782222083533727334400000000000) * (14446810356850256631693014690508319588466356294240668198215065724088628052116272072800983098212925996447276042824418732764426782222083533727334400000000000 : Int) = (-246006070944536079518277427095226063620098121064128312423736074621745289201099725414633095838422068076715904190896285958187996842622095059855225670962053 : Int) * 14446810356850256631693014690508319588466356294240668198215065724088628052116272072800983098212925996447276042824418732764426782222083533727334400000000000 * 1080947213284 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS002G021082P06LogY * q11EdgeS002G021082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS002G021082P06LogY) * q11EdgeS002G021082P06LogP6) / ((1 : Rat) - (q11EdgeS002G021082P06LogY ^ 2))))) + ((q11EdgeS002G021082P06LogUp - q11EdgeS002G021082P06LogDown) / q11EdgeS002G021082P06LogDown)) = N3.frac (-246006070944536079518277427095226063620098121064128312423736074621745289201099725414633095838422068076715904190896285958187996842622095059855225670962053) (14446810356850256631693014690508319588466356294240668198215065724088628052116272072800983098212925996447276042824418732764426782222083533727334400000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS002G021082P06LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (14446810356850256631693014690508319588466356294240668198215065724088628052116272072800983098212925996447276042824418732764426782222083533727334400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (141082132391115787418877096586995308481116760685944025373194001211803008321447969460947100568485605434055430105707214187152605295137534509056000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-246006070944536079518277427095226063620098121064128312423736074621745289201099725414633095838422068076715904190896285958187996842622095059855225670962053 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 14446810356850256631693014690508319588466356294240668198215065724088628052116272072800983098212925996447276042824418732764426782222083533727334400000000000) * (141082132391115787418877096586995308481116760685944025373194001211803008321447969460947100568485605434055430105707214187152605295137534509056000000000000000000000 : Int) = (95388279257719108226423030047414453141894704969053372946741607140171414525158206490795738627272942663797154624045065882023689429051383292406564145426025844261283 : Int) * 14446810356850256631693014690508319588466356294240668198215065724088628052116272072800983098212925996447276042824418732764426782222083533727334400000000000 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS002G021082P06LogY * q11EdgeS002G021082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS002G021082P06LogY) * q11EdgeS002G021082P06LogP6) / ((1 : Rat) - (q11EdgeS002G021082P06LogY ^ 2))))) + ((q11EdgeS002G021082P06LogUp - q11EdgeS002G021082P06LogDown) / q11EdgeS002G021082P06LogDown)) + ((q11EdgeS002G021082P06LogK : Rat) * L2.hi)) = N3.frac (95388279257719108226423030047414453141894704969053372946741607140171414525158206490795738627272942663797154624045065882023689429051383292406564145426025844261283) (141082132391115787418877096586995308481116760685944025373194001211803008321447969460947100568485605434055430105707214187152605295137534509056000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (141082132391115787418877096586995308481116760685944025373194001211803008321447969460947100568485605434055430105707214187152605295137534509056000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (743400460566 : Int) * 141082132391115787418877096586995308481116760685944025373194001211803008321447969460947100568485605434055430105707214187152605295137534509056000000000000000000000 ≤ (95388279257588591092182033569930802213526305383070854117750117307950079666223020920168654213858060978689713262455135622751203771353267019364900869791745907408477 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 74025378464539432855313658532366148782715499621653324756424658129001424505161029955838738880035195072776582863963421572047224451528771179904768783680724011057152 rfl
  have hInt115 : (95388279257588591092182033569930802213526305383070854117750117307950079666223020920168654213858060978689713262455135622751203771353267019364900869791745907408477 : Int) * 1099511627776 < ((743400460566 : Int)+1) * 141082132391115787418877096586995308481116760685944025373194001211803008321447969460947100568485605434055430105707214187152605295137534509056000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 67056753926576354563563438054629159698401261064290700616769343082801583816286939505108361688450410361278847241743792615105380843608763329151231216319275988942847 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS002G021082P06LogY * q11EdgeS002G021082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS002G021082P06LogY) * q11EdgeS002G021082P06LogP6) / ((1 : Rat) - (q11EdgeS002G021082P06LogY ^ 2))))) + ((q11EdgeS002G021082P06LogK : Rat) * L2.lo))) = N3.frac (743400460566) 1099511627776 := root129_rdn_cert (743400460566 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (141082132391115787418877096586995308481116760685944025373194001211803008321447969460947100568485605434055430105707214187152605295137534509056000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((743400460568 : Int)-1) * 141082132391115787418877096586995308481116760685944025373194001211803008321447969460947100568485605434055430105707214187152605295137534509056000000000000000000000 < (95388279257719108226423030047414453141894704969053372946741607140171414525158206490795738627272942663797154624045065882023689429051383292406564145426025844261283 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 76448352795400388666767726623083444885242488880711665260263681580595641024526056961646330726482298570935175541264630410164387737344891529976061018367939584196607 rfl
  have hInt119 : (95388279257719108226423030047414453141894704969053372946741607140171414525158206490795738627272942663797154624045065882023689429051383292406564145426025844261283 : Int) * 1099511627776 ≤ (743400460568 : Int) * 141082132391115787418877096586995308481116760685944025373194001211803008321447969460947100568485605434055430105707214187152605295137534509056000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 64633779595715398752109369963911863595874271805232360112930319631207367296921912499300769842003306863120254564442583776988217557792642979079938981632060415803392 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS002G021082P06LogY * q11EdgeS002G021082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS002G021082P06LogY) * q11EdgeS002G021082P06LogP6) / ((1 : Rat) - (q11EdgeS002G021082P06LogY ^ 2))))) + ((q11EdgeS002G021082P06LogUp - q11EdgeS002G021082P06LogDown) / q11EdgeS002G021082P06LogDown)) + ((q11EdgeS002G021082P06LogK : Rat) * L2.hi))) = N3.frac (743400460568) 1099511627776 := root129_rup_cert (743400460568 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS002G021082P06LogPositive.lo = N3.frac (371700230283) (549755813888) := rfl
  have hBridge122 : q11EdgeS002G021082P06LogPositive.hi = N3.frac (92925057571) (137438953472) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (743400460566 : Int) * 549755813888 = (371700230283 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS002G021082P06LogY * q11EdgeS002G021082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS002G021082P06LogY) * q11EdgeS002G021082P06LogP6) / ((1 : Rat) - (q11EdgeS002G021082P06LogY ^ 2))))) + ((q11EdgeS002G021082P06LogK : Rat) * L2.lo))) = q11EdgeS002G021082P06LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (743400460568 : Int) * 137438953472 = (92925057571 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS002G021082P06LogY * q11EdgeS002G021082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS002G021082P06LogY) * q11EdgeS002G021082P06LogP6) / ((1 : Rat) - (q11EdgeS002G021082P06LogY ^ 2))))) + ((q11EdgeS002G021082P06LogUp - q11EdgeS002G021082P06LogDown) / q11EdgeS002G021082P06LogDown)) + ((q11EdgeS002G021082P06LogK : Rat) * L2.hi))) = q11EdgeS002G021082P06LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS002G021082P06LogValue : QI := ⟨((371700230283 : Rat) / 549755813888), ((92925057571 : Rat) / 137438953472)⟩
theorem q11EdgeS002G021082P06LogValue_exact : logI q11EdgeS002G021082P06LogArgument = q11EdgeS002G021082P06LogValue := by
  refine q11LogI082_exact q11EdgeS002G021082P06LogArgument q11EdgeS002G021082P06LogK q11EdgeS002G021082P06LogPositive q11EdgeS002G021082P06LogValue q11EdgeS002G021082P06LogK_exact q11EdgeS002G021082P06LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G021082P06LogArgument = N3.frac (49755846049256592616980519859449511860864241) (25305181700208447147234873291750756025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (25305181700208447147234873291750756025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25305181700208447147234873291750756024999999 rfl
  have hInt7 : (0 : Int) * 25305181700208447147234873291750756025000000 < (49755846049256592616980519859449511860864241 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 49755846049256592616980519859449511860864240 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS002G021082P06LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G021082P06LogPositive.lo = N3.frac (371700230283) (549755813888) := rfl
  have hBridge10 : q11EdgeS002G021082P06LogPositive.hi = N3.frac (92925057571) (137438953472) := rfl
  have hBridge11 : q11EdgeS002G021082P06LogValue.lo = N3.frac (371700230283) (549755813888) := rfl
  have hBridge12 : q11EdgeS002G021082P06LogValue.hi = N3.frac (92925057571) (137438953472) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (371700230283 : Int) * 549755813888 = (371700230283 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS002G021082P06LogPositive.lo = q11EdgeS002G021082P06LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (92925057571 : Int) * 137438953472 = (92925057571 : Int) * 137438953472 := rfl
  have hBridge20 : q11EdgeS002G021082P06LogPositive.hi = q11EdgeS002G021082P06LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS002G021082P06AtanMagnitude : Rat := ((6997004476815157848921 : Rat) / 893182176650000000000)
def q11EdgeS002G021082P06AtanReduced : Rat := ((893182176650000000000 : Rat) / 6997004476815157848921)
def q11EdgeS002G021082P06AtanRatio : Rat := ((-3424275770215157848921 : Rat) / 28881200083910631395684)
def q11EdgeS002G021082P06AtanDown : Rat := ((-65181346605 : Rat) / 549755813888)
def q11EdgeS002G021082P06AtanUp : Rat := ((-130362693209 : Rat) / 1099511627776)
def q11EdgeS002G021082P06AtanIndex : Nat := 1
theorem q11EdgeS002G021082P06AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS002G021082P06AtanArgument = q11EdgeS002G021082P06AtanMagnitude := by
  have hBridge1 : q11EdgeS002G021082P06AtanArgument = N3.frac (6997004476815157848921) (893182176650000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (893182176650000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 893182176649999999999 rfl
  have hInt5 : (0 : Int) * 893182176650000000000 ≤ (6997004476815157848921 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6997004476815157848921 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS002G021082P06AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS002G021082P06AtanMagnitude = N3.frac (6997004476815157848921) (893182176650000000000) := rfl
  have hInt8 : (893182176650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (893182176650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (6997004476815157848921 : Int) * 893182176650000000000 = (6997004476815157848921 : Int) * 893182176650000000000 := rfl
  have hBridge11 : q11EdgeS002G021082P06AtanArgument = q11EdgeS002G021082P06AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS002G021082P06AtanReduced_exact : q11AtanPArg082 q11EdgeS002G021082P06AtanMagnitude = q11EdgeS002G021082P06AtanReduced := by
  have hBridge1 : q11EdgeS002G021082P06AtanMagnitude = N3.frac (6997004476815157848921) (893182176650000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (893182176650000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 893182176649999999999 rfl
  have hInt5 : (1 : Int) * 893182176650000000000 < (6997004476815157848921 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6103822300165157848920 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS002G021082P06AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (893182176650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (6997004476815157848921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (6997004476815157848921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 893182176650000000000 * (6997004476815157848921 : Int) = (893182176650000000000 : Int) * 1 * (6997004476815157848921 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS002G021082P06AtanMagnitude) = N3.frac (893182176650000000000) (6997004476815157848921) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS002G021082P06AtanReduced = N3.frac (893182176650000000000) (6997004476815157848921) := rfl
  have hInt14 : (6997004476815157848921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (6997004476815157848921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (893182176650000000000 : Int) * 6997004476815157848921 = (893182176650000000000 : Int) * 6997004476815157848921 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS002G021082P06AtanMagnitude) = q11EdgeS002G021082P06AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS002G021082P06AtanIndex_exact : atIdx q11EdgeS002G021082P06AtanReduced = q11EdgeS002G021082P06AtanIndex := by
  have hBridge1 : q11EdgeS002G021082P06AtanReduced = N3.frac (893182176650000000000) (6997004476815157848921) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (6997004476815157848921 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6997004476815157848920 rfl
  have hInt12 : (1 : Int) * 6997004476815157848921 ≤ (893182176650000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 148452936384842151079 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS002G021082P06AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (6997004476815157848921 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6997004476815157848920 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (893182176650000000000 : Int) * 8 < (3 : Int) * 6997004476815157848921 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 13845556017245473546762 rfl
  have hBridge25 : q11EdgeS002G021082P06AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS002G021082P06AtanIndex]
theorem q11EdgeS002G021082P06AtanRatio_exact : (q11EdgeS002G021082P06AtanReduced - (q11EdgeS002G021082P06AtanIndex : Rat) / 4) / (1 + q11EdgeS002G021082P06AtanReduced * ((q11EdgeS002G021082P06AtanIndex : Rat) / 4)) = q11EdgeS002G021082P06AtanRatio := by
  have hBridge1 : q11EdgeS002G021082P06AtanReduced = N3.frac (893182176650000000000) (6997004476815157848921) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS002G021082P06AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS002G021082P06AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS002G021082P06AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS002G021082P06AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (6997004476815157848921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (27988017907260631395684 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((893182176650000000000 : Int) * 4 - (1 : Int) * 6997004476815157848921) * (27988017907260631395684 : Int) = (-3424275770215157848921 : Int) * 6997004476815157848921 * 4 := rfl
  have hBridge16 : (q11EdgeS002G021082P06AtanReduced - ((q11EdgeS002G021082P06AtanIndex : Rat) / (4 : Rat))) = N3.frac (-3424275770215157848921) (27988017907260631395684) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (6997004476815157848921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (6997004476815157848921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (893182176650000000000 : Int) * (1 : Int) * (6997004476815157848921 : Int) = (223295544162500000000 : Int) * 6997004476815157848921 * 4 := rfl
  have hBridge22 : (q11EdgeS002G021082P06AtanReduced * ((q11EdgeS002G021082P06AtanIndex : Rat) / (4 : Rat))) = N3.frac (223295544162500000000) (6997004476815157848921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (6997004476815157848921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (6997004476815157848921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 6997004476815157848921 + (223295544162500000000 : Int) * 1) * (6997004476815157848921 : Int) = (7220300020977657848921 : Int) * 1 * 6997004476815157848921 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS002G021082P06AtanReduced * ((q11EdgeS002G021082P06AtanIndex : Rat) / (4 : Rat)))) = N3.frac (7220300020977657848921) (6997004476815157848921) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (27988017907260631395684 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (6997004476815157848921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (28881200083910631395684 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (7220300020977657848921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-3424275770215157848921 : Int) * 6997004476815157848921 * (28881200083910631395684 : Int) = (-3424275770215157848921 : Int) * 27988017907260631395684 * (7220300020977657848921 : Int) := rfl
  have hBridge33 : ((q11EdgeS002G021082P06AtanReduced - ((q11EdgeS002G021082P06AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G021082P06AtanReduced * ((q11EdgeS002G021082P06AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-3424275770215157848921) (28881200083910631395684) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS002G021082P06AtanRatio = N3.frac (-3424275770215157848921) (28881200083910631395684) := rfl
  have hInt35 : (28881200083910631395684 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (28881200083910631395684 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-3424275770215157848921 : Int) * 28881200083910631395684 = (-3424275770215157848921 : Int) * 28881200083910631395684 := rfl
  have hBridge38 : ((q11EdgeS002G021082P06AtanReduced - ((q11EdgeS002G021082P06AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G021082P06AtanReduced * ((q11EdgeS002G021082P06AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS002G021082P06AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS002G021082P06AtanDown_exact : rdn q11EdgeS002G021082P06AtanRatio = q11EdgeS002G021082P06AtanDown := by
  have hBridge1 : q11EdgeS002G021082P06AtanRatio = N3.frac (-3424275770215157848921) (28881200083910631395684) := rfl
  have hInt2 : 0 < (28881200083910631395684 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-130362693210 : Int) * 28881200083910631395684 ≤ (-3424275770215157848921 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 12283553477036014875944 rfl
  have hInt4 : (-3424275770215157848921 : Int) * 1099511627776 < ((-130362693210 : Int)+1) * 28881200083910631395684 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 16597646606874616519739 rfl
  have hBridge5 : (rdn q11EdgeS002G021082P06AtanRatio) = N3.frac (-130362693210) 1099511627776 := root129_rdn_cert (-130362693210 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G021082P06AtanDown = N3.frac (-65181346605) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-130362693210 : Int) * 549755813888 = (-65181346605 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS002G021082P06AtanRatio) = q11EdgeS002G021082P06AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS002G021082P06AtanUp_exact : rup q11EdgeS002G021082P06AtanRatio = q11EdgeS002G021082P06AtanUp := by
  have hBridge1 : q11EdgeS002G021082P06AtanRatio = N3.frac (-3424275770215157848921) (28881200083910631395684) := rfl
  have hInt2 : 0 < (28881200083910631395684 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-130362693209 : Int)-1) * 28881200083910631395684 < (-3424275770215157848921 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12283553477036014875943 rfl
  have hInt4 : (-3424275770215157848921 : Int) * 1099511627776 ≤ (-130362693209 : Int) * 28881200083910631395684 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 16597646606874616519740 rfl
  have hBridge5 : (rup q11EdgeS002G021082P06AtanRatio) = N3.frac (-130362693209) 1099511627776 := root129_rup_cert (-130362693209 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G021082P06AtanUp = N3.frac (-130362693209) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-130362693209 : Int) * 1099511627776 = (-130362693209 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS002G021082P06AtanRatio) = q11EdgeS002G021082P06AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS002G021082P06AtanH0 : Rat := ((193270824087023653200663704170918181638783082618630272375834686510308051168585975691248933482284818953726511825097230273 : Rat) / (77 * 2 ^ 390))
def q11EdgeS002G021082P06AtanH1 : Rat := ((637099817472423339894052298052197168734784111883349024914710845381940941562179540193767414326197 : Rat) / (231 * 2 ^ 312))
def q11EdgeS002G021082P06AtanH2 : Rat := ((2104623932046674200171692808315190746759181348092079551155489415392594293 : Rat) / (385 * 2 ^ 234))
def q11EdgeS002G021082P06AtanH3 : Rat := ((993922858355011083070772235471671347993108234871 : Rat) / (77 * 2 ^ 156))
def q11EdgeS002G021082P06AtanH4 : Rat := ((3286308532433059925207759 : Rat) / (99 * 2 ^ 78))
def q11EdgeS002G021082P06AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G021082P06AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G021082P06AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G021082P06AtanP1 : Rat := ((4248607945241145026025 : Rat) / (1 * 2 ^ 78))
def q11EdgeS002G021082P06AtanP2 : Rat := ((18050669472366184371992244460826597927300625 : Rat) / (1 * 2 ^ 156))
def q11EdgeS002G021082P06AtanP3 : Rat := ((76690217737216758031863501843364143292854159828656745273623765625 : Rat) / (1 * 2 ^ 234))
def q11EdgeS002G021082P06AtanP4 : Rat := ((325826668400612504913421888813898896653404326982238032215770069954992689332699125390625 : Rat) / (1 * 2 ^ 312))
def q11EdgeS002G021082P06AtanP5 : Rat := ((1384309772138294211672620521574925040498219840729318349388066073495404394250535035076979073991442003916015625 : Rat) / (1 * 2 ^ 390))
def q11EdgeS002G021082P06AtanP6 : Rat := ((5881389496581715842488758064506171374295317946557583936103266236381224266518204325898351611762595766520351779780746364804931640625 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS002G021082P06AtanH6_exact : hsum (-q11EdgeS002G021082P06AtanDown ^ 2) 6 0 = q11EdgeS002G021082P06AtanH6 := by
  have hBridge1 : q11EdgeS002G021082P06AtanDown = N3.frac (-65181346605) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-65181346605 : Int) * (-65181346605 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (4248607945241145026025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G021082P06AtanDown * q11EdgeS002G021082P06AtanDown) = N3.frac (4248607945241145026025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G021082P06AtanDown ^ 2) = (q11EdgeS002G021082P06AtanDown * q11EdgeS002G021082P06AtanDown) := pow_two q11EdgeS002G021082P06AtanDown
  have hBridge8 : (q11EdgeS002G021082P06AtanDown ^ 2) = N3.frac (4248607945241145026025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G021082P06AtanDown ^ 2)) = N3.frac (-4248607945241145026025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4248607945241145026025) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G021082P06AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS002G021082P06AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS002G021082P06AtanH5_exact : hsum (-q11EdgeS002G021082P06AtanDown ^ 2) 5 1 = q11EdgeS002G021082P06AtanH5 := by
  have hBridge1 : q11EdgeS002G021082P06AtanDown = N3.frac (-65181346605) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-65181346605 : Int) * (-65181346605 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (4248607945241145026025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G021082P06AtanDown * q11EdgeS002G021082P06AtanDown) = N3.frac (4248607945241145026025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G021082P06AtanDown ^ 2) = (q11EdgeS002G021082P06AtanDown * q11EdgeS002G021082P06AtanDown) := pow_two q11EdgeS002G021082P06AtanDown
  have hBridge8 : (q11EdgeS002G021082P06AtanDown ^ 2) = N3.frac (4248607945241145026025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G021082P06AtanDown ^ 2)) = N3.frac (-4248607945241145026025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4248607945241145026025) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G021082P06AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G021082P06AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-4248607945241145026025 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS002G021082P06AtanDown ^ 2)) * q11EdgeS002G021082P06AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G021082P06AtanDown ^ 2)) * q11EdgeS002G021082P06AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G021082P06AtanDown ^ 2)) * q11EdgeS002G021082P06AtanH6)) = q11EdgeS002G021082P06AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G021082P06AtanDown ^ 2) 5 0 q11EdgeS002G021082P06AtanH6 q11EdgeS002G021082P06AtanH5 q11EdgeS002G021082P06AtanH6_exact hBridge33
private theorem root158SharedFracBridge_6e9bd11ae070aa68 : q11EdgeS002G021082P06AtanH4 = N3.frac (3286308532433059925207759) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS002G021082P06AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G021082P06AtanH4_exact : hsum (-q11EdgeS002G021082P06AtanDown ^ 2) 4 2 = q11EdgeS002G021082P06AtanH4 := by
  have hBridge1 : q11EdgeS002G021082P06AtanDown = N3.frac (-65181346605) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-65181346605 : Int) * (-65181346605 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (4248607945241145026025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G021082P06AtanDown * q11EdgeS002G021082P06AtanDown) = N3.frac (4248607945241145026025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G021082P06AtanDown ^ 2) = (q11EdgeS002G021082P06AtanDown * q11EdgeS002G021082P06AtanDown) := pow_two q11EdgeS002G021082P06AtanDown
  have hBridge8 : (q11EdgeS002G021082P06AtanDown ^ 2) = N3.frac (4248607945241145026025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G021082P06AtanDown ^ 2)) = N3.frac (-4248607945241145026025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4248607945241145026025) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G021082P06AtanH4 = N3.frac (3286308532433059925207759) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_6e9bd11ae070aa68
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G021082P06AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-4248607945241145026025 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-4248607945241145026025 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS002G021082P06AtanDown ^ 2)) * q11EdgeS002G021082P06AtanH5) = N3.frac (-4248607945241145026025) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-4248607945241145026025 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3286308532433059925207759 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G021082P06AtanDown ^ 2)) * q11EdgeS002G021082P06AtanH5)) = N3.frac (3286308532433059925207759) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3286308532433059925207759 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3286308532433059925207759 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G021082P06AtanDown ^ 2)) * q11EdgeS002G021082P06AtanH5)) = q11EdgeS002G021082P06AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G021082P06AtanDown ^ 2) 4 1 q11EdgeS002G021082P06AtanH5 q11EdgeS002G021082P06AtanH4 q11EdgeS002G021082P06AtanH5_exact hBridge33
private theorem root158SharedFracBridge_26c04f96e1d4182d : q11EdgeS002G021082P06AtanH3 = N3.frac (993922858355011083070772235471671347993108234871) (((77 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS002G021082P06AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G021082P06AtanH3_exact : hsum (-q11EdgeS002G021082P06AtanDown ^ 2) 3 3 = q11EdgeS002G021082P06AtanH3 := by
  have hBridge1 : q11EdgeS002G021082P06AtanDown = N3.frac (-65181346605) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-65181346605 : Int) * (-65181346605 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (4248607945241145026025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G021082P06AtanDown * q11EdgeS002G021082P06AtanDown) = N3.frac (4248607945241145026025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G021082P06AtanDown ^ 2) = (q11EdgeS002G021082P06AtanDown * q11EdgeS002G021082P06AtanDown) := pow_two q11EdgeS002G021082P06AtanDown
  have hBridge8 : (q11EdgeS002G021082P06AtanDown ^ 2) = N3.frac (4248607945241145026025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G021082P06AtanDown ^ 2)) = N3.frac (-4248607945241145026025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4248607945241145026025) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G021082P06AtanH3 = N3.frac (993922858355011083070772235471671347993108234871) (((77 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_26c04f96e1d4182d
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G021082P06AtanH4 = N3.frac (3286308532433059925207759) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_6e9bd11ae070aa68
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-4248607945241145026025 : Int) * (3286308532433059925207759 : Int) * (((11 * 2 ^ 156 : Nat) : Int) : Int) = (-1551359615712096170608726717253318288620769775 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G021082P06AtanDown ^ 2)) * q11EdgeS002G021082P06AtanH4) = N3.frac (-1551359615712096170608726717253318288620769775) (((11 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 156 : Nat) : Int) + (-1551359615712096170608726717253318288620769775 : Int) * 7) * (((77 * 2 ^ 156 : Nat) : Int) : Int) = (993922858355011083070772235471671347993108234871 : Int) * 7 * ((11 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G021082P06AtanDown ^ 2)) * q11EdgeS002G021082P06AtanH4)) = N3.frac (993922858355011083070772235471671347993108234871) (((77 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (993922858355011083070772235471671347993108234871 : Int) * ((77 * 2 ^ 156 : Nat) : Int) = (993922858355011083070772235471671347993108234871 : Int) * ((77 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G021082P06AtanDown ^ 2)) * q11EdgeS002G021082P06AtanH4)) = q11EdgeS002G021082P06AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G021082P06AtanDown ^ 2) 3 2 q11EdgeS002G021082P06AtanH4 q11EdgeS002G021082P06AtanH3 q11EdgeS002G021082P06AtanH4_exact hBridge33
private theorem root158SharedFracBridge_1d28724158486580 : q11EdgeS002G021082P06AtanH2 = N3.frac (2104623932046674200171692808315190746759181348092079551155489415392594293) (((385 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS002G021082P06AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G021082P06AtanH2_exact : hsum (-q11EdgeS002G021082P06AtanDown ^ 2) 2 4 = q11EdgeS002G021082P06AtanH2 := by
  have hBridge1 : q11EdgeS002G021082P06AtanDown = N3.frac (-65181346605) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-65181346605 : Int) * (-65181346605 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (4248607945241145026025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G021082P06AtanDown * q11EdgeS002G021082P06AtanDown) = N3.frac (4248607945241145026025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G021082P06AtanDown ^ 2) = (q11EdgeS002G021082P06AtanDown * q11EdgeS002G021082P06AtanDown) := pow_two q11EdgeS002G021082P06AtanDown
  have hBridge8 : (q11EdgeS002G021082P06AtanDown ^ 2) = N3.frac (4248607945241145026025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G021082P06AtanDown ^ 2)) = N3.frac (-4248607945241145026025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4248607945241145026025) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G021082P06AtanH2 = N3.frac (2104623932046674200171692808315190746759181348092079551155489415392594293) (((385 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_1d28724158486580
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G021082P06AtanH3 = N3.frac (993922858355011083070772235471671347993108234871) (((77 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_26c04f96e1d4182d
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-4248607945241145026025 : Int) * (993922858355011083070772235471671347993108234871 : Int) * (((77 * 2 ^ 234 : Nat) : Int) : Int) = (-4222788552963889271642399453226618519152043067279901566913609107517775 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((77 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G021082P06AtanDown ^ 2)) * q11EdgeS002G021082P06AtanH3) = N3.frac (-4222788552963889271642399453226618519152043067279901566913609107517775) (((77 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 234 : Nat) : Int) + (-4222788552963889271642399453226618519152043067279901566913609107517775 : Int) * 5) * (((385 * 2 ^ 234 : Nat) : Int) : Int) = (2104623932046674200171692808315190746759181348092079551155489415392594293 : Int) * 5 * ((77 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G021082P06AtanDown ^ 2)) * q11EdgeS002G021082P06AtanH3)) = N3.frac (2104623932046674200171692808315190746759181348092079551155489415392594293) (((385 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (2104623932046674200171692808315190746759181348092079551155489415392594293 : Int) * ((385 * 2 ^ 234 : Nat) : Int) = (2104623932046674200171692808315190746759181348092079551155489415392594293 : Int) * ((385 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G021082P06AtanDown ^ 2)) * q11EdgeS002G021082P06AtanH3)) = q11EdgeS002G021082P06AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G021082P06AtanDown ^ 2) 2 3 q11EdgeS002G021082P06AtanH3 q11EdgeS002G021082P06AtanH2 q11EdgeS002G021082P06AtanH3_exact hBridge33
private theorem root158SharedFracBridge_aee4865bf5091980 : q11EdgeS002G021082P06AtanH1 = N3.frac (637099817472423339894052298052197168734784111883349024914710845381940941562179540193767414326197) (((231 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS002G021082P06AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G021082P06AtanH1_exact : hsum (-q11EdgeS002G021082P06AtanDown ^ 2) 1 5 = q11EdgeS002G021082P06AtanH1 := by
  have hBridge1 : q11EdgeS002G021082P06AtanDown = N3.frac (-65181346605) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-65181346605 : Int) * (-65181346605 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (4248607945241145026025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G021082P06AtanDown * q11EdgeS002G021082P06AtanDown) = N3.frac (4248607945241145026025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G021082P06AtanDown ^ 2) = (q11EdgeS002G021082P06AtanDown * q11EdgeS002G021082P06AtanDown) := pow_two q11EdgeS002G021082P06AtanDown
  have hBridge8 : (q11EdgeS002G021082P06AtanDown ^ 2) = N3.frac (4248607945241145026025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G021082P06AtanDown ^ 2)) = N3.frac (-4248607945241145026025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4248607945241145026025) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G021082P06AtanH1 = N3.frac (637099817472423339894052298052197168734784111883349024914710845381940941562179540193767414326197) (((231 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_aee4865bf5091980
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G021082P06AtanH2 = N3.frac (2104623932046674200171692808315190746759181348092079551155489415392594293) (((385 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_1d28724158486580
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((77 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-4248607945241145026025 : Int) * (2104623932046674200171692808315190746759181348092079551155489415392594293 : Int) * (((77 * 2 ^ 312 : Nat) : Int) : Int) = (-1788344391887631942108441502204476078520202577245980348640921073612028444259583414275550295065 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((385 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G021082P06AtanDown ^ 2)) * q11EdgeS002G021082P06AtanH2) = N3.frac (-1788344391887631942108441502204476078520202577245980348640921073612028444259583414275550295065) (((77 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((231 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 312 : Nat) : Int) + (-1788344391887631942108441502204476078520202577245980348640921073612028444259583414275550295065 : Int) * 3) * (((231 * 2 ^ 312 : Nat) : Int) : Int) = (637099817472423339894052298052197168734784111883349024914710845381940941562179540193767414326197 : Int) * 3 * ((77 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G021082P06AtanDown ^ 2)) * q11EdgeS002G021082P06AtanH2)) = N3.frac (637099817472423339894052298052197168734784111883349024914710845381940941562179540193767414326197) (((231 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((231 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt31 : (((231 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt32 : (637099817472423339894052298052197168734784111883349024914710845381940941562179540193767414326197 : Int) * ((231 * 2 ^ 312 : Nat) : Int) = (637099817472423339894052298052197168734784111883349024914710845381940941562179540193767414326197 : Int) * ((231 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G021082P06AtanDown ^ 2)) * q11EdgeS002G021082P06AtanH2)) = q11EdgeS002G021082P06AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G021082P06AtanDown ^ 2) 1 4 q11EdgeS002G021082P06AtanH2 q11EdgeS002G021082P06AtanH1 q11EdgeS002G021082P06AtanH2_exact hBridge33
private theorem root158SharedFracBridge_c8d7481256fd712d : q11EdgeS002G021082P06AtanH0 = N3.frac (193270824087023653200663704170918181638783082618630272375834686510308051168585975691248933482284818953726511825097230273) (((77 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS002G021082P06AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G021082P06AtanH0_exact : hsum (-q11EdgeS002G021082P06AtanDown ^ 2) 0 6 = q11EdgeS002G021082P06AtanH0 := by
  have hBridge1 : q11EdgeS002G021082P06AtanDown = N3.frac (-65181346605) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-65181346605 : Int) * (-65181346605 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (4248607945241145026025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G021082P06AtanDown * q11EdgeS002G021082P06AtanDown) = N3.frac (4248607945241145026025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G021082P06AtanDown ^ 2) = (q11EdgeS002G021082P06AtanDown * q11EdgeS002G021082P06AtanDown) := pow_two q11EdgeS002G021082P06AtanDown
  have hBridge8 : (q11EdgeS002G021082P06AtanDown ^ 2) = N3.frac (4248607945241145026025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G021082P06AtanDown ^ 2)) = N3.frac (-4248607945241145026025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4248607945241145026025) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G021082P06AtanH0 = N3.frac (193270824087023653200663704170918181638783082618630272375834686510308051168585975691248933482284818953726511825097230273) (((77 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_c8d7481256fd712d
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G021082P06AtanH1 = N3.frac (637099817472423339894052298052197168734784111883349024914710845381940941562179540193767414326197) (((231 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_aee4865bf5091980
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((231 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt22 : (((77 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-4248607945241145026025 : Int) * (637099817472423339894052298052197168734784111883349024914710845381940941562179540193767414326197 : Int) * (((77 * 2 ^ 390 : Nat) : Int) : Int) = (-902262448808340357447405442589547192649872506223448803814503385814865721352278201800570621788045324168550911134758975 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((231 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G021082P06AtanDown ^ 2)) * q11EdgeS002G021082P06AtanH1) = N3.frac (-902262448808340357447405442589547192649872506223448803814503385814865721352278201800570621788045324168550911134758975) (((77 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((77 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 390 : Nat) : Int) + (-902262448808340357447405442589547192649872506223448803814503385814865721352278201800570621788045324168550911134758975 : Int) * 1) * (((77 * 2 ^ 390 : Nat) : Int) : Int) = (193270824087023653200663704170918181638783082618630272375834686510308051168585975691248933482284818953726511825097230273 : Int) * 1 * ((77 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G021082P06AtanDown ^ 2)) * q11EdgeS002G021082P06AtanH1)) = N3.frac (193270824087023653200663704170918181638783082618630272375834686510308051168585975691248933482284818953726511825097230273) (((77 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (193270824087023653200663704170918181638783082618630272375834686510308051168585975691248933482284818953726511825097230273 : Int) * ((77 * 2 ^ 390 : Nat) : Int) = (193270824087023653200663704170918181638783082618630272375834686510308051168585975691248933482284818953726511825097230273 : Int) * ((77 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G021082P06AtanDown ^ 2)) * q11EdgeS002G021082P06AtanH1)) = q11EdgeS002G021082P06AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G021082P06AtanDown ^ 2) 0 5 q11EdgeS002G021082P06AtanH1 q11EdgeS002G021082P06AtanH0 q11EdgeS002G021082P06AtanH1_exact hBridge33
theorem q11EdgeS002G021082P06AtanP0_exact : (q11EdgeS002G021082P06AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS002G021082P06AtanP0 := by
  have hBridge1 : q11EdgeS002G021082P06AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G021082P06AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_1d48cd3606f7d176 : q11EdgeS002G021082P06AtanP1 = N3.frac (4248607945241145026025) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS002G021082P06AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G021082P06AtanP1_exact : (q11EdgeS002G021082P06AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS002G021082P06AtanP1 := by
  have hBridge1 : q11EdgeS002G021082P06AtanP1 = N3.frac (4248607945241145026025) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_1d48cd3606f7d176
  have hBridge2 : q11EdgeS002G021082P06AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G021082P06AtanDown = N3.frac (-65181346605) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-65181346605 : Int) * (-65181346605 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (4248607945241145026025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G021082P06AtanDown * q11EdgeS002G021082P06AtanDown) = N3.frac (4248607945241145026025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G021082P06AtanDown ^ 2) = (q11EdgeS002G021082P06AtanDown * q11EdgeS002G021082P06AtanDown) := pow_two q11EdgeS002G021082P06AtanDown
  have hBridge10 : (q11EdgeS002G021082P06AtanDown ^ 2) = N3.frac (4248607945241145026025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (4248607945241145026025 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (4248607945241145026025 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G021082P06AtanP0 * (q11EdgeS002G021082P06AtanDown ^ 2)) = N3.frac (4248607945241145026025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4248607945241145026025 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (4248607945241145026025 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G021082P06AtanP0 * (q11EdgeS002G021082P06AtanDown ^ 2)) = q11EdgeS002G021082P06AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G021082P06AtanDown ^ 2) 0 q11EdgeS002G021082P06AtanP0 q11EdgeS002G021082P06AtanP1 q11EdgeS002G021082P06AtanP0_exact hBridge19
private theorem root158SharedFracBridge_075ba459346e9ae9 : q11EdgeS002G021082P06AtanP2 = N3.frac (18050669472366184371992244460826597927300625) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS002G021082P06AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G021082P06AtanP2_exact : (q11EdgeS002G021082P06AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS002G021082P06AtanP2 := by
  have hBridge1 : q11EdgeS002G021082P06AtanP2 = N3.frac (18050669472366184371992244460826597927300625) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_075ba459346e9ae9
  have hBridge2 : q11EdgeS002G021082P06AtanP1 = N3.frac (4248607945241145026025) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_1d48cd3606f7d176
  have hBridge3 : q11EdgeS002G021082P06AtanDown = N3.frac (-65181346605) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-65181346605 : Int) * (-65181346605 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (4248607945241145026025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G021082P06AtanDown * q11EdgeS002G021082P06AtanDown) = N3.frac (4248607945241145026025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G021082P06AtanDown ^ 2) = (q11EdgeS002G021082P06AtanDown * q11EdgeS002G021082P06AtanDown) := pow_two q11EdgeS002G021082P06AtanDown
  have hBridge10 : (q11EdgeS002G021082P06AtanDown ^ 2) = N3.frac (4248607945241145026025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (4248607945241145026025 : Int) * (4248607945241145026025 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (18050669472366184371992244460826597927300625 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G021082P06AtanP1 * (q11EdgeS002G021082P06AtanDown ^ 2)) = N3.frac (18050669472366184371992244460826597927300625) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (18050669472366184371992244460826597927300625 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (18050669472366184371992244460826597927300625 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G021082P06AtanP1 * (q11EdgeS002G021082P06AtanDown ^ 2)) = q11EdgeS002G021082P06AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G021082P06AtanDown ^ 2) 1 q11EdgeS002G021082P06AtanP1 q11EdgeS002G021082P06AtanP2 q11EdgeS002G021082P06AtanP1_exact hBridge19
private theorem root158SharedFracBridge_525698ceb5a2cc2c : q11EdgeS002G021082P06AtanP3 = N3.frac (76690217737216758031863501843364143292854159828656745273623765625) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS002G021082P06AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G021082P06AtanP3_exact : (q11EdgeS002G021082P06AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS002G021082P06AtanP3 := by
  have hBridge1 : q11EdgeS002G021082P06AtanP3 = N3.frac (76690217737216758031863501843364143292854159828656745273623765625) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_525698ceb5a2cc2c
  have hBridge2 : q11EdgeS002G021082P06AtanP2 = N3.frac (18050669472366184371992244460826597927300625) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_075ba459346e9ae9
  have hBridge3 : q11EdgeS002G021082P06AtanDown = N3.frac (-65181346605) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-65181346605 : Int) * (-65181346605 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (4248607945241145026025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G021082P06AtanDown * q11EdgeS002G021082P06AtanDown) = N3.frac (4248607945241145026025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G021082P06AtanDown ^ 2) = (q11EdgeS002G021082P06AtanDown * q11EdgeS002G021082P06AtanDown) := pow_two q11EdgeS002G021082P06AtanDown
  have hBridge10 : (q11EdgeS002G021082P06AtanDown ^ 2) = N3.frac (4248607945241145026025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (18050669472366184371992244460826597927300625 : Int) * (4248607945241145026025 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (76690217737216758031863501843364143292854159828656745273623765625 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G021082P06AtanP2 * (q11EdgeS002G021082P06AtanDown ^ 2)) = N3.frac (76690217737216758031863501843364143292854159828656745273623765625) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (76690217737216758031863501843364143292854159828656745273623765625 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (76690217737216758031863501843364143292854159828656745273623765625 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G021082P06AtanP2 * (q11EdgeS002G021082P06AtanDown ^ 2)) = q11EdgeS002G021082P06AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G021082P06AtanDown ^ 2) 2 q11EdgeS002G021082P06AtanP2 q11EdgeS002G021082P06AtanP3 q11EdgeS002G021082P06AtanP2_exact hBridge19
private theorem root158SharedFracBridge_79139aa07114c835 : q11EdgeS002G021082P06AtanP4 = N3.frac (325826668400612504913421888813898896653404326982238032215770069954992689332699125390625) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS002G021082P06AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G021082P06AtanP4_exact : (q11EdgeS002G021082P06AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS002G021082P06AtanP4 := by
  have hBridge1 : q11EdgeS002G021082P06AtanP4 = N3.frac (325826668400612504913421888813898896653404326982238032215770069954992689332699125390625) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_79139aa07114c835
  have hBridge2 : q11EdgeS002G021082P06AtanP3 = N3.frac (76690217737216758031863501843364143292854159828656745273623765625) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_525698ceb5a2cc2c
  have hBridge3 : q11EdgeS002G021082P06AtanDown = N3.frac (-65181346605) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-65181346605 : Int) * (-65181346605 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (4248607945241145026025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G021082P06AtanDown * q11EdgeS002G021082P06AtanDown) = N3.frac (4248607945241145026025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G021082P06AtanDown ^ 2) = (q11EdgeS002G021082P06AtanDown * q11EdgeS002G021082P06AtanDown) := pow_two q11EdgeS002G021082P06AtanDown
  have hBridge10 : (q11EdgeS002G021082P06AtanDown ^ 2) = N3.frac (4248607945241145026025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (76690217737216758031863501843364143292854159828656745273623765625 : Int) * (4248607945241145026025 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (325826668400612504913421888813898896653404326982238032215770069954992689332699125390625 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G021082P06AtanP3 * (q11EdgeS002G021082P06AtanDown ^ 2)) = N3.frac (325826668400612504913421888813898896653404326982238032215770069954992689332699125390625) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (325826668400612504913421888813898896653404326982238032215770069954992689332699125390625 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (325826668400612504913421888813898896653404326982238032215770069954992689332699125390625 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G021082P06AtanP3 * (q11EdgeS002G021082P06AtanDown ^ 2)) = q11EdgeS002G021082P06AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G021082P06AtanDown ^ 2) 3 q11EdgeS002G021082P06AtanP3 q11EdgeS002G021082P06AtanP4 q11EdgeS002G021082P06AtanP3_exact hBridge19
private theorem root158SharedFracBridge_e95601f46abc58b2 : q11EdgeS002G021082P06AtanP5 = N3.frac (1384309772138294211672620521574925040498219840729318349388066073495404394250535035076979073991442003916015625) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS002G021082P06AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G021082P06AtanP5_exact : (q11EdgeS002G021082P06AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS002G021082P06AtanP5 := by
  have hBridge1 : q11EdgeS002G021082P06AtanP5 = N3.frac (1384309772138294211672620521574925040498219840729318349388066073495404394250535035076979073991442003916015625) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_e95601f46abc58b2
  have hBridge2 : q11EdgeS002G021082P06AtanP4 = N3.frac (325826668400612504913421888813898896653404326982238032215770069954992689332699125390625) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_79139aa07114c835
  have hBridge3 : q11EdgeS002G021082P06AtanDown = N3.frac (-65181346605) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-65181346605 : Int) * (-65181346605 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (4248607945241145026025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G021082P06AtanDown * q11EdgeS002G021082P06AtanDown) = N3.frac (4248607945241145026025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G021082P06AtanDown ^ 2) = (q11EdgeS002G021082P06AtanDown * q11EdgeS002G021082P06AtanDown) := pow_two q11EdgeS002G021082P06AtanDown
  have hBridge10 : (q11EdgeS002G021082P06AtanDown ^ 2) = N3.frac (4248607945241145026025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (325826668400612504913421888813898896653404326982238032215770069954992689332699125390625 : Int) * (4248607945241145026025 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (1384309772138294211672620521574925040498219840729318349388066073495404394250535035076979073991442003916015625 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G021082P06AtanP4 * (q11EdgeS002G021082P06AtanDown ^ 2)) = N3.frac (1384309772138294211672620521574925040498219840729318349388066073495404394250535035076979073991442003916015625) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1384309772138294211672620521574925040498219840729318349388066073495404394250535035076979073991442003916015625 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (1384309772138294211672620521574925040498219840729318349388066073495404394250535035076979073991442003916015625 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G021082P06AtanP4 * (q11EdgeS002G021082P06AtanDown ^ 2)) = q11EdgeS002G021082P06AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G021082P06AtanDown ^ 2) 4 q11EdgeS002G021082P06AtanP4 q11EdgeS002G021082P06AtanP5 q11EdgeS002G021082P06AtanP4_exact hBridge19
private theorem root158SharedFracBridge_8cec479afb77a814 : q11EdgeS002G021082P06AtanP6 = N3.frac (5881389496581715842488758064506171374295317946557583936103266236381224266518204325898351611762595766520351779780746364804931640625) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS002G021082P06AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G021082P06AtanP6_exact : (q11EdgeS002G021082P06AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS002G021082P06AtanP6 := by
  have hBridge1 : q11EdgeS002G021082P06AtanP6 = N3.frac (5881389496581715842488758064506171374295317946557583936103266236381224266518204325898351611762595766520351779780746364804931640625) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_8cec479afb77a814
  have hBridge2 : q11EdgeS002G021082P06AtanP5 = N3.frac (1384309772138294211672620521574925040498219840729318349388066073495404394250535035076979073991442003916015625) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_e95601f46abc58b2
  have hBridge3 : q11EdgeS002G021082P06AtanDown = N3.frac (-65181346605) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-65181346605 : Int) * (-65181346605 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (4248607945241145026025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G021082P06AtanDown * q11EdgeS002G021082P06AtanDown) = N3.frac (4248607945241145026025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G021082P06AtanDown ^ 2) = (q11EdgeS002G021082P06AtanDown * q11EdgeS002G021082P06AtanDown) := pow_two q11EdgeS002G021082P06AtanDown
  have hBridge10 : (q11EdgeS002G021082P06AtanDown ^ 2) = N3.frac (4248607945241145026025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1384309772138294211672620521574925040498219840729318349388066073495404394250535035076979073991442003916015625 : Int) * (4248607945241145026025 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (5881389496581715842488758064506171374295317946557583936103266236381224266518204325898351611762595766520351779780746364804931640625 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G021082P06AtanP5 * (q11EdgeS002G021082P06AtanDown ^ 2)) = N3.frac (5881389496581715842488758064506171374295317946557583936103266236381224266518204325898351611762595766520351779780746364804931640625) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (5881389496581715842488758064506171374295317946557583936103266236381224266518204325898351611762595766520351779780746364804931640625 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (5881389496581715842488758064506171374295317946557583936103266236381224266518204325898351611762595766520351779780746364804931640625 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G021082P06AtanP5 * (q11EdgeS002G021082P06AtanDown ^ 2)) = q11EdgeS002G021082P06AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G021082P06AtanDown ^ 2) 5 q11EdgeS002G021082P06AtanP5 q11EdgeS002G021082P06AtanP6 q11EdgeS002G021082P06AtanP5_exact hBridge19
def q11EdgeS002G021082P06AtanSeries : QI := ⟨((-49496289253410331957710060904995315983809013010961256831464449704903307799152444617204346735299469271037910479037289420119222969278628572138191314753608505 : Rat) / (1001 * 2 ^ 507)), ((-49496289252969841103161944574830188363254777785038288972598405062353155819548449187373018531907079386889409634060969057692148692504983786468249479598384327 : Rat) / (1001 * 2 ^ 507))⟩
def q11EdgeS002G021082P06AtanShifted : QI := ⟨((25392029179515150177537448741596551228116382063320852578866296322916726427297979858227942344291637736479121635429939416944092080731333331084795253279835901761841108743283 : Rat) / (477313995361328125 * 2 ^ 507)), ((25392029179725192585234622009810853935596018811097466342301885382127009511355704688213642505998498358353295803900029929277929539771706570233163999297600272337876491570061 : Rat) / (477313995361328125 * 2 ^ 507))⟩
def q11EdgeS002G021082P06AtanPositive : QI := ⟨((288754197199133543986664366540880856906003276082727492396410440012195597289109541251030687296788602220621813055662864688916368629983774324502944019075540788636040062956659 : Rat) / (477313995361328125 * 2 ^ 507)), ((288754197199343586395361498304732378245039066055151453190903420028464323932210471238323586533874210165932923675066252949452121851600956533097182660662894782761386314959757 : Rat) / (477313995361328125 * 2 ^ 507))⟩
def q11EdgeS002G021082P06AtanValue : QI := ⟨((396877218873 : Rat) / 274877906944), ((793754437747 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_9b2280d911f7c9bd : q11EdgeS002G021082P06AtanSeries.lo = N3.frac (-49496289253410331957710060904995315983809013010961256831464449704903307799152444617204346735299469271037910479037289420119222969278628572138191314753608505) (((1001 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G021082P06AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_a8f02a86dc896b57 : q11EdgeS002G021082P06AtanSeries.hi = N3.frac (-49496289252969841103161944574830188363254777785038288972598405062353155819548449187373018531907079386889409634060969057692148692504983786468249479598384327) (((1001 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G021082P06AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G021082P06AtanSeries_exact : atser q11EdgeS002G021082P06AtanRatio = q11EdgeS002G021082P06AtanSeries := by
  refine q11Atser082_exact q11EdgeS002G021082P06AtanRatio q11EdgeS002G021082P06AtanDown q11EdgeS002G021082P06AtanUp q11EdgeS002G021082P06AtanH0 q11EdgeS002G021082P06AtanP6 q11EdgeS002G021082P06AtanSeries
    q11EdgeS002G021082P06AtanDown_exact q11EdgeS002G021082P06AtanUp_exact q11EdgeS002G021082P06AtanH0_exact q11EdgeS002G021082P06AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G021082P06AtanDown = N3.frac (-65181346605) (549755813888) := rfl
  have hBridge5 : q11EdgeS002G021082P06AtanUp = N3.frac (-130362693209) (1099511627776) := rfl
  have hBridge6 : q11EdgeS002G021082P06AtanH0 = N3.frac (193270824087023653200663704170918181638783082618630272375834686510308051168585975691248933482284818953726511825097230273) (((77 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_c8d7481256fd712d
  have hBridge7 : q11EdgeS002G021082P06AtanP6 = N3.frac (5881389496581715842488758064506171374295317946557583936103266236381224266518204325898351611762595766520351779780746364804931640625) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_8cec479afb77a814
  have hInt8 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-65181346605 : Int) * 1 < (0 : Int) * 549755813888 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 65181346604 rfl
  have hBridge11 : q11EdgeS002G021082P06AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((77 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt14 : (((77 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt15 : (-65181346605 : Int) * (193270824087023653200663704170918181638783082618630272375834686510308051168585975691248933482284818953726511825097230273 : Int) * (((77 * 2 ^ 429 : Nat) : Int) : Int) = (-12597652573450271422105778517607802158493867018575290814074837527609906988541677769273401198645396411552521223649293704249911773165 : Int) * 549755813888 * ((77 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS002G021082P06AtanDown * q11EdgeS002G021082P06AtanH0) = N3.frac (-12597652573450271422105778517607802158493867018575290814074837527609906988541677769273401198645396411552521223649293704249911773165) (((77 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS002G021082P06AtanDown) = N3.frac (65181346605) (549755813888) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-65181346605) (549755813888))
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (65181346605 : Int) * (5881389496581715842488758064506171374295317946557583936103266236381224266518204325898351611762595766520351779780746364804931640625 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (383356887295699283034879325218565704509472306703246745130527169626158439830159972708590834404458149632068704144417459709944022480909423828125 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS002G021082P06AtanDown) * q11EdgeS002G021082P06AtanP6) = N3.frac (383356887295699283034879325218565704509472306703246745130527169626158439830159972708590834404458149632068704144417459709944022480909423828125) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (383356887295699283034879325218565704509472306703246745130527169626158439830159972708590834404458149632068704144417459709944022480909423828125 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (383356887295699283034879325218565704509472306703246745130527169626158439830159972708590834404458149632068704144417459709944022480909423828125 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS002G021082P06AtanDown) * q11EdgeS002G021082P06AtanP6) / (13 : Rat)) = N3.frac (383356887295699283034879325218565704509472306703246745130527169626158439830159972708590834404458149632068704144417459709944022480909423828125) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((77 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt33 : ((-12597652573450271422105778517607802158493867018575290814074837527609906988541677769273401198645396411552521223649293704249911773165 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (383356887295699283034879325218565704509472306703246745130527169626158439830159972708590834404458149632068704144417459709944022480909423828125 : Int) * ((77 * 2 ^ 429 : Nat) : Int)) * (((1001 * 2 ^ 507 : Nat) : Int) : Int) = (-49496289253410331957710060904995315983809013010961256831464449704903307799152444617204346735299469271037910479037289420119222969278628572138191314753608505 : Int) * ((77 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS002G021082P06AtanDown * q11EdgeS002G021082P06AtanH0) - (((-q11EdgeS002G021082P06AtanDown) * q11EdgeS002G021082P06AtanP6) / (13 : Rat))) = N3.frac (-49496289253410331957710060904995315983809013010961256831464449704903307799152444617204346735299469271037910479037289420119222969278628572138191314753608505) (((1001 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((77 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt36 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt38 : ((-12597652573450271422105778517607802158493867018575290814074837527609906988541677769273401198645396411552521223649293704249911773165 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (383356887295699283034879325218565704509472306703246745130527169626158439830159972708590834404458149632068704144417459709944022480909423828125 : Int) * ((77 * 2 ^ 429 : Nat) : Int)) * (((1001 * 2 ^ 507 : Nat) : Int) : Int) = (-49496289253351294997066523215407944567725353892466798096232149706153206615030016217470502099502346282539623923993950839680982680483297192676131263484077255 : Int) * ((77 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS002G021082P06AtanDown * q11EdgeS002G021082P06AtanH0) + (((-q11EdgeS002G021082P06AtanDown) * q11EdgeS002G021082P06AtanP6) / (13 : Rat))) = N3.frac (-49496289253351294997066523215407944567725353892466798096232149706153206615030016217470502099502346282539623923993950839680982680483297192676131263484077255) (((1001 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-130362693209 : Int) * 549755813888 - (-65181346605 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge44 : (q11EdgeS002G021082P06AtanUp - q11EdgeS002G021082P06AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt48 : ((-49496289253351294997066523215407944567725353892466798096232149706153206615030016217470502099502346282539623923993950839680982680483297192676131263484077255 : Int) * 1099511627776 + (1 : Int) * ((1001 * 2 ^ 507 : Nat) : Int)) * (((1001 * 2 ^ 507 : Nat) : Int) : Int) = (-49496289252969841103161944574830188363254777785038288972598405062353155819548449187373018531907079386889409634060969057692148692504983786468249479598384327 : Int) * ((1001 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS002G021082P06AtanDown * q11EdgeS002G021082P06AtanH0) + (((-q11EdgeS002G021082P06AtanDown) * q11EdgeS002G021082P06AtanP6) / (13 : Rat))) + (q11EdgeS002G021082P06AtanUp - q11EdgeS002G021082P06AtanDown)) = N3.frac (-49496289252969841103161944574830188363254777785038288972598405062353155819548449187373018531907079386889409634060969057692148692504983786468249479598384327) (((1001 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS002G021082P06AtanSeries.lo = N3.frac (-49496289253410331957710060904995315983809013010961256831464449704903307799152444617204346735299469271037910479037289420119222969278628572138191314753608505) (((1001 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_9b2280d911f7c9bd
  have hBridge53 : q11EdgeS002G021082P06AtanSeries.hi = N3.frac (-49496289252969841103161944574830188363254777785038288972598405062353155819548449187373018531907079386889409634060969057692148692504983786468249479598384327) (((1001 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_a8f02a86dc896b57
  have hInt54 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt55 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt56 : (-49496289253410331957710060904995315983809013010961256831464449704903307799152444617204346735299469271037910479037289420119222969278628572138191314753608505 : Int) * ((1001 * 2 ^ 507 : Nat) : Int) = (-49496289253410331957710060904995315983809013010961256831464449704903307799152444617204346735299469271037910479037289420119222969278628572138191314753608505 : Int) * ((1001 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS002G021082P06AtanDown * q11EdgeS002G021082P06AtanH0) - (((-q11EdgeS002G021082P06AtanDown) * q11EdgeS002G021082P06AtanP6) / (13 : Rat))) = q11EdgeS002G021082P06AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt59 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt60 : (-49496289252969841103161944574830188363254777785038288972598405062353155819548449187373018531907079386889409634060969057692148692504983786468249479598384327 : Int) * ((1001 * 2 ^ 507 : Nat) : Int) = (-49496289252969841103161944574830188363254777785038288972598405062353155819548449187373018531907079386889409634060969057692148692504983786468249479598384327 : Int) * ((1001 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS002G021082P06AtanDown * q11EdgeS002G021082P06AtanH0) + (((-q11EdgeS002G021082P06AtanDown) * q11EdgeS002G021082P06AtanP6) / (13 : Rat))) + (q11EdgeS002G021082P06AtanUp - q11EdgeS002G021082P06AtanDown)) = q11EdgeS002G021082P06AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_2402c9d95786aa6f : q11EdgeS002G021082P06AtanShifted.lo = N3.frac (25392029179515150177537448741596551228116382063320852578866296322916726427297979858227942344291637736479121635429939416944092080731333331084795253279835901761841108743283) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G021082P06AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_f153a0ae657823b1 : q11EdgeS002G021082P06AtanShifted.hi = N3.frac (25392029179725192585234622009810853935596018811097466342301885382127009511355704688213642505998498358353295803900029929277929539771706570233163999297600272337876491570061) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G021082P06AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G021082P06AtanShifted_exact : atanS q11EdgeS002G021082P06AtanReduced = q11EdgeS002G021082P06AtanShifted := by
  refine q11AtanS082_exact q11EdgeS002G021082P06AtanReduced q11EdgeS002G021082P06AtanRatio q11EdgeS002G021082P06AtanIndex q11EdgeS002G021082P06AtanSeries q11EdgeS002G021082P06AtanShifted
    q11EdgeS002G021082P06AtanIndex_exact q11EdgeS002G021082P06AtanRatio_exact q11EdgeS002G021082P06AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS002G021082P06AtanSeries.lo = N3.frac (-49496289253410331957710060904995315983809013010961256831464449704903307799152444617204346735299469271037910479037289420119222969278628572138191314753608505) (((1001 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_9b2280d911f7c9bd
  have hBridge9 : q11EdgeS002G021082P06AtanSeries.hi = N3.frac (-49496289252969841103161944574830188363254777785038288972598405062353155819548449187373018531907079386889409634060969057692148692504983786468249479598384327) (((1001 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_a8f02a86dc896b57
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt12 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt13 : ((244978663126864154172 : Int) * ((1001 * 2 ^ 507 : Nat) : Int) + (-49496289253410331957710060904995315983809013010961256831464449704903307799152444617204346735299469271037910479037289420119222969278628572138191314753608505 : Int) * 1000000000000000000000) * (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) = (25392029179515150177537448741596551228116382063320852578866296322916726427297979858227942344291637736479121635429939416944092080731333331084795253279835901761841108743283 : Int) * 1000000000000000000000 * ((1001 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS002G021082P06AtanSeries.lo) = N3.frac (25392029179515150177537448741596551228116382063320852578866296322916726427297979858227942344291637736479121635429939416944092080731333331084795253279835901761841108743283) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt17 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt18 : ((244978663126864154174 : Int) * ((1001 * 2 ^ 507 : Nat) : Int) + (-49496289252969841103161944574830188363254777785038288972598405062353155819548449187373018531907079386889409634060969057692148692504983786468249479598384327 : Int) * 1000000000000000000000) * (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) = (25392029179725192585234622009810853935596018811097466342301885382127009511355704688213642505998498358353295803900029929277929539771706570233163999297600272337876491570061 : Int) * 1000000000000000000000 * ((1001 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS002G021082P06AtanSeries.hi) = N3.frac (25392029179725192585234622009810853935596018811097466342301885382127009511355704688213642505998498358353295803900029929277929539771706570233163999297600272337876491570061) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS002G021082P06AtanShifted.lo = N3.frac (25392029179515150177537448741596551228116382063320852578866296322916726427297979858227942344291637736479121635429939416944092080731333331084795253279835901761841108743283) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_2402c9d95786aa6f
  have hBridge21 : q11EdgeS002G021082P06AtanShifted.hi = N3.frac (25392029179725192585234622009810853935596018811097466342301885382127009511355704688213642505998498358353295803900029929277929539771706570233163999297600272337876491570061) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_f153a0ae657823b1
  have hInt22 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt23 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt24 : (25392029179515150177537448741596551228116382063320852578866296322916726427297979858227942344291637736479121635429939416944092080731333331084795253279835901761841108743283 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) = (25392029179515150177537448741596551228116382063320852578866296322916726427297979858227942344291637736479121635429939416944092080731333331084795253279835901761841108743283 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS002G021082P06AtanSeries.lo) = q11EdgeS002G021082P06AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt27 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt28 : (25392029179725192585234622009810853935596018811097466342301885382127009511355704688213642505998498358353295803900029929277929539771706570233163999297600272337876491570061 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) = (25392029179725192585234622009810853935596018811097466342301885382127009511355704688213642505998498358353295803900029929277929539771706570233163999297600272337876491570061 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS002G021082P06AtanSeries.hi) = q11EdgeS002G021082P06AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS002G021082P06AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_c549ccd10aa116cd : q11EdgeS002G021082P06AtanPositive.lo = N3.frac (288754197199133543986664366540880856906003276082727492396410440012195597289109541251030687296788602220621813055662864688916368629983774324502944019075540788636040062956659) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G021082P06AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_f500fda6440ad692 : q11EdgeS002G021082P06AtanPositive.hi = N3.frac (288754197199343586395361498304732378245039066055151453190903420028464323932210471238323586533874210165932923675066252949452121851600956533097182660662894782761386314959757) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G021082P06AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G021082P06AtanPositive_exact : atanP q11EdgeS002G021082P06AtanMagnitude = q11EdgeS002G021082P06AtanPositive := by
  refine q11AtanP082_exact q11EdgeS002G021082P06AtanMagnitude q11EdgeS002G021082P06AtanReduced q11EdgeS002G021082P06AtanShifted q11EdgeS002G021082P06AtanPositive
    q11EdgeS002G021082P06AtanReduced_exact q11EdgeS002G021082P06AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G021082P06AtanMagnitude = N3.frac (6997004476815157848921) (893182176650000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (893182176650000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 893182176649999999999 rfl
  have hInt7 : (1 : Int) * 893182176650000000000 < (6997004476815157848921 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6103822300165157848920 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS002G021082P06AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS002G021082P06AtanShifted.lo = N3.frac (25392029179515150177537448741596551228116382063320852578866296322916726427297979858227942344291637736479121635429939416944092080731333331084795253279835901761841108743283) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_2402c9d95786aa6f
  have hBridge24 : q11EdgeS002G021082P06AtanShifted.hi = N3.frac (25392029179725192585234622009810853935596018811097466342301885382127009511355704688213642505998498358353295803900029929277929539771706570233163999297600272337876491570061) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_f153a0ae657823b1
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt32 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt33 : ((157079632679489661923 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) - (25392029179725192585234622009810853935596018811097466342301885382127009511355704688213642505998498358353295803900029929277929539771706570233163999297600272337876491570061 : Int) * 100000000000000000000) * (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) = (288754197199133543986664366540880856906003276082727492396410440012195597289109541251030687296788602220621813055662864688916368629983774324502944019075540788636040062956659 : Int) * 100000000000000000000 * ((477313995361328125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G021082P06AtanShifted.hi) = N3.frac (288754197199133543986664366540880856906003276082727492396410440012195597289109541251030687296788602220621813055662864688916368629983774324502944019075540788636040062956659) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt42 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt43 : ((314159265358979323847 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) - (25392029179515150177537448741596551228116382063320852578866296322916726427297979858227942344291637736479121635429939416944092080731333331084795253279835901761841108743283 : Int) * 200000000000000000000) * (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) = (288754197199343586395361498304732378245039066055151453190903420028464323932210471238323586533874210165932923675066252949452121851600956533097182660662894782761386314959757 : Int) * 200000000000000000000 * ((477313995361328125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G021082P06AtanShifted.lo) = N3.frac (288754197199343586395361498304732378245039066055151453190903420028464323932210471238323586533874210165932923675066252949452121851600956533097182660662894782761386314959757) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS002G021082P06AtanPositive.lo = N3.frac (288754197199133543986664366540880856906003276082727492396410440012195597289109541251030687296788602220621813055662864688916368629983774324502944019075540788636040062956659) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_c549ccd10aa116cd
  have hBridge46 : q11EdgeS002G021082P06AtanPositive.hi = N3.frac (288754197199343586395361498304732378245039066055151453190903420028464323932210471238323586533874210165932923675066252949452121851600956533097182660662894782761386314959757) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_f500fda6440ad692
  have hInt47 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt48 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt49 : (288754197199133543986664366540880856906003276082727492396410440012195597289109541251030687296788602220621813055662864688916368629983774324502944019075540788636040062956659 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) = (288754197199133543986664366540880856906003276082727492396410440012195597289109541251030687296788602220621813055662864688916368629983774324502944019075540788636040062956659 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G021082P06AtanShifted.hi) = q11EdgeS002G021082P06AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt52 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt53 : (288754197199343586395361498304732378245039066055151453190903420028464323932210471238323586533874210165932923675066252949452121851600956533097182660662894782761386314959757 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) = (288754197199343586395361498304732378245039066055151453190903420028464323932210471238323586533874210165932923675066252949452121851600956533097182660662894782761386314959757 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G021082P06AtanShifted.lo) = q11EdgeS002G021082P06AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS002G021082P06AtanValue_exact : atanI q11EdgeS002G021082P06AtanArgument = q11EdgeS002G021082P06AtanValue := by
  refine q11AtanI082_exact q11EdgeS002G021082P06AtanArgument q11EdgeS002G021082P06AtanMagnitude q11EdgeS002G021082P06AtanPositive q11EdgeS002G021082P06AtanValue
    q11EdgeS002G021082P06AtanMagnitude_exact q11EdgeS002G021082P06AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G021082P06AtanArgument = N3.frac (6997004476815157848921) (893182176650000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (893182176650000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 893182176649999999999 rfl
  have hInt7 : (0 : Int) * 893182176650000000000 ≤ (6997004476815157848921 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6997004476815157848921 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS002G021082P06AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G021082P06AtanPositive.lo = N3.frac (288754197199133543986664366540880856906003276082727492396410440012195597289109541251030687296788602220621813055662864688916368629983774324502944019075540788636040062956659) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_c549ccd10aa116cd
  have hBridge10 : q11EdgeS002G021082P06AtanPositive.hi = N3.frac (288754197199343586395361498304732378245039066055151453190903420028464323932210471238323586533874210165932923675066252949452121851600956533097182660662894782761386314959757) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_f500fda6440ad692
  have hInt11 : 0 < ((477313995361328125 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt12 : (1587508875492 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) ≤ (288754197199133543986664366540880856906003276082727492396410440012195597289109541251030687296788602220621813055662864688916368629983774324502944019075540788636040062956659 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 28835412729059749307912718596689521056555094518120613168268276909943093498210067703092815511846506040312176243207482001383525466846872991373952270807172440225656428560384 rfl
  have hInt13 : (288754197199133543986664366540880856906003276082727492396410440012195597289109541251030687296788602220621813055662864688916368629983774324502944019075540788636040062956659 : Int) * 1099511627776 < ((1587508875492 : Int)+1) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 171156286398383977003317926332779885154923096893568098640372754551496721577539396984294474674813043600070976272154311887790453647071051718488221564456827559774343571439615 rfl
  have hBridge14 : (rdn q11EdgeS002G021082P06AtanPositive.lo) = N3.frac (1587508875492) 1099511627776 := root129_rdn_cert (1587508875492 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((477313995361328125 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt16 : ((1587508875494 : Int)-1) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) < (288754197199343586395361498304732378245039066055151453190903420028464323932210471238323586533874210165932923675066252949452121851600956533097182660662894782761386314959757 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 59787784290191228051422336324460717747004188644614575652293838647187009010287238870050863536764980278548060039240894658753627654767053788622417013037771359772639003410431 rfl
  have hInt17 : (288754197199343586395361498304732378245039066055151453190903420028464323932210471238323586533874210165932923675066252949452121851600956533097182660662894782761386314959757 : Int) * 1099511627776 ≤ (1587508875494 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 140203914837252498259808308605008688464474002767074136156347192814252806065462225817336426649894569361835092476120899230420351459150870921239756822226228640227360996589568 rfl
  have hBridge18 : (rup q11EdgeS002G021082P06AtanPositive.hi) = N3.frac (1587508875494) 1099511627776 := root129_rup_cert (1587508875494 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS002G021082P06AtanValue.lo = N3.frac (396877218873) (274877906944) := rfl
  have hBridge20 : q11EdgeS002G021082P06AtanValue.hi = N3.frac (793754437747) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1587508875492 : Int) * 274877906944 = (396877218873 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS002G021082P06AtanPositive.lo) = q11EdgeS002G021082P06AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1587508875494 : Int) * 549755813888 = (793754437747 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS002G021082P06AtanPositive.hi) = q11EdgeS002G021082P06AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS002G021082P06 : EV := ⟨⟨((-730468009487 : Rat) / 1099511627776), ((-182617002371 : Rat) / 274877906944)⟩, ⟨((371700230283 : Rat) / 1099511627776), ((92925057571 : Rat) / 274877906944)⟩, ⟨((396877218873 : Rat) / 274877906944), ((793754437747 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS002G021082P06AtU_exact : edge q11EdgeS002G021082P06U q11EdgeS002G021082Y = q11EdgeS002G021082P06 := by
  refine q11Edge082_exact q11EdgeS002G021082P06U q11EdgeS002G021082Y q11EdgeS002G021082P06LogArgument q11EdgeS002G021082P06AtanArgument q11EdgeS002G021082P06LogValue q11EdgeS002G021082P06AtanValue q11EdgeS002G021082P06
    q11EdgeS002G021082P06LogArgument_exact q11EdgeS002G021082P06AtanArgument_exact q11EdgeS002G021082P06LogValue_exact q11EdgeS002G021082P06AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G021082P06U = N3.frac (6997004476815157848921) (5030425598317546645000) := rfl
  have hBridge5 : q11EdgeS002G021082Y = N3.frac (178636435330000000) (1006085119663509329) := rfl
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
  have hInt17 : 0 < (5030425598317546645000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5030425598317546644999 rfl
  have hInt18 : (0 : Int) * 5030425598317546645000 ≤ (6997004476815157848921 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6997004476815157848921 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS002G021082P06U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1006085119663509329 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1006085119663509328 rfl
  have hInt22 : (0 : Int) * 1006085119663509329 ≤ (178636435330000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 178636435330000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS002G021082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS002G021082P06LogValue.lo = N3.frac (371700230283) (549755813888) := rfl
  have hBridge25 : q11EdgeS002G021082P06LogValue.hi = N3.frac (92925057571) (137438953472) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (371700230283 : Int) * (1099511627776 : Int) = (371700230283 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G021082P06LogValue.lo) = N3.frac (371700230283) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (92925057571 : Int) * (274877906944 : Int) = (92925057571 : Int) * 2 * 137438953472 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G021082P06LogValue.hi) = N3.frac (92925057571) (274877906944) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS002G021082P06AtanValue.lo = N3.frac (396877218873) (274877906944) := rfl
  have hBridge37 : q11EdgeS002G021082P06AtanValue.hi = N3.frac (793754437747) (549755813888) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((371700230283 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-727811397493 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G021082P06LogValue.lo) - (1 : Rat)) = N3.frac (-727811397493) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5030425598317546645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (5531011438012184438586757611520000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (6997004476815157848921 : Int) * (-727811397493 : Int) * (5531011438012184438586757611520000 : Int) = (-5092499606535617351868580772155053 : Int) * 5030425598317546645000 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS002G021082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G021082P06LogValue.lo) - (1 : Rat))) = N3.frac (-5092499606535617351868580772155053) (5531011438012184438586757611520000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1006085119663509329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (2160551342973509546322952192 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (178636435330000000 : Int) * (396877218873 : Int) * (2160551342973509546322952192 : Int) = (553880715962163437367890625 : Int) * 1006085119663509329 * 274877906944 := rfl
  have hBridge52 : (q11EdgeS002G021082Y * q11EdgeS002G021082P06AtanValue.lo) = N3.frac (553880715962163437367890625) (2160551342973509546322952192) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (5531011438012184438586757611520000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2160551342973509546322952192 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (5531011438012184438586757611520000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-5092499606535617351868580772155053 : Int) * 2160551342973509546322952192 + (553880715962163437367890625 : Int) * 5531011438012184438586757611520000) * (5531011438012184438586757611520000 : Int) = (-3674564973672478952206780772155053 : Int) * 5531011438012184438586757611520000 * 2160551342973509546322952192 := rfl
  have hBridge57 : ((q11EdgeS002G021082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G021082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS002G021082Y * q11EdgeS002G021082P06AtanValue.lo)) = N3.frac (-3674564973672478952206780772155053) (5531011438012184438586757611520000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((92925057571 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (-181952849373 : Int) * 274877906944 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G021082P06LogValue.hi) - (1 : Rat)) = N3.frac (-181952849373) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5030425598317546645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (1382752859503046109646689402880000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (6997004476815157848921 : Int) * (-181952849373 : Int) * (1382752859503046109646689402880000 : Int) = (-1273124901632155086847941403576533 : Int) * 5030425598317546645000 * 274877906944 := rfl
  have hBridge67 : (q11EdgeS002G021082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G021082P06LogValue.hi) - (1 : Rat))) = N3.frac (-1273124901632155086847941403576533) (1382752859503046109646689402880000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1006085119663509329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (4321102685947019092645904384 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (178636435330000000 : Int) * (793754437747 : Int) * (4321102685947019092645904384 : Int) = (1107761431925722471886796875 : Int) * 1006085119663509329 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS002G021082Y * q11EdgeS002G021082P06AtanValue.hi) = N3.frac (1107761431925722471886796875) (4321102685947019092645904384) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (1382752859503046109646689402880000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (4321102685947019092645904384 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1382752859503046109646689402880000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-1273124901632155086847941403576533 : Int) * 4321102685947019092645904384 + (1107761431925722471886796875 : Int) * 1382752859503046109646689402880000) * (1382752859503046109646689402880000 : Int) = (-918641243415923895844166403576533 : Int) * 1382752859503046109646689402880000 * 4321102685947019092645904384 := rfl
  have hBridge77 : ((q11EdgeS002G021082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G021082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS002G021082Y * q11EdgeS002G021082P06AtanValue.hi)) = N3.frac (-918641243415923895844166403576533) (1382752859503046109646689402880000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (5531011438012184438586757611520000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-730468009487 : Int) * 5531011438012184438586757611520000 ≤ (-3674564973672478952206780772155053 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3287937473208993707380320996687872 rfl
  have hInt80 : (-3674564973672478952206780772155053 : Int) * 1099511627776 < ((-730468009487 : Int)+1) * 5531011438012184438586757611520000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2243073964803190731206436614832127 rfl
  have hBridge81 : (rdn ((q11EdgeS002G021082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G021082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS002G021082Y * q11EdgeS002G021082P06AtanValue.lo))) = N3.frac (-730468009487) 1099511627776 := root129_rdn_cert (-730468009487 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (1382752859503046109646689402880000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-730468009484 : Int)-1) * 1382752859503046109646689402880000 < (-918641243415923895844166403576533 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 470832689235380711551279292219391 rfl
  have hInt84 : (-918641243415923895844166403576533 : Int) * 1099511627776 ≤ (-730468009484 : Int) * 1382752859503046109646689402880000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 911920170267665398095410110660608 rfl
  have hBridge85 : (rup ((q11EdgeS002G021082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G021082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS002G021082Y * q11EdgeS002G021082P06AtanValue.hi))) = N3.frac (-730468009484) 1099511627776 := root129_rup_cert (-730468009484 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS002G021082P06.g.lo = N3.frac (-730468009487) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-730468009487 : Int) * 1099511627776 = (-730468009487 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS002G021082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G021082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS002G021082Y * q11EdgeS002G021082P06AtanValue.lo))) = q11EdgeS002G021082P06.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS002G021082P06.g.hi = N3.frac (-182617002371) (274877906944) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-730468009484 : Int) * 274877906944 = (-182617002371 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS002G021082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G021082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS002G021082Y * q11EdgeS002G021082P06AtanValue.hi))) = q11EdgeS002G021082P06.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS002G021082P06.l.lo = N3.frac (371700230283) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (371700230283 : Int) * 1099511627776 = (371700230283 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G021082P06LogValue.lo) = q11EdgeS002G021082P06.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS002G021082P06.l.hi = N3.frac (92925057571) (274877906944) := rfl
  have hInt102 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (92925057571 : Int) * 274877906944 = (92925057571 : Int) * 274877906944 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G021082P06LogValue.hi) = q11EdgeS002G021082P06.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS002G021082P06.a.lo = N3.frac (396877218873) (274877906944) := rfl
  have hInt107 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (396877218873 : Int) * 274877906944 = (396877218873 : Int) * 274877906944 := rfl
  have hBridge110 : q11EdgeS002G021082P06AtanValue.lo = q11EdgeS002G021082P06.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS002G021082P06.a.hi = N3.frac (793754437747) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (793754437747 : Int) * 549755813888 = (793754437747 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS002G021082P06AtanValue.hi = q11EdgeS002G021082P06.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS002G021082P06_exact : edge (q11EdgeS002G021082X - pinnedEdge 6) q11EdgeS002G021082Y = q11EdgeS002G021082P06 := by
  rw [q11EdgeS002G021082P06U_exact]
  exact q11EdgeS002G021082P06AtU_exact

end Li2Lean.P0.Q11Data
end
