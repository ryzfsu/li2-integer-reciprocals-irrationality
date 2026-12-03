/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S002G036.Coordinates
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
def q11EdgeS002G036082P06U : Rat := ((6985837316107022805849 : Rat) / 5040134484344442005000)
def q11EdgeS002G036082P06LogArgument : Rat := ((49854269253866813269639888403539792748610801 : Rat) / 25402955620278014310395841134808420025000000)
def q11EdgeS002G036082P06AtanArgument : Rat := ((2328612438702340935283 : Rat) / 341946429650000000000)
theorem q11EdgeS002G036082P06U_exact : q11EdgeS002G036082X - pinnedEdge 6 = q11EdgeS002G036082P06U := by
  have hBridge1 : q11EdgeS002G036082X = N3.frac (12025971800451464810849) (5040134484344442005000) := rfl
  have hBridge2 : pinnedEdge 6 = N3.frac (32) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5040134484344442005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5040134484344442005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12025971800451464810849 : Int) * 32 - (32 : Int) * 5040134484344442005000) * (5040134484344442005000 : Int) = (6985837316107022805849 : Int) * 5040134484344442005000 * 32 := rfl
  have hBridge7 : (q11EdgeS002G036082X - pinnedEdge 6) = N3.frac (6985837316107022805849) (5040134484344442005000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS002G036082P06U = N3.frac (6985837316107022805849) (5040134484344442005000) := rfl
  have hInt9 : (5040134484344442005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5040134484344442005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (6985837316107022805849 : Int) * 5040134484344442005000 = (6985837316107022805849 : Int) * 5040134484344442005000 := rfl
  have hBridge12 : (q11EdgeS002G036082X - pinnedEdge 6) = q11EdgeS002G036082P06U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS002G036082P06LogArgument_exact : q11EdgeS002G036082P06U ^ 2 + q11EdgeS002G036082Y ^ 2 = q11EdgeS002G036082P06LogArgument := by
  have hBridge1 : q11EdgeS002G036082P06U = N3.frac (6985837316107022805849) (5040134484344442005000) := rfl
  have hInt2 : (5040134484344442005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5040134484344442005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (25402955620278014310395841134808420025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (6985837316107022805849 : Int) * (6985837316107022805849 : Int) * (25402955620278014310395841134808420025000000 : Int) = (48801923007113371677537388403539792748610801 : Int) * 5040134484344442005000 * 5040134484344442005000 := rfl
  have hBridge6 : (q11EdgeS002G036082P06U * q11EdgeS002G036082P06U) = N3.frac (48801923007113371677537388403539792748610801) (25402955620278014310395841134808420025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G036082P06U ^ 2) = (q11EdgeS002G036082P06U * q11EdgeS002G036082P06U) := pow_two q11EdgeS002G036082P06U
  have hBridge8 : (q11EdgeS002G036082P06U ^ 2) = N3.frac (48801923007113371677537388403539792748610801) (25402955620278014310395841134808420025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G036082Y = N3.frac (205167857790000000) (1008026896868888401) := rfl
  have hInt10 : (1008026896868888401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1008026896868888401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1016118224811120572415833645392336801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (205167857790000000 : Int) * (205167857790000000 : Int) * (1016118224811120572415833645392336801 : Int) = (42093849870137663684100000000000000 : Int) * 1008026896868888401 * 1008026896868888401 := rfl
  have hBridge14 : (q11EdgeS002G036082Y * q11EdgeS002G036082Y) = N3.frac (42093849870137663684100000000000000) (1016118224811120572415833645392336801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS002G036082Y ^ 2) = (q11EdgeS002G036082Y * q11EdgeS002G036082Y) := pow_two q11EdgeS002G036082Y
  have hBridge16 : (q11EdgeS002G036082Y ^ 2) = N3.frac (42093849870137663684100000000000000) (1016118224811120572415833645392336801) := hBridge15.trans hBridge14
  have hInt17 : (25402955620278014310395841134808420025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1016118224811120572415833645392336801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (25402955620278014310395841134808420025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((48801923007113371677537388403539792748610801 : Int) * 1016118224811120572415833645392336801 + (42093849870137663684100000000000000 : Int) * 25402955620278014310395841134808420025000000) * (25402955620278014310395841134808420025000000 : Int) = (49854269253866813269639888403539792748610801 : Int) * 25402955620278014310395841134808420025000000 * 1016118224811120572415833645392336801 := rfl
  have hBridge21 : ((q11EdgeS002G036082P06U ^ 2) + (q11EdgeS002G036082Y ^ 2)) = N3.frac (49854269253866813269639888403539792748610801) (25402955620278014310395841134808420025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS002G036082P06LogArgument = N3.frac (49854269253866813269639888403539792748610801) (25402955620278014310395841134808420025000000) := rfl
  have hInt23 : (25402955620278014310395841134808420025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (25402955620278014310395841134808420025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (49854269253866813269639888403539792748610801 : Int) * 25402955620278014310395841134808420025000000 = (49854269253866813269639888403539792748610801 : Int) * 25402955620278014310395841134808420025000000 := rfl
  have hBridge26 : ((q11EdgeS002G036082P06U ^ 2) + (q11EdgeS002G036082Y ^ 2)) = q11EdgeS002G036082P06LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS002G036082P06AtanArgument_exact : q11EdgeS002G036082P06U / q11EdgeS002G036082Y = q11EdgeS002G036082P06AtanArgument := by
  have hBridge1 : q11EdgeS002G036082P06U = N3.frac (6985837316107022805849) (5040134484344442005000) := rfl
  have hBridge2 : q11EdgeS002G036082Y = N3.frac (205167857790000000) (1008026896868888401) := rfl
  have hInt3 : (5040134484344442005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1008026896868888401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (341946429650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (205167857790000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (6985837316107022805849 : Int) * 1008026896868888401 * (341946429650000000000 : Int) = (2328612438702340935283 : Int) * 5040134484344442005000 * (205167857790000000 : Int) := rfl
  have hBridge8 : (q11EdgeS002G036082P06U / q11EdgeS002G036082Y) = N3.frac (2328612438702340935283) (341946429650000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS002G036082P06AtanArgument = N3.frac (2328612438702340935283) (341946429650000000000) := rfl
  have hInt10 : (341946429650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (341946429650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (2328612438702340935283 : Int) * 341946429650000000000 = (2328612438702340935283 : Int) * 341946429650000000000 := rfl
  have hBridge13 : (q11EdgeS002G036082P06U / q11EdgeS002G036082Y) = q11EdgeS002G036082P06AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS002G036082P06LogK : Int := 1
def q11EdgeS002G036082P06LogDown : Rat := ((67432297001 : Rat) / 68719476736)
def q11EdgeS002G036082P06LogUp : Rat := ((1078916752017 : Rat) / 1099511627776)
def q11EdgeS002G036082P06LogY : Rat := ((-1287179735 : Rat) / 136151773737)
theorem q11EdgeS002G036082P06LogK_exact : logRed q11EdgeS002G036082P06LogArgument = q11EdgeS002G036082P06LogK := by
  have hBridge1 : q11EdgeS002G036082P06LogArgument = N3.frac (49854269253866813269639888403539792748610801) (25402955620278014310395841134808420025000000) := rfl
  have hInt2 : (25402955620278014310395841134808420025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (2572804675309620789166079941016453491029201 : Int) * 49854269253866813269639888403539792748610801 + (-5049227300074677678443304789195061234177139 : Int) * 25402955620278014310395841134808420025000000 = 1 := rfl
  have hBridge4 : q11EdgeS002G036082P06LogArgument.num = (49854269253866813269639888403539792748610801 : Int) ∧ q11EdgeS002G036082P06LogArgument.den = (25402955620278014310395841134808420025000000 : Nat) := N3.canonical hInt2 (2572804675309620789166079941016453491029201) (-5049227300074677678443304789195061234177139) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 145 ≤ 49854269253866813269639888403539792748610801 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (49854269253866813269639888403539792748610801 : Nat) < 2 ^ (145 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 49854269253866813269639888403539792748610801 = 145 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 25402955620278014310395841134808420025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (25402955620278014310395841134808420025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 25402955620278014310395841134808420025000000 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (25402955620278014310395841134808420025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (50805911240556028620791682269616840050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (49854269253866813269639888403539792748610801 : Int) * 1 * (50805911240556028620791682269616840050000000 : Int) = (49854269253866813269639888403539792748610801 : Int) * 25402955620278014310395841134808420025000000 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS002G036082P06LogArgument / pow2z (1 : Int)) = N3.frac (49854269253866813269639888403539792748610801) (50805911240556028620791682269616840050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (50805911240556028620791682269616840050000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 50805911240556028620791682269616840049999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (49854269253866813269639888403539792748610801 : Int) * 3 ≤ (4 : Int) * 50805911240556028620791682269616840050000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 53660837200623674674247063867847981954167597 rfl
  have hBridge42 : (q11EdgeS002G036082P06LogArgument / pow2z (1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (50805911240556028620791682269616840050000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 50805911240556028620791682269616840049999999 rfl
  have hInt45 : (2 : Int) * 50805911240556028620791682269616840050000000 ≤ (49854269253866813269639888403539792748610801 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 47950985280488382567336300671385698145832403 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS002G036082P06LogArgument / pow2z (1 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (145 : Int) - 144 = 1 := rfl
  have he : (Nat.log2 q11EdgeS002G036082P06LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS002G036082P06LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 49854269253866813269639888403539792748610801 : Int) - (Nat.log2 25402955620278014310395841134808420025000000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS002G036082P06LogArgument (1) he hBridge42 hBridge46
theorem q11EdgeS002G036082P06LogDown_exact : rdn (q11EdgeS002G036082P06LogArgument / pow2z q11EdgeS002G036082P06LogK) = q11EdgeS002G036082P06LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G036082P06LogK = pow2z (1 : Int) := by simp only [q11EdgeS002G036082P06LogK]
  have hBridge8 : pow2z q11EdgeS002G036082P06LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G036082P06LogArgument = N3.frac (49854269253866813269639888403539792748610801) (25402955620278014310395841134808420025000000) := rfl
  have hInt10 : (25402955620278014310395841134808420025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (50805911240556028620791682269616840050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (49854269253866813269639888403539792748610801 : Int) * 1 * (50805911240556028620791682269616840050000000 : Int) = (49854269253866813269639888403539792748610801 : Int) * 25402955620278014310395841134808420025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS002G036082P06LogArgument / pow2z q11EdgeS002G036082P06LogK) = N3.frac (49854269253866813269639888403539792748610801) (50805911240556028620791682269616840050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (50805911240556028620791682269616840050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1078916752016 : Int) * 50805911240556028620791682269616840050000000 ≤ (49854269253866813269639888403539792748610801 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 28193186995092539031367217851355929405208576 rfl
  have hInt18 : (49854269253866813269639888403539792748610801 : Int) * 1099511627776 < ((1078916752016 : Int)+1) * 50805911240556028620791682269616840050000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 22612724245463489589424464418260910644791423 rfl
  have hBridge19 : (rdn (q11EdgeS002G036082P06LogArgument / pow2z q11EdgeS002G036082P06LogK)) = N3.frac (1078916752016) 1099511627776 := root129_rdn_cert (1078916752016 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G036082P06LogDown = N3.frac (67432297001) (68719476736) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1078916752016 : Int) * 68719476736 = (67432297001 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS002G036082P06LogArgument / pow2z q11EdgeS002G036082P06LogK)) = q11EdgeS002G036082P06LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G036082P06LogUp_exact : rup (q11EdgeS002G036082P06LogArgument / pow2z q11EdgeS002G036082P06LogK) = q11EdgeS002G036082P06LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G036082P06LogK = pow2z (1 : Int) := by simp only [q11EdgeS002G036082P06LogK]
  have hBridge8 : pow2z q11EdgeS002G036082P06LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G036082P06LogArgument = N3.frac (49854269253866813269639888403539792748610801) (25402955620278014310395841134808420025000000) := rfl
  have hInt10 : (25402955620278014310395841134808420025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (50805911240556028620791682269616840050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (49854269253866813269639888403539792748610801 : Int) * 1 * (50805911240556028620791682269616840050000000 : Int) = (49854269253866813269639888403539792748610801 : Int) * 25402955620278014310395841134808420025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS002G036082P06LogArgument / pow2z q11EdgeS002G036082P06LogK) = N3.frac (49854269253866813269639888403539792748610801) (50805911240556028620791682269616840050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (50805911240556028620791682269616840050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1078916752017 : Int)-1) * 50805911240556028620791682269616840050000000 < (49854269253866813269639888403539792748610801 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 28193186995092539031367217851355929405208575 rfl
  have hInt18 : (49854269253866813269639888403539792748610801 : Int) * 1099511627776 ≤ (1078916752017 : Int) * 50805911240556028620791682269616840050000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 22612724245463489589424464418260910644791424 rfl
  have hBridge19 : (rup (q11EdgeS002G036082P06LogArgument / pow2z q11EdgeS002G036082P06LogK)) = N3.frac (1078916752017) 1099511627776 := root129_rup_cert (1078916752017 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G036082P06LogUp = N3.frac (1078916752017) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1078916752017 : Int) * 1099511627776 = (1078916752017 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS002G036082P06LogArgument / pow2z q11EdgeS002G036082P06LogK)) = q11EdgeS002G036082P06LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G036082P06LogY_exact : logCoordinate q11EdgeS002G036082P06LogDown = q11EdgeS002G036082P06LogY := by
  have hBridge1 : q11EdgeS002G036082P06LogDown = N3.frac (67432297001) (68719476736) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((67432297001 : Int) * 1 - (1 : Int) * 68719476736) * (68719476736 : Int) = (-1287179735 : Int) * 68719476736 * 1 := rfl
  have hBridge7 : (q11EdgeS002G036082P06LogDown - (1 : Rat)) = N3.frac (-1287179735) (68719476736) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((67432297001 : Int) * 1 + (1 : Int) * 68719476736) * (68719476736 : Int) = (136151773737 : Int) * 68719476736 * 1 := rfl
  have hBridge13 : (q11EdgeS002G036082P06LogDown + (1 : Rat)) = N3.frac (136151773737) (68719476736) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (136151773737 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (136151773737 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-1287179735 : Int) * 68719476736 * (136151773737 : Int) = (-1287179735 : Int) * 68719476736 * (136151773737 : Int) := rfl
  have hBridge19 : ((q11EdgeS002G036082P06LogDown - (1 : Rat)) / (q11EdgeS002G036082P06LogDown + (1 : Rat))) = N3.frac (-1287179735) (136151773737) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS002G036082P06LogDown = ((q11EdgeS002G036082P06LogDown - (1 : Rat)) / (q11EdgeS002G036082P06LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS002G036082P06LogDown = N3.frac (-1287179735) (136151773737) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS002G036082P06LogY = N3.frac (-1287179735) (136151773737) := rfl
  have hInt23 : (136151773737 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (136151773737 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-1287179735 : Int) * 136151773737 = (-1287179735 : Int) * 136151773737 := rfl
  have hBridge26 : logCoordinate q11EdgeS002G036082P06LogDown = q11EdgeS002G036082P06LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS002G036082P06LogH0 : Rat := ((8026337274118432081705148249729324804726146114035935226985888900225175892256240384626758165865699498794742129388 : Rat) / 8026098141795663723289690201717034455208650148178984297667045607333518911407609752158118349379740123188975795113)
def q11EdgeS002G036082P06LogH1 : Rat := ((144331091124218701996685550212500942948446597821517412354203482332378567479462055504656019 : Rat) / 432970053030403361686809886647140936299554225393861156035485876353542107103366323191085977)
def q11EdgeS002G036082P06LogH2 : Rat := ((23358178816495802186999386453375946759197814939522886124273037559008 : Rat) / 116783437922931716513314689097045957316361392637716260634195498133165)
def q11EdgeS002G036082P06LogH3 : Rat := ((180010068166269580552823303223184675292681851 : Rat) / 1259982881277154095625693607466330588181608057)
def q11EdgeS002G036082P06LogH4 : Rat := ((7552787847928719423292 : Rat) / 67970120136347890798953)
def q11EdgeS002G036082P06LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G036082P06LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G036082P06LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G036082P06LogP1 : Rat := ((1656831670194670225 : Rat) / 18537305491731242945169)
def q11EdgeS002G036082P06LogP2 : Rat := ((2745091183360060488009947996501550625 : Rat) / 343631694893769298807007347490817433140438561)
def q11EdgeS002G036082P06LogP3 : Rat := ((4548154010163112747960756346871324658325549823017640625 : Rat) / 6370005704887184537089892132566143126346985052966341489137936261809)
def q11EdgeS002G036082P06LogP4 : Rat := ((7535525604961137231095214477995804837981318934222804863474148029437890625 : Rat) / 118082741735564553187311787267402073536242061471053042555132511732784211028190815415750721)
def q11EdgeS002G036082P06LogP5 : Rat := ((12485097473862463748705705833619149981561368955456901836755908304344396164070074541494140625 : Rat) / 2188935856853362833624460964104645760511450040412450263000103347454596066747529932406759549830838215415175216849)
def q11EdgeS002G036082P06LogP6 : Rat := ((20685704900162803897466272371858841621345244625175111829085168996617980091343907678356879633693029941650390625 : Rat) / 40576972680295276740313521293233517933250728159541728732374214118149488742850063674044389743124987721450287144402232199523840991952481)
theorem q11EdgeS002G036082P06LogH6_exact : hsum (q11EdgeS002G036082P06LogY ^ 2) 6 0 = q11EdgeS002G036082P06LogH6 := by
  have hBridge1 : q11EdgeS002G036082P06LogY = N3.frac (-1287179735) (136151773737) := rfl
  have hInt2 : (136151773737 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (136151773737 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (18537305491731242945169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-1287179735 : Int) * (-1287179735 : Int) * (18537305491731242945169 : Int) = (1656831670194670225 : Int) * 136151773737 * 136151773737 := rfl
  have hBridge6 : (q11EdgeS002G036082P06LogY * q11EdgeS002G036082P06LogY) = N3.frac (1656831670194670225) (18537305491731242945169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G036082P06LogY ^ 2) = (q11EdgeS002G036082P06LogY * q11EdgeS002G036082P06LogY) := pow_two q11EdgeS002G036082P06LogY
  have hBridge8 : (q11EdgeS002G036082P06LogY ^ 2) = N3.frac (1656831670194670225) (18537305491731242945169) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G036082P06LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS002G036082P06LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS002G036082P06LogH5_exact : hsum (q11EdgeS002G036082P06LogY ^ 2) 5 1 = q11EdgeS002G036082P06LogH5 := by
  have hBridge1 : q11EdgeS002G036082P06LogY = N3.frac (-1287179735) (136151773737) := rfl
  have hInt2 : (136151773737 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (136151773737 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (18537305491731242945169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-1287179735 : Int) * (-1287179735 : Int) * (18537305491731242945169 : Int) = (1656831670194670225 : Int) * 136151773737 * 136151773737 := rfl
  have hBridge6 : (q11EdgeS002G036082P06LogY * q11EdgeS002G036082P06LogY) = N3.frac (1656831670194670225) (18537305491731242945169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G036082P06LogY ^ 2) = (q11EdgeS002G036082P06LogY * q11EdgeS002G036082P06LogY) := pow_two q11EdgeS002G036082P06LogY
  have hBridge8 : (q11EdgeS002G036082P06LogY ^ 2) = N3.frac (1656831670194670225) (18537305491731242945169) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G036082P06LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G036082P06LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (18537305491731242945169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1656831670194670225 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 18537305491731242945169 * 1 := rfl
  have hBridge23 : ((q11EdgeS002G036082P06LogY ^ 2) * q11EdgeS002G036082P06LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G036082P06LogY ^ 2) * q11EdgeS002G036082P06LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G036082P06LogY ^ 2) * q11EdgeS002G036082P06LogH6)) = q11EdgeS002G036082P06LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G036082P06LogY ^ 2) 5 0 q11EdgeS002G036082P06LogH6 q11EdgeS002G036082P06LogH5 q11EdgeS002G036082P06LogH6_exact hBridge32
theorem q11EdgeS002G036082P06LogH4_exact : hsum (q11EdgeS002G036082P06LogY ^ 2) 4 2 = q11EdgeS002G036082P06LogH4 := by
  have hBridge1 : q11EdgeS002G036082P06LogY = N3.frac (-1287179735) (136151773737) := rfl
  have hInt2 : (136151773737 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (136151773737 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (18537305491731242945169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-1287179735 : Int) * (-1287179735 : Int) * (18537305491731242945169 : Int) = (1656831670194670225 : Int) * 136151773737 * 136151773737 := rfl
  have hBridge6 : (q11EdgeS002G036082P06LogY * q11EdgeS002G036082P06LogY) = N3.frac (1656831670194670225) (18537305491731242945169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G036082P06LogY ^ 2) = (q11EdgeS002G036082P06LogY * q11EdgeS002G036082P06LogY) := pow_two q11EdgeS002G036082P06LogY
  have hBridge8 : (q11EdgeS002G036082P06LogY ^ 2) = N3.frac (1656831670194670225) (18537305491731242945169) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G036082P06LogH4 = N3.frac (7552787847928719423292) (67970120136347890798953) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G036082P06LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (18537305491731242945169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (203910360409043672396859 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1656831670194670225 : Int) * (1 : Int) * (203910360409043672396859 : Int) = (1656831670194670225 : Int) * 18537305491731242945169 * 11 := rfl
  have hBridge23 : ((q11EdgeS002G036082P06LogY ^ 2) * q11EdgeS002G036082P06LogH5) = N3.frac (1656831670194670225) (203910360409043672396859) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (203910360409043672396859 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (67970120136347890798953 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 203910360409043672396859 + (1656831670194670225 : Int) * 9) * (67970120136347890798953 : Int) = (7552787847928719423292 : Int) * 9 * 203910360409043672396859 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G036082P06LogY ^ 2) * q11EdgeS002G036082P06LogH5)) = N3.frac (7552787847928719423292) (67970120136347890798953) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (67970120136347890798953 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (67970120136347890798953 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (7552787847928719423292 : Int) * 67970120136347890798953 = (7552787847928719423292 : Int) * 67970120136347890798953 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G036082P06LogY ^ 2) * q11EdgeS002G036082P06LogH5)) = q11EdgeS002G036082P06LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G036082P06LogY ^ 2) 4 1 q11EdgeS002G036082P06LogH5 q11EdgeS002G036082P06LogH4 q11EdgeS002G036082P06LogH5_exact hBridge32
theorem q11EdgeS002G036082P06LogH3_exact : hsum (q11EdgeS002G036082P06LogY ^ 2) 3 3 = q11EdgeS002G036082P06LogH3 := by
  have hBridge1 : q11EdgeS002G036082P06LogY = N3.frac (-1287179735) (136151773737) := rfl
  have hInt2 : (136151773737 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (136151773737 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (18537305491731242945169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-1287179735 : Int) * (-1287179735 : Int) * (18537305491731242945169 : Int) = (1656831670194670225 : Int) * 136151773737 * 136151773737 := rfl
  have hBridge6 : (q11EdgeS002G036082P06LogY * q11EdgeS002G036082P06LogY) = N3.frac (1656831670194670225) (18537305491731242945169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G036082P06LogY ^ 2) = (q11EdgeS002G036082P06LogY * q11EdgeS002G036082P06LogY) := pow_two q11EdgeS002G036082P06LogY
  have hBridge8 : (q11EdgeS002G036082P06LogY ^ 2) = N3.frac (1656831670194670225) (18537305491731242945169) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G036082P06LogH3 = N3.frac (180010068166269580552823303223184675292681851) (1259982881277154095625693607466330588181608057) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G036082P06LogH4 = N3.frac (7552787847928719423292) (67970120136347890798953) := rfl
  have hInt19 : (18537305491731242945169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (67970120136347890798953 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1259982881277154095625693607466330588181608057 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1656831670194670225 : Int) * (7552787847928719423292 : Int) * (1259982881277154095625693607466330588181608057 : Int) = (12513698104709749152787870851734123880700 : Int) * 18537305491731242945169 * 67970120136347890798953 := rfl
  have hBridge23 : ((q11EdgeS002G036082P06LogY ^ 2) * q11EdgeS002G036082P06LogH4) = N3.frac (12513698104709749152787870851734123880700) (1259982881277154095625693607466330588181608057) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1259982881277154095625693607466330588181608057 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1259982881277154095625693607466330588181608057 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1259982881277154095625693607466330588181608057 + (12513698104709749152787870851734123880700 : Int) * 7) * (1259982881277154095625693607466330588181608057 : Int) = (180010068166269580552823303223184675292681851 : Int) * 7 * 1259982881277154095625693607466330588181608057 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G036082P06LogY ^ 2) * q11EdgeS002G036082P06LogH4)) = N3.frac (180010068166269580552823303223184675292681851) (1259982881277154095625693607466330588181608057) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1259982881277154095625693607466330588181608057 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1259982881277154095625693607466330588181608057 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (180010068166269580552823303223184675292681851 : Int) * 1259982881277154095625693607466330588181608057 = (180010068166269580552823303223184675292681851 : Int) * 1259982881277154095625693607466330588181608057 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G036082P06LogY ^ 2) * q11EdgeS002G036082P06LogH4)) = q11EdgeS002G036082P06LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G036082P06LogY ^ 2) 3 2 q11EdgeS002G036082P06LogH4 q11EdgeS002G036082P06LogH3 q11EdgeS002G036082P06LogH4_exact hBridge32
theorem q11EdgeS002G036082P06LogH2_exact : hsum (q11EdgeS002G036082P06LogY ^ 2) 2 4 = q11EdgeS002G036082P06LogH2 := by
  have hBridge1 : q11EdgeS002G036082P06LogY = N3.frac (-1287179735) (136151773737) := rfl
  have hInt2 : (136151773737 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (136151773737 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (18537305491731242945169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-1287179735 : Int) * (-1287179735 : Int) * (18537305491731242945169 : Int) = (1656831670194670225 : Int) * 136151773737 * 136151773737 := rfl
  have hBridge6 : (q11EdgeS002G036082P06LogY * q11EdgeS002G036082P06LogY) = N3.frac (1656831670194670225) (18537305491731242945169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G036082P06LogY ^ 2) = (q11EdgeS002G036082P06LogY * q11EdgeS002G036082P06LogY) := pow_two q11EdgeS002G036082P06LogY
  have hBridge8 : (q11EdgeS002G036082P06LogY ^ 2) = N3.frac (1656831670194670225) (18537305491731242945169) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G036082P06LogH2 = N3.frac (23358178816495802186999386453375946759197814939522886124273037559008) (116783437922931716513314689097045957316361392637716260634195498133165) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G036082P06LogH3 = N3.frac (180010068166269580552823303223184675292681851) (1259982881277154095625693607466330588181608057) := rfl
  have hInt19 : (18537305491731242945169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1259982881277154095625693607466330588181608057 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (23356687584586343302662937819409191463272278527543252126839099626633 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1656831670194670225 : Int) * (180010068166269580552823303223184675292681851 : Int) * (23356687584586343302662937819409191463272278527543252126839099626633 : Int) = (298246381891776867289726793351059185107282395926799486787586475 : Int) * 18537305491731242945169 * 1259982881277154095625693607466330588181608057 := rfl
  have hBridge23 : ((q11EdgeS002G036082P06LogY ^ 2) * q11EdgeS002G036082P06LogH3) = N3.frac (298246381891776867289726793351059185107282395926799486787586475) (23356687584586343302662937819409191463272278527543252126839099626633) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (23356687584586343302662937819409191463272278527543252126839099626633 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (116783437922931716513314689097045957316361392637716260634195498133165 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 23356687584586343302662937819409191463272278527543252126839099626633 + (298246381891776867289726793351059185107282395926799486787586475 : Int) * 5) * (116783437922931716513314689097045957316361392637716260634195498133165 : Int) = (23358178816495802186999386453375946759197814939522886124273037559008 : Int) * 5 * 23356687584586343302662937819409191463272278527543252126839099626633 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G036082P06LogY ^ 2) * q11EdgeS002G036082P06LogH3)) = N3.frac (23358178816495802186999386453375946759197814939522886124273037559008) (116783437922931716513314689097045957316361392637716260634195498133165) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (116783437922931716513314689097045957316361392637716260634195498133165 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (116783437922931716513314689097045957316361392637716260634195498133165 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (23358178816495802186999386453375946759197814939522886124273037559008 : Int) * 116783437922931716513314689097045957316361392637716260634195498133165 = (23358178816495802186999386453375946759197814939522886124273037559008 : Int) * 116783437922931716513314689097045957316361392637716260634195498133165 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G036082P06LogY ^ 2) * q11EdgeS002G036082P06LogH3)) = q11EdgeS002G036082P06LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G036082P06LogY ^ 2) 2 3 q11EdgeS002G036082P06LogH3 q11EdgeS002G036082P06LogH2 q11EdgeS002G036082P06LogH3_exact hBridge32
theorem q11EdgeS002G036082P06LogH1_exact : hsum (q11EdgeS002G036082P06LogY ^ 2) 1 5 = q11EdgeS002G036082P06LogH1 := by
  have hBridge1 : q11EdgeS002G036082P06LogY = N3.frac (-1287179735) (136151773737) := rfl
  have hInt2 : (136151773737 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (136151773737 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (18537305491731242945169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-1287179735 : Int) * (-1287179735 : Int) * (18537305491731242945169 : Int) = (1656831670194670225 : Int) * 136151773737 * 136151773737 := rfl
  have hBridge6 : (q11EdgeS002G036082P06LogY * q11EdgeS002G036082P06LogY) = N3.frac (1656831670194670225) (18537305491731242945169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G036082P06LogY ^ 2) = (q11EdgeS002G036082P06LogY * q11EdgeS002G036082P06LogY) := pow_two q11EdgeS002G036082P06LogY
  have hBridge8 : (q11EdgeS002G036082P06LogY ^ 2) = N3.frac (1656831670194670225) (18537305491731242945169) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G036082P06LogH1 = N3.frac (144331091124218701996685550212500942948446597821517412354203482332378567479462055504656019) (432970053030403361686809886647140936299554225393861156035485876353542107103366323191085977) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G036082P06LogH2 = N3.frac (23358178816495802186999386453375946759197814939522886124273037559008) (116783437922931716513314689097045957316361392637716260634195498133165) := rfl
  have hInt19 : (18537305491731242945169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (116783437922931716513314689097045957316361392637716260634195498133165 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (432970053030403361686809886647140936299554225393861156035485876353542107103366323191085977 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1656831670194670225 : Int) * (23358178816495802186999386453375946759197814939522886124273037559008 : Int) * (432970053030403361686809886647140936299554225393861156035485876353542107103366323191085977 : Int) = (7740114084248101082254663453964181928522690230360342374856881197865111673281107627360 : Int) * 18537305491731242945169 * 116783437922931716513314689097045957316361392637716260634195498133165 := rfl
  have hBridge23 : ((q11EdgeS002G036082P06LogY ^ 2) * q11EdgeS002G036082P06LogH2) = N3.frac (7740114084248101082254663453964181928522690230360342374856881197865111673281107627360) (432970053030403361686809886647140936299554225393861156035485876353542107103366323191085977) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (432970053030403361686809886647140936299554225393861156035485876353542107103366323191085977 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (432970053030403361686809886647140936299554225393861156035485876353542107103366323191085977 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 432970053030403361686809886647140936299554225393861156035485876353542107103366323191085977 + (7740114084248101082254663453964181928522690230360342374856881197865111673281107627360 : Int) * 3) * (432970053030403361686809886647140936299554225393861156035485876353542107103366323191085977 : Int) = (144331091124218701996685550212500942948446597821517412354203482332378567479462055504656019 : Int) * 3 * 432970053030403361686809886647140936299554225393861156035485876353542107103366323191085977 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G036082P06LogY ^ 2) * q11EdgeS002G036082P06LogH2)) = N3.frac (144331091124218701996685550212500942948446597821517412354203482332378567479462055504656019) (432970053030403361686809886647140936299554225393861156035485876353542107103366323191085977) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (432970053030403361686809886647140936299554225393861156035485876353542107103366323191085977 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (432970053030403361686809886647140936299554225393861156035485876353542107103366323191085977 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (144331091124218701996685550212500942948446597821517412354203482332378567479462055504656019 : Int) * 432970053030403361686809886647140936299554225393861156035485876353542107103366323191085977 = (144331091124218701996685550212500942948446597821517412354203482332378567479462055504656019 : Int) * 432970053030403361686809886647140936299554225393861156035485876353542107103366323191085977 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G036082P06LogY ^ 2) * q11EdgeS002G036082P06LogH2)) = q11EdgeS002G036082P06LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G036082P06LogY ^ 2) 1 4 q11EdgeS002G036082P06LogH2 q11EdgeS002G036082P06LogH1 q11EdgeS002G036082P06LogH2_exact hBridge32
theorem q11EdgeS002G036082P06LogH0_exact : hsum (q11EdgeS002G036082P06LogY ^ 2) 0 6 = q11EdgeS002G036082P06LogH0 := by
  have hBridge1 : q11EdgeS002G036082P06LogY = N3.frac (-1287179735) (136151773737) := rfl
  have hInt2 : (136151773737 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (136151773737 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (18537305491731242945169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-1287179735 : Int) * (-1287179735 : Int) * (18537305491731242945169 : Int) = (1656831670194670225 : Int) * 136151773737 * 136151773737 := rfl
  have hBridge6 : (q11EdgeS002G036082P06LogY * q11EdgeS002G036082P06LogY) = N3.frac (1656831670194670225) (18537305491731242945169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G036082P06LogY ^ 2) = (q11EdgeS002G036082P06LogY * q11EdgeS002G036082P06LogY) := pow_two q11EdgeS002G036082P06LogY
  have hBridge8 : (q11EdgeS002G036082P06LogY ^ 2) = N3.frac (1656831670194670225) (18537305491731242945169) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G036082P06LogH0 = N3.frac (8026337274118432081705148249729324804726146114035935226985888900225175892256240384626758165865699498794742129388) (8026098141795663723289690201717034455208650148178984297667045607333518911407609752158118349379740123188975795113) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G036082P06LogH1 = N3.frac (144331091124218701996685550212500942948446597821517412354203482332378567479462055504656019) (432970053030403361686809886647140936299554225393861156035485876353542107103366323191085977) := rfl
  have hInt19 : (18537305491731242945169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (432970053030403361686809886647140936299554225393861156035485876353542107103366323191085977 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (8026098141795663723289690201717034455208650148178984297667045607333518911407609752158118349379740123188975795113 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1656831670194670225 : Int) * (144331091124218701996685550212500942948446597821517412354203482332378567479462055504656019 : Int) * (8026098141795663723289690201717034455208650148178984297667045607333518911407609752158118349379740123188975795113 : Int) = (239132322768358415458048012290349517495965856950929318843292891656980848630632468639816485959375605766334275 : Int) * 18537305491731242945169 * 432970053030403361686809886647140936299554225393861156035485876353542107103366323191085977 := rfl
  have hBridge23 : ((q11EdgeS002G036082P06LogY ^ 2) * q11EdgeS002G036082P06LogH1) = N3.frac (239132322768358415458048012290349517495965856950929318843292891656980848630632468639816485959375605766334275) (8026098141795663723289690201717034455208650148178984297667045607333518911407609752158118349379740123188975795113) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (8026098141795663723289690201717034455208650148178984297667045607333518911407609752158118349379740123188975795113 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (8026098141795663723289690201717034455208650148178984297667045607333518911407609752158118349379740123188975795113 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 8026098141795663723289690201717034455208650148178984297667045607333518911407609752158118349379740123188975795113 + (239132322768358415458048012290349517495965856950929318843292891656980848630632468639816485959375605766334275 : Int) * 1) * (8026098141795663723289690201717034455208650148178984297667045607333518911407609752158118349379740123188975795113 : Int) = (8026337274118432081705148249729324804726146114035935226985888900225175892256240384626758165865699498794742129388 : Int) * 1 * 8026098141795663723289690201717034455208650148178984297667045607333518911407609752158118349379740123188975795113 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G036082P06LogY ^ 2) * q11EdgeS002G036082P06LogH1)) = N3.frac (8026337274118432081705148249729324804726146114035935226985888900225175892256240384626758165865699498794742129388) (8026098141795663723289690201717034455208650148178984297667045607333518911407609752158118349379740123188975795113) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (8026098141795663723289690201717034455208650148178984297667045607333518911407609752158118349379740123188975795113 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8026098141795663723289690201717034455208650148178984297667045607333518911407609752158118349379740123188975795113 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8026337274118432081705148249729324804726146114035935226985888900225175892256240384626758165865699498794742129388 : Int) * 8026098141795663723289690201717034455208650148178984297667045607333518911407609752158118349379740123188975795113 = (8026337274118432081705148249729324804726146114035935226985888900225175892256240384626758165865699498794742129388 : Int) * 8026098141795663723289690201717034455208650148178984297667045607333518911407609752158118349379740123188975795113 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G036082P06LogY ^ 2) * q11EdgeS002G036082P06LogH1)) = q11EdgeS002G036082P06LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G036082P06LogY ^ 2) 0 5 q11EdgeS002G036082P06LogH1 q11EdgeS002G036082P06LogH0 q11EdgeS002G036082P06LogH1_exact hBridge32
theorem q11EdgeS002G036082P06LogP0_exact : (q11EdgeS002G036082P06LogY ^ 2) ^ (0 : Nat) = q11EdgeS002G036082P06LogP0 := by
  have hBridge1 : q11EdgeS002G036082P06LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G036082P06LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS002G036082P06LogP1_exact : (q11EdgeS002G036082P06LogY ^ 2) ^ (1 : Nat) = q11EdgeS002G036082P06LogP1 := by
  have hBridge1 : q11EdgeS002G036082P06LogP1 = N3.frac (1656831670194670225) (18537305491731242945169) := rfl
  have hBridge2 : q11EdgeS002G036082P06LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G036082P06LogY = N3.frac (-1287179735) (136151773737) := rfl
  have hInt4 : (136151773737 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (136151773737 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (18537305491731242945169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-1287179735 : Int) * (-1287179735 : Int) * (18537305491731242945169 : Int) = (1656831670194670225 : Int) * 136151773737 * 136151773737 := rfl
  have hBridge8 : (q11EdgeS002G036082P06LogY * q11EdgeS002G036082P06LogY) = N3.frac (1656831670194670225) (18537305491731242945169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G036082P06LogY ^ 2) = (q11EdgeS002G036082P06LogY * q11EdgeS002G036082P06LogY) := pow_two q11EdgeS002G036082P06LogY
  have hBridge10 : (q11EdgeS002G036082P06LogY ^ 2) = N3.frac (1656831670194670225) (18537305491731242945169) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (18537305491731242945169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (18537305491731242945169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (1656831670194670225 : Int) * (18537305491731242945169 : Int) = (1656831670194670225 : Int) * 1 * 18537305491731242945169 := rfl
  have hBridge15 : (q11EdgeS002G036082P06LogP0 * (q11EdgeS002G036082P06LogY ^ 2)) = N3.frac (1656831670194670225) (18537305491731242945169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (18537305491731242945169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (18537305491731242945169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1656831670194670225 : Int) * 18537305491731242945169 = (1656831670194670225 : Int) * 18537305491731242945169 := rfl
  have hBridge19 : (q11EdgeS002G036082P06LogP0 * (q11EdgeS002G036082P06LogY ^ 2)) = q11EdgeS002G036082P06LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G036082P06LogY ^ 2) 0 q11EdgeS002G036082P06LogP0 q11EdgeS002G036082P06LogP1 q11EdgeS002G036082P06LogP0_exact hBridge19
theorem q11EdgeS002G036082P06LogP2_exact : (q11EdgeS002G036082P06LogY ^ 2) ^ (2 : Nat) = q11EdgeS002G036082P06LogP2 := by
  have hBridge1 : q11EdgeS002G036082P06LogP2 = N3.frac (2745091183360060488009947996501550625) (343631694893769298807007347490817433140438561) := rfl
  have hBridge2 : q11EdgeS002G036082P06LogP1 = N3.frac (1656831670194670225) (18537305491731242945169) := rfl
  have hBridge3 : q11EdgeS002G036082P06LogY = N3.frac (-1287179735) (136151773737) := rfl
  have hInt4 : (136151773737 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (136151773737 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (18537305491731242945169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-1287179735 : Int) * (-1287179735 : Int) * (18537305491731242945169 : Int) = (1656831670194670225 : Int) * 136151773737 * 136151773737 := rfl
  have hBridge8 : (q11EdgeS002G036082P06LogY * q11EdgeS002G036082P06LogY) = N3.frac (1656831670194670225) (18537305491731242945169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G036082P06LogY ^ 2) = (q11EdgeS002G036082P06LogY * q11EdgeS002G036082P06LogY) := pow_two q11EdgeS002G036082P06LogY
  have hBridge10 : (q11EdgeS002G036082P06LogY ^ 2) = N3.frac (1656831670194670225) (18537305491731242945169) := hBridge9.trans hBridge8
  have hInt11 : (18537305491731242945169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (18537305491731242945169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (343631694893769298807007347490817433140438561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1656831670194670225 : Int) * (1656831670194670225 : Int) * (343631694893769298807007347490817433140438561 : Int) = (2745091183360060488009947996501550625 : Int) * 18537305491731242945169 * 18537305491731242945169 := rfl
  have hBridge15 : (q11EdgeS002G036082P06LogP1 * (q11EdgeS002G036082P06LogY ^ 2)) = N3.frac (2745091183360060488009947996501550625) (343631694893769298807007347490817433140438561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (343631694893769298807007347490817433140438561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (343631694893769298807007347490817433140438561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2745091183360060488009947996501550625 : Int) * 343631694893769298807007347490817433140438561 = (2745091183360060488009947996501550625 : Int) * 343631694893769298807007347490817433140438561 := rfl
  have hBridge19 : (q11EdgeS002G036082P06LogP1 * (q11EdgeS002G036082P06LogY ^ 2)) = q11EdgeS002G036082P06LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G036082P06LogY ^ 2) 1 q11EdgeS002G036082P06LogP1 q11EdgeS002G036082P06LogP2 q11EdgeS002G036082P06LogP1_exact hBridge19
theorem q11EdgeS002G036082P06LogP3_exact : (q11EdgeS002G036082P06LogY ^ 2) ^ (3 : Nat) = q11EdgeS002G036082P06LogP3 := by
  have hBridge1 : q11EdgeS002G036082P06LogP3 = N3.frac (4548154010163112747960756346871324658325549823017640625) (6370005704887184537089892132566143126346985052966341489137936261809) := rfl
  have hBridge2 : q11EdgeS002G036082P06LogP2 = N3.frac (2745091183360060488009947996501550625) (343631694893769298807007347490817433140438561) := rfl
  have hBridge3 : q11EdgeS002G036082P06LogY = N3.frac (-1287179735) (136151773737) := rfl
  have hInt4 : (136151773737 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (136151773737 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (18537305491731242945169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-1287179735 : Int) * (-1287179735 : Int) * (18537305491731242945169 : Int) = (1656831670194670225 : Int) * 136151773737 * 136151773737 := rfl
  have hBridge8 : (q11EdgeS002G036082P06LogY * q11EdgeS002G036082P06LogY) = N3.frac (1656831670194670225) (18537305491731242945169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G036082P06LogY ^ 2) = (q11EdgeS002G036082P06LogY * q11EdgeS002G036082P06LogY) := pow_two q11EdgeS002G036082P06LogY
  have hBridge10 : (q11EdgeS002G036082P06LogY ^ 2) = N3.frac (1656831670194670225) (18537305491731242945169) := hBridge9.trans hBridge8
  have hInt11 : (343631694893769298807007347490817433140438561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (18537305491731242945169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (6370005704887184537089892132566143126346985052966341489137936261809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2745091183360060488009947996501550625 : Int) * (1656831670194670225 : Int) * (6370005704887184537089892132566143126346985052966341489137936261809 : Int) = (4548154010163112747960756346871324658325549823017640625 : Int) * 343631694893769298807007347490817433140438561 * 18537305491731242945169 := rfl
  have hBridge15 : (q11EdgeS002G036082P06LogP2 * (q11EdgeS002G036082P06LogY ^ 2)) = N3.frac (4548154010163112747960756346871324658325549823017640625) (6370005704887184537089892132566143126346985052966341489137936261809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (6370005704887184537089892132566143126346985052966341489137936261809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (6370005704887184537089892132566143126346985052966341489137936261809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (4548154010163112747960756346871324658325549823017640625 : Int) * 6370005704887184537089892132566143126346985052966341489137936261809 = (4548154010163112747960756346871324658325549823017640625 : Int) * 6370005704887184537089892132566143126346985052966341489137936261809 := rfl
  have hBridge19 : (q11EdgeS002G036082P06LogP2 * (q11EdgeS002G036082P06LogY ^ 2)) = q11EdgeS002G036082P06LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G036082P06LogY ^ 2) 2 q11EdgeS002G036082P06LogP2 q11EdgeS002G036082P06LogP3 q11EdgeS002G036082P06LogP2_exact hBridge19
theorem q11EdgeS002G036082P06LogP4_exact : (q11EdgeS002G036082P06LogY ^ 2) ^ (4 : Nat) = q11EdgeS002G036082P06LogP4 := by
  have hBridge1 : q11EdgeS002G036082P06LogP4 = N3.frac (7535525604961137231095214477995804837981318934222804863474148029437890625) (118082741735564553187311787267402073536242061471053042555132511732784211028190815415750721) := rfl
  have hBridge2 : q11EdgeS002G036082P06LogP3 = N3.frac (4548154010163112747960756346871324658325549823017640625) (6370005704887184537089892132566143126346985052966341489137936261809) := rfl
  have hBridge3 : q11EdgeS002G036082P06LogY = N3.frac (-1287179735) (136151773737) := rfl
  have hInt4 : (136151773737 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (136151773737 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (18537305491731242945169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-1287179735 : Int) * (-1287179735 : Int) * (18537305491731242945169 : Int) = (1656831670194670225 : Int) * 136151773737 * 136151773737 := rfl
  have hBridge8 : (q11EdgeS002G036082P06LogY * q11EdgeS002G036082P06LogY) = N3.frac (1656831670194670225) (18537305491731242945169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G036082P06LogY ^ 2) = (q11EdgeS002G036082P06LogY * q11EdgeS002G036082P06LogY) := pow_two q11EdgeS002G036082P06LogY
  have hBridge10 : (q11EdgeS002G036082P06LogY ^ 2) = N3.frac (1656831670194670225) (18537305491731242945169) := hBridge9.trans hBridge8
  have hInt11 : (6370005704887184537089892132566143126346985052966341489137936261809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (18537305491731242945169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (118082741735564553187311787267402073536242061471053042555132511732784211028190815415750721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (4548154010163112747960756346871324658325549823017640625 : Int) * (1656831670194670225 : Int) * (118082741735564553187311787267402073536242061471053042555132511732784211028190815415750721 : Int) = (7535525604961137231095214477995804837981318934222804863474148029437890625 : Int) * 6370005704887184537089892132566143126346985052966341489137936261809 * 18537305491731242945169 := rfl
  have hBridge15 : (q11EdgeS002G036082P06LogP3 * (q11EdgeS002G036082P06LogY ^ 2)) = N3.frac (7535525604961137231095214477995804837981318934222804863474148029437890625) (118082741735564553187311787267402073536242061471053042555132511732784211028190815415750721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (118082741735564553187311787267402073536242061471053042555132511732784211028190815415750721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (118082741735564553187311787267402073536242061471053042555132511732784211028190815415750721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (7535525604961137231095214477995804837981318934222804863474148029437890625 : Int) * 118082741735564553187311787267402073536242061471053042555132511732784211028190815415750721 = (7535525604961137231095214477995804837981318934222804863474148029437890625 : Int) * 118082741735564553187311787267402073536242061471053042555132511732784211028190815415750721 := rfl
  have hBridge19 : (q11EdgeS002G036082P06LogP3 * (q11EdgeS002G036082P06LogY ^ 2)) = q11EdgeS002G036082P06LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G036082P06LogY ^ 2) 3 q11EdgeS002G036082P06LogP3 q11EdgeS002G036082P06LogP4 q11EdgeS002G036082P06LogP3_exact hBridge19
theorem q11EdgeS002G036082P06LogP5_exact : (q11EdgeS002G036082P06LogY ^ 2) ^ (5 : Nat) = q11EdgeS002G036082P06LogP5 := by
  have hBridge1 : q11EdgeS002G036082P06LogP5 = N3.frac (12485097473862463748705705833619149981561368955456901836755908304344396164070074541494140625) (2188935856853362833624460964104645760511450040412450263000103347454596066747529932406759549830838215415175216849) := rfl
  have hBridge2 : q11EdgeS002G036082P06LogP4 = N3.frac (7535525604961137231095214477995804837981318934222804863474148029437890625) (118082741735564553187311787267402073536242061471053042555132511732784211028190815415750721) := rfl
  have hBridge3 : q11EdgeS002G036082P06LogY = N3.frac (-1287179735) (136151773737) := rfl
  have hInt4 : (136151773737 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (136151773737 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (18537305491731242945169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-1287179735 : Int) * (-1287179735 : Int) * (18537305491731242945169 : Int) = (1656831670194670225 : Int) * 136151773737 * 136151773737 := rfl
  have hBridge8 : (q11EdgeS002G036082P06LogY * q11EdgeS002G036082P06LogY) = N3.frac (1656831670194670225) (18537305491731242945169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G036082P06LogY ^ 2) = (q11EdgeS002G036082P06LogY * q11EdgeS002G036082P06LogY) := pow_two q11EdgeS002G036082P06LogY
  have hBridge10 : (q11EdgeS002G036082P06LogY ^ 2) = N3.frac (1656831670194670225) (18537305491731242945169) := hBridge9.trans hBridge8
  have hInt11 : (118082741735564553187311787267402073536242061471053042555132511732784211028190815415750721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (18537305491731242945169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2188935856853362833624460964104645760511450040412450263000103347454596066747529932406759549830838215415175216849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7535525604961137231095214477995804837981318934222804863474148029437890625 : Int) * (1656831670194670225 : Int) * (2188935856853362833624460964104645760511450040412450263000103347454596066747529932406759549830838215415175216849 : Int) = (12485097473862463748705705833619149981561368955456901836755908304344396164070074541494140625 : Int) * 118082741735564553187311787267402073536242061471053042555132511732784211028190815415750721 * 18537305491731242945169 := rfl
  have hBridge15 : (q11EdgeS002G036082P06LogP4 * (q11EdgeS002G036082P06LogY ^ 2)) = N3.frac (12485097473862463748705705833619149981561368955456901836755908304344396164070074541494140625) (2188935856853362833624460964104645760511450040412450263000103347454596066747529932406759549830838215415175216849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2188935856853362833624460964104645760511450040412450263000103347454596066747529932406759549830838215415175216849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2188935856853362833624460964104645760511450040412450263000103347454596066747529932406759549830838215415175216849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (12485097473862463748705705833619149981561368955456901836755908304344396164070074541494140625 : Int) * 2188935856853362833624460964104645760511450040412450263000103347454596066747529932406759549830838215415175216849 = (12485097473862463748705705833619149981561368955456901836755908304344396164070074541494140625 : Int) * 2188935856853362833624460964104645760511450040412450263000103347454596066747529932406759549830838215415175216849 := rfl
  have hBridge19 : (q11EdgeS002G036082P06LogP4 * (q11EdgeS002G036082P06LogY ^ 2)) = q11EdgeS002G036082P06LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G036082P06LogY ^ 2) 4 q11EdgeS002G036082P06LogP4 q11EdgeS002G036082P06LogP5 q11EdgeS002G036082P06LogP4_exact hBridge19
theorem q11EdgeS002G036082P06LogP6_exact : (q11EdgeS002G036082P06LogY ^ 2) ^ (6 : Nat) = q11EdgeS002G036082P06LogP6 := by
  have hBridge1 : q11EdgeS002G036082P06LogP6 = N3.frac (20685704900162803897466272371858841621345244625175111829085168996617980091343907678356879633693029941650390625) (40576972680295276740313521293233517933250728159541728732374214118149488742850063674044389743124987721450287144402232199523840991952481) := rfl
  have hBridge2 : q11EdgeS002G036082P06LogP5 = N3.frac (12485097473862463748705705833619149981561368955456901836755908304344396164070074541494140625) (2188935856853362833624460964104645760511450040412450263000103347454596066747529932406759549830838215415175216849) := rfl
  have hBridge3 : q11EdgeS002G036082P06LogY = N3.frac (-1287179735) (136151773737) := rfl
  have hInt4 : (136151773737 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (136151773737 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (18537305491731242945169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-1287179735 : Int) * (-1287179735 : Int) * (18537305491731242945169 : Int) = (1656831670194670225 : Int) * 136151773737 * 136151773737 := rfl
  have hBridge8 : (q11EdgeS002G036082P06LogY * q11EdgeS002G036082P06LogY) = N3.frac (1656831670194670225) (18537305491731242945169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G036082P06LogY ^ 2) = (q11EdgeS002G036082P06LogY * q11EdgeS002G036082P06LogY) := pow_two q11EdgeS002G036082P06LogY
  have hBridge10 : (q11EdgeS002G036082P06LogY ^ 2) = N3.frac (1656831670194670225) (18537305491731242945169) := hBridge9.trans hBridge8
  have hInt11 : (2188935856853362833624460964104645760511450040412450263000103347454596066747529932406759549830838215415175216849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (18537305491731242945169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (40576972680295276740313521293233517933250728159541728732374214118149488742850063674044389743124987721450287144402232199523840991952481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (12485097473862463748705705833619149981561368955456901836755908304344396164070074541494140625 : Int) * (1656831670194670225 : Int) * (40576972680295276740313521293233517933250728159541728732374214118149488742850063674044389743124987721450287144402232199523840991952481 : Int) = (20685704900162803897466272371858841621345244625175111829085168996617980091343907678356879633693029941650390625 : Int) * 2188935856853362833624460964104645760511450040412450263000103347454596066747529932406759549830838215415175216849 * 18537305491731242945169 := rfl
  have hBridge15 : (q11EdgeS002G036082P06LogP5 * (q11EdgeS002G036082P06LogY ^ 2)) = N3.frac (20685704900162803897466272371858841621345244625175111829085168996617980091343907678356879633693029941650390625) (40576972680295276740313521293233517933250728159541728732374214118149488742850063674044389743124987721450287144402232199523840991952481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (40576972680295276740313521293233517933250728159541728732374214118149488742850063674044389743124987721450287144402232199523840991952481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (40576972680295276740313521293233517933250728159541728732374214118149488742850063674044389743124987721450287144402232199523840991952481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (20685704900162803897466272371858841621345244625175111829085168996617980091343907678356879633693029941650390625 : Int) * 40576972680295276740313521293233517933250728159541728732374214118149488742850063674044389743124987721450287144402232199523840991952481 = (20685704900162803897466272371858841621345244625175111829085168996617980091343907678356879633693029941650390625 : Int) * 40576972680295276740313521293233517933250728159541728732374214118149488742850063674044389743124987721450287144402232199523840991952481 := rfl
  have hBridge19 : (q11EdgeS002G036082P06LogP5 * (q11EdgeS002G036082P06LogY ^ 2)) = q11EdgeS002G036082P06LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G036082P06LogY ^ 2) 5 q11EdgeS002G036082P06LogP5 q11EdgeS002G036082P06LogP6 q11EdgeS002G036082P06LogP5_exact hBridge19
def q11EdgeS002G036082P06LogPositive : QI := ⟨((741333185527 : Rat) / 1099511627776), ((741333185529 : Rat) / 1099511627776)⟩
theorem q11EdgeS002G036082P06LogPositive_exact : logPos q11EdgeS002G036082P06LogArgument q11EdgeS002G036082P06LogK = q11EdgeS002G036082P06LogPositive := by
  refine q11LogPos082_exact q11EdgeS002G036082P06LogArgument q11EdgeS002G036082P06LogK q11EdgeS002G036082P06LogDown q11EdgeS002G036082P06LogUp q11EdgeS002G036082P06LogY q11EdgeS002G036082P06LogH0 q11EdgeS002G036082P06LogP6 q11EdgeS002G036082P06LogPositive
    q11EdgeS002G036082P06LogDown_exact q11EdgeS002G036082P06LogUp_exact q11EdgeS002G036082P06LogY_exact q11EdgeS002G036082P06LogH0_exact q11EdgeS002G036082P06LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G036082P06LogDown = N3.frac (67432297001) (68719476736) := rfl
  have hBridge5 : q11EdgeS002G036082P06LogUp = N3.frac (1078916752017) (1099511627776) := rfl
  have hBridge6 : q11EdgeS002G036082P06LogY = N3.frac (-1287179735) (136151773737) := rfl
  have hBridge7 : q11EdgeS002G036082P06LogH0 = N3.frac (8026337274118432081705148249729324804726146114035935226985888900225175892256240384626758165865699498794742129388) (8026098141795663723289690201717034455208650148178984297667045607333518911407609752158118349379740123188975795113) := rfl
  have hBridge8 : q11EdgeS002G036082P06LogP6 = N3.frac (20685704900162803897466272371858841621345244625175111829085168996617980091343907678356879633693029941650390625) (40576972680295276740313521293233517933250728159541728732374214118149488742850063674044389743124987721450287144402232199523840991952481) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (68719476736 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 68719476735 rfl
  have hInt11 : (0 : Int) * 68719476736 < (67432297001 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 67432297000 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS002G036082P06LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (136151773737 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 136151773736 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-1287179735 : Int) * 1 < (0 : Int) * 136151773737 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1287179734 rfl
  have hBridge16 : q11EdgeS002G036082P06LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS002G036082P06LogY) = N3.frac (1287179735) (136151773737) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-1287179735) (136151773737))
  have hInt18 : (136151773737 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8026098141795663723289690201717034455208650148178984297667045607333518911407609752158118349379740123188975795113 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1092767498192719350141076877649003564044201196100056592674439450490933014721979431155826776952418291544285939348994846347281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-1287179735 : Int) * (8026337274118432081705148249729324804726146114035935226985888900225175892256240384626758165865699498794742129388 : Int) * (1092767498192719350141076877649003564044201196100056592674439450490933014721979431155826776952418291544285939348994846347281 : Int) = (-10331338685520385765544731072222306123876327502636054885948861323331283345322776050380168649848097126448248993498981552180 : Int) * 136151773737 * 8026098141795663723289690201717034455208650148178984297667045607333518911407609752158118349379740123188975795113 := rfl
  have hBridge22 : (q11EdgeS002G036082P06LogY * q11EdgeS002G036082P06LogH0) = N3.frac (-10331338685520385765544731072222306123876327502636054885948861323331283345322776050380168649848097126448248993498981552180) (1092767498192719350141076877649003564044201196100056592674439450490933014721979431155826776952418291544285939348994846347281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1092767498192719350141076877649003564044201196100056592674439450490933014721979431155826776952418291544285939348994846347281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1092767498192719350141076877649003564044201196100056592674439450490933014721979431155826776952418291544285939348994846347281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-10331338685520385765544731072222306123876327502636054885948861323331283345322776050380168649848097126448248993498981552180 : Int) * (1092767498192719350141076877649003564044201196100056592674439450490933014721979431155826776952418291544285939348994846347281 : Int) = (-20662677371040771531089462144444612247752655005272109771897722646662566690645552100760337299696194252896497986997963104360 : Int) * 1 * 1092767498192719350141076877649003564044201196100056592674439450490933014721979431155826776952418291544285939348994846347281 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS002G036082P06LogY * q11EdgeS002G036082P06LogH0)) = N3.frac (-20662677371040771531089462144444612247752655005272109771897722646662566690645552100760337299696194252896497986997963104360) (1092767498192719350141076877649003564044201196100056592674439450490933014721979431155826776952418291544285939348994846347281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (136151773737 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (40576972680295276740313521293233517933250728159541728732374214118149488742850063674044389743124987721450287144402232199523840991952481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (5524626803299992957096965457558061562752485009268419887980045827427480176458750445864534672000196879561802676778332564547305837873479830967791497 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1287179735 : Int) * (20685704900162803897466272371858841621345244625175111829085168996617980091343907678356879633693029941650390625 : Int) * (5524626803299992957096965457558061562752485009268419887980045827427480176458750445864534672000196879561802676778332564547305837873479830967791497 : Int) = (26626220151679759377597603643047085215570142320143074772757213121496947510211326879291873562323891351640615267333984375 : Int) * 136151773737 * 40576972680295276740313521293233517933250728159541728732374214118149488742850063674044389743124987721450287144402232199523840991952481 := rfl
  have hBridge32 : ((-q11EdgeS002G036082P06LogY) * q11EdgeS002G036082P06LogP6) = N3.frac (26626220151679759377597603643047085215570142320143074772757213121496947510211326879291873562323891351640615267333984375) (5524626803299992957096965457558061562752485009268419887980045827427480176458750445864534672000196879561802676778332564547305837873479830967791497) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (136151773737 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (136151773737 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (18537305491731242945169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-1287179735 : Int) * (-1287179735 : Int) * (18537305491731242945169 : Int) = (1656831670194670225 : Int) * 136151773737 * 136151773737 := rfl
  have hBridge37 : (q11EdgeS002G036082P06LogY * q11EdgeS002G036082P06LogY) = N3.frac (1656831670194670225) (18537305491731242945169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS002G036082P06LogY ^ 2) = (q11EdgeS002G036082P06LogY * q11EdgeS002G036082P06LogY) := pow_two q11EdgeS002G036082P06LogY
  have hBridge39 : (q11EdgeS002G036082P06LogY ^ 2) = N3.frac (1656831670194670225) (18537305491731242945169) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (18537305491731242945169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (18537305491731242945169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 18537305491731242945169 - (1656831670194670225 : Int) * 1) * (18537305491731242945169 : Int) = (18535648660061048274944 : Int) * 1 * 18537305491731242945169 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS002G036082P06LogY ^ 2)) = N3.frac (18535648660061048274944) (18537305491731242945169) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (5524626803299992957096965457558061562752485009268419887980045827427480176458750445864534672000196879561802676778332564547305837873479830967791497 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (18537305491731242945169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (5524133021900220658603106888764957725988930772500313867759593454221894874273418837303517377120906715148007708168798522114931556739083957616771072 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (18535648660061048274944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (26626220151679759377597603643047085215570142320143074772757213121496947510211326879291873562323891351640615267333984375 : Int) * 18537305491731242945169 * (5524133021900220658603106888764957725988930772500313867759593454221894874273418837303517377120906715148007708168798522114931556739083957616771072 : Int) = (26626220151679759377597603643047085215570142320143074772757213121496947510211326879291873562323891351640615267333984375 : Int) * 5524626803299992957096965457558061562752485009268419887980045827427480176458750445864534672000196879561802676778332564547305837873479830967791497 * (18535648660061048274944 : Int) := rfl
  have hBridge50 : (((-q11EdgeS002G036082P06LogY) * q11EdgeS002G036082P06LogP6) / ((1 : Rat) - (q11EdgeS002G036082P06LogY ^ 2))) = N3.frac (26626220151679759377597603643047085215570142320143074772757213121496947510211326879291873562323891351640615267333984375) (5524133021900220658603106888764957725988930772500313867759593454221894874273418837303517377120906715148007708168798522114931556739083957616771072) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (5524133021900220658603106888764957725988930772500313867759593454221894874273418837303517377120906715148007708168798522114931556739083957616771072 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2762066510950110329301553444382478862994465386250156933879796727110947437136709418651758688560453357574003854084399261057465778369541978808385536 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (26626220151679759377597603643047085215570142320143074772757213121496947510211326879291873562323891351640615267333984375 : Int) * (2762066510950110329301553444382478862994465386250156933879796727110947437136709418651758688560453357574003854084399261057465778369541978808385536 : Int) = (26626220151679759377597603643047085215570142320143074772757213121496947510211326879291873562323891351640615267333984375 : Int) * 1 * 5524133021900220658603106888764957725988930772500313867759593454221894874273418837303517377120906715148007708168798522114931556739083957616771072 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS002G036082P06LogY) * q11EdgeS002G036082P06LogP6) / ((1 : Rat) - (q11EdgeS002G036082P06LogY ^ 2)))) = N3.frac (26626220151679759377597603643047085215570142320143074772757213121496947510211326879291873562323891351640615267333984375) (2762066510950110329301553444382478862994465386250156933879796727110947437136709418651758688560453357574003854084399261057465778369541978808385536) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge61 : (q11EdgeS002G036082P06LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS002G036082P06LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge62 : (q11EdgeS002G036082P06LogK : Rat) = N3.frac (1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS002G036082P06LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((1078916752017 : Int) * 68719476736 - (67432297001 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 68719476736 := rfl
  have hBridge71 : (q11EdgeS002G036082P06LogUp - q11EdgeS002G036082P06LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1078916752016 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (67432297001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 68719476736 * (1078916752016 : Int) = (1 : Int) * 1099511627776 * (67432297001 : Int) := rfl
  have hBridge77 : ((q11EdgeS002G036082P06LogUp - q11EdgeS002G036082P06LogDown) / q11EdgeS002G036082P06LogDown) = N3.frac (1) (1078916752016) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (1092767498192719350141076877649003564044201196100056592674439450490933014721979431155826776952418291544285939348994846347281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (2762066510950110329301553444382478862994465386250156933879796727110947437136709418651758688560453357574003854084399261057465778369541978808385536 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (30382731620451213622317087888207267492939119248751726272677763998220421808503803605169345574164986933314042394928391871632123562064961766892240896 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-20662677371040771531089462144444612247752655005272109771897722646662566690645552100760337299696194252896497986997963104360 : Int) * 2762066510950110329301553444382478862994465386250156933879796727110947437136709418651758688560453357574003854084399261057465778369541978808385536 - (26626220151679759377597603643047085215570142320143074772757213121496947510211326879291873562323891351640615267333984375 : Int) * 1092767498192719350141076877649003564044201196100056592674439450490933014721979431155826776952418291544285939348994846347281) * (30382731620451213622317087888207267492939119248751726272677763998220421808503803605169345574164986933314042394928391871632123562064961766892240896 : Int) = (-574494192188708430667246795080910679652049987009531896054512508210894150146431161429457031828062125235179730949328311036122170566312346241561885 : Int) * 1092767498192719350141076877649003564044201196100056592674439450490933014721979431155826776952418291544285939348994846347281 * 2762066510950110329301553444382478862994465386250156933879796727110947437136709418651758688560453357574003854084399261057465778369541978808385536 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS002G036082P06LogY * q11EdgeS002G036082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS002G036082P06LogY) * q11EdgeS002G036082P06LogP6) / ((1 : Rat) - (q11EdgeS002G036082P06LogY ^ 2))))) = N3.frac (-574494192188708430667246795080910679652049987009531896054512508210894150146431161429457031828062125235179730949328311036122170566312346241561885) (30382731620451213622317087888207267492939119248751726272677763998220421808503803605169345574164986933314042394928391871632123562064961766892240896) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS002G036082P06LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (30382731620451213622317087888207267492939119248751726272677763998220421808503803605169345574164986933314042394928391871632123562064961766892240896 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (14487615404344183741720718330482133623570975899101126800860292433843813804866697123131439959604733912140866467918582855049192219765168078848000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-574494192188708430667246795080910679652049987009531896054512508210894150146431161429457031828062125235179730949328311036122170566312346241561885 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 30382731620451213622317087888207267492939119248751726272677763998220421808503803605169345574164986933314042394928391871632123562064961766892240896) * (14487615404344183741720718330482133623570975899101126800860292433843813804866697123131439959604733912140866467918582855049192219765168078848000000000000000000000 : Int) = (9768109592550539339717222384139833065334783522466815319285267169298436603521212317322933820184625973957781762732518306150360284809993768713404405574714725020991 : Int) * 30382731620451213622317087888207267492939119248751726272677763998220421808503803605169345574164986933314042394928391871632123562064961766892240896 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS002G036082P06LogY * q11EdgeS002G036082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS002G036082P06LogY) * q11EdgeS002G036082P06LogP6) / ((1 : Rat) - (q11EdgeS002G036082P06LogY ^ 2))))) + ((q11EdgeS002G036082P06LogK : Rat) * L2.lo)) = N3.frac (9768109592550539339717222384139833065334783522466815319285267169298436603521212317322933820184625973957781762732518306150360284809993768713404405574714725020991) (14487615404344183741720718330482133623570975899101126800860292433843813804866697123131439959604733912140866467918582855049192219765168078848000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (1092767498192719350141076877649003564044201196100056592674439450490933014721979431155826776952418291544285939348994846347281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (2762066510950110329301553444382478862994465386250156933879796727110947437136709418651758688560453357574003854084399261057465778369541978808385536 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (30382731620451213622317087888207267492939119248751726272677763998220421808503803605169345574164986933314042394928391871632123562064961766892240896 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-20662677371040771531089462144444612247752655005272109771897722646662566690645552100760337299696194252896497986997963104360 : Int) * 2762066510950110329301553444382478862994465386250156933879796727110947437136709418651758688560453357574003854084399261057465778369541978808385536 + (26626220151679759377597603643047085215570142320143074772757213121496947510211326879291873562323891351640615267333984375 : Int) * 1092767498192719350141076877649003564044201196100056592674439450490933014721979431155826776952418291544285939348994846347281) * (30382731620451213622317087888207267492939119248751726272677763998220421808503803605169345574164986933314042394928391871632123562064961766892240896 : Int) = (-574494192188708430667246209304067342697343679862251749018637765667763106998786160770768358895216900585988386528109939910512434472776464893905635 : Int) * 1092767498192719350141076877649003564044201196100056592674439450490933014721979431155826776952418291544285939348994846347281 * 2762066510950110329301553444382478862994465386250156933879796727110947437136709418651758688560453357574003854084399261057465778369541978808385536 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS002G036082P06LogY * q11EdgeS002G036082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS002G036082P06LogY) * q11EdgeS002G036082P06LogP6) / ((1 : Rat) - (q11EdgeS002G036082P06LogY ^ 2))))) = N3.frac (-574494192188708430667246209304067342697343679862251749018637765667763106998786160770768358895216900585988386528109939910512434472776464893905635) (30382731620451213622317087888207267492939119248751726272677763998220421808503803605169345574164986933314042394928391871632123562064961766892240896) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (30382731620451213622317087888207267492939119248751726272677763998220421808503803605169345574164986933314042394928391871632123562064961766892240896 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1078916752016 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (30382731620451213622317087888207267492939119248751726272677763998220421808503803605169345574164986933314042394928391871632123562064961766892240896 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-574494192188708430667246209304067342697343679862251749018637765667763106998786160770768358895216900585988386528109939910512434472776464893905635 : Int) * 1078916752016 + (1 : Int) * 30382731620451213622317087888207267492939119248751726272677763998220421808503803605169345574164986933314042394928391871632123562064961766892240896) * (30382731620451213622317087888207267492939119248751726272677763998220421808503803605169345574164986933314042394928391871632123562064961766892240896 : Int) = (-574494192160548026666029397019093553642998097814908035204474810812047643308841550114222829760023143664878047866340531239453000099571763172772579 : Int) * 30382731620451213622317087888207267492939119248751726272677763998220421808503803605169345574164986933314042394928391871632123562064961766892240896 * 1078916752016 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS002G036082P06LogY * q11EdgeS002G036082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS002G036082P06LogY) * q11EdgeS002G036082P06LogP6) / ((1 : Rat) - (q11EdgeS002G036082P06LogY ^ 2))))) + ((q11EdgeS002G036082P06LogUp - q11EdgeS002G036082P06LogDown) / q11EdgeS002G036082P06LogDown)) = N3.frac (-574494192160548026666029397019093553642998097814908035204474810812047643308841550114222829760023143664878047866340531239453000099571763172772579) (30382731620451213622317087888207267492939119248751726272677763998220421808503803605169345574164986933314042394928391871632123562064961766892240896) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS002G036082P06LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (30382731620451213622317087888207267492939119248751726272677763998220421808503803605169345574164986933314042394928391871632123562064961766892240896 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (14487615404344183741720718330482133623570975899101126800860292433843813804866697123131439959604733912140866467918582855049192219765168078848000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-574494192160548026666029397019093553642998097814908035204474810812047643308841550114222829760023143664878047866340531239453000099571763172772579 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 30382731620451213622317087888207267492939119248751726272677763998220421808503803605169345574164986933314042394928391871632123562064961766892240896) * (14487615404344183741720718330482133623570975899101126800860292433843813804866697123131439959604733912140866467918582855049192219765168078848000000000000000000000 : Int) = (9768109592563967266749502414238876119739695029635981468588215556753231598404877104288043942806421048981180652587499140505706589160688889973294689904160068881089 : Int) * 30382731620451213622317087888207267492939119248751726272677763998220421808503803605169345574164986933314042394928391871632123562064961766892240896 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS002G036082P06LogY * q11EdgeS002G036082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS002G036082P06LogY) * q11EdgeS002G036082P06LogP6) / ((1 : Rat) - (q11EdgeS002G036082P06LogY ^ 2))))) + ((q11EdgeS002G036082P06LogUp - q11EdgeS002G036082P06LogDown) / q11EdgeS002G036082P06LogDown)) + ((q11EdgeS002G036082P06LogK : Rat) * L2.hi)) = N3.frac (9768109592563967266749502414238876119739695029635981468588215556753231598404877104288043942806421048981180652587499140505706589160688889973294689904160068881089) (14487615404344183741720718330482133623570975899101126800860292433843813804866697123131439959604733912140866467918582855049192219765168078848000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (14487615404344183741720718330482133623570975899101126800860292433843813804866697123131439959604733912140866467918582855049192219765168078848000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (741333185527 : Int) * 14487615404344183741720718330482133623570975899101126800860292433843813804866697123131439959604733912140866467918582855049192219765168078848000000000000000000000 ≤ (9768109592550539339717222384139833065334783522466815319285267169298436603521212317322933820184625973957781762732518306150360284809993768713404405574714725020991 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7093745394785098815950154345608532719289911453202116144165408725061934478523064506802598599456532024177839269996784393642911741529590771128276094666050178646016 rfl
  have hInt115 : (9768109592550539339717222384139833065334783522466815319285267169298436603521212317322933820184625973957781762732518306150360284809993768713404405574714725020991 : Int) * 1099511627776 < ((741333185527 : Int)+1) * 14487615404344183741720718330482133623570975899101126800860292433843813804866697123131439959604733912140866467918582855049192219765168078848000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7393870009559084925770563984873600904281064445899010656694883708781879326343632616328841360148201887963027197921798461406280478235577307719723905333949821353983 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS002G036082P06LogY * q11EdgeS002G036082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS002G036082P06LogY) * q11EdgeS002G036082P06LogP6) / ((1 : Rat) - (q11EdgeS002G036082P06LogY ^ 2))))) + ((q11EdgeS002G036082P06LogK : Rat) * L2.lo))) = N3.frac (741333185527) 1099511627776 := root129_rdn_cert (741333185527 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (14487615404344183741720718330482133623570975899101126800860292433843813804866697123131439959604733912140866467918582855049192219765168078848000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((741333185529 : Int)-1) * 14487615404344183741720718330482133623570975899101126800860292433843813804866697123131439959604733912140866467918582855049192219765168078848000000000000000000000 < (9768109592563967266749502414238876119739695029635981468588215556753231598404877104288043942806421048981180652587499140505706589160688889973294689904160068881089 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7370291899360483865086539263777577352522302170783618589841098732133982341996865226656022393929152784638282565407640243412423055328093154516190769506449373528063 rfl
  have hInt119 : (9768109592563967266749502414238876119739695029635981468588215556753231598404877104288043942806421048981180652587499140505706589160688889973294689904160068881089 : Int) * 1099511627776 ≤ (741333185529 : Int) * 14487615404344183741720718330482133623570975899101126800860292433843813804866697123131439959604733912140866467918582855049192219765168078848000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7117323504983699876634179066704556271048673728317508211019193701709831462869831896475417565675581127502583902510942611636769164437074924331809230493550626471936 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS002G036082P06LogY * q11EdgeS002G036082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS002G036082P06LogY) * q11EdgeS002G036082P06LogP6) / ((1 : Rat) - (q11EdgeS002G036082P06LogY ^ 2))))) + ((q11EdgeS002G036082P06LogUp - q11EdgeS002G036082P06LogDown) / q11EdgeS002G036082P06LogDown)) + ((q11EdgeS002G036082P06LogK : Rat) * L2.hi))) = N3.frac (741333185529) 1099511627776 := root129_rup_cert (741333185529 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS002G036082P06LogPositive.lo = N3.frac (741333185527) (1099511627776) := rfl
  have hBridge122 : q11EdgeS002G036082P06LogPositive.hi = N3.frac (741333185529) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (741333185527 : Int) * 1099511627776 = (741333185527 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS002G036082P06LogY * q11EdgeS002G036082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS002G036082P06LogY) * q11EdgeS002G036082P06LogP6) / ((1 : Rat) - (q11EdgeS002G036082P06LogY ^ 2))))) + ((q11EdgeS002G036082P06LogK : Rat) * L2.lo))) = q11EdgeS002G036082P06LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (741333185529 : Int) * 1099511627776 = (741333185529 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS002G036082P06LogY * q11EdgeS002G036082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS002G036082P06LogY) * q11EdgeS002G036082P06LogP6) / ((1 : Rat) - (q11EdgeS002G036082P06LogY ^ 2))))) + ((q11EdgeS002G036082P06LogUp - q11EdgeS002G036082P06LogDown) / q11EdgeS002G036082P06LogDown)) + ((q11EdgeS002G036082P06LogK : Rat) * L2.hi))) = q11EdgeS002G036082P06LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS002G036082P06LogValue : QI := ⟨((741333185527 : Rat) / 1099511627776), ((741333185529 : Rat) / 1099511627776)⟩
theorem q11EdgeS002G036082P06LogValue_exact : logI q11EdgeS002G036082P06LogArgument = q11EdgeS002G036082P06LogValue := by
  refine q11LogI082_exact q11EdgeS002G036082P06LogArgument q11EdgeS002G036082P06LogK q11EdgeS002G036082P06LogPositive q11EdgeS002G036082P06LogValue q11EdgeS002G036082P06LogK_exact q11EdgeS002G036082P06LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G036082P06LogArgument = N3.frac (49854269253866813269639888403539792748610801) (25402955620278014310395841134808420025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (25402955620278014310395841134808420025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25402955620278014310395841134808420024999999 rfl
  have hInt7 : (0 : Int) * 25402955620278014310395841134808420025000000 < (49854269253866813269639888403539792748610801 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 49854269253866813269639888403539792748610800 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS002G036082P06LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G036082P06LogPositive.lo = N3.frac (741333185527) (1099511627776) := rfl
  have hBridge10 : q11EdgeS002G036082P06LogPositive.hi = N3.frac (741333185529) (1099511627776) := rfl
  have hBridge11 : q11EdgeS002G036082P06LogValue.lo = N3.frac (741333185527) (1099511627776) := rfl
  have hBridge12 : q11EdgeS002G036082P06LogValue.hi = N3.frac (741333185529) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (741333185527 : Int) * 1099511627776 = (741333185527 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS002G036082P06LogPositive.lo = q11EdgeS002G036082P06LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (741333185529 : Int) * 1099511627776 = (741333185529 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS002G036082P06LogPositive.hi = q11EdgeS002G036082P06LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS002G036082P06AtanMagnitude : Rat := ((2328612438702340935283 : Rat) / 341946429650000000000)
def q11EdgeS002G036082P06AtanReduced : Rat := ((341946429650000000000 : Rat) / 2328612438702340935283)
def q11EdgeS002G036082P06AtanRatio : Rat := ((-960826720102340935283 : Rat) / 9656396184459363741132)
def q11EdgeS002G036082P06AtanDown : Rat := ((-13675393631 : Rat) / 137438953472)
def q11EdgeS002G036082P06AtanUp : Rat := ((-109403149047 : Rat) / 1099511627776)
def q11EdgeS002G036082P06AtanIndex : Nat := 1
theorem q11EdgeS002G036082P06AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS002G036082P06AtanArgument = q11EdgeS002G036082P06AtanMagnitude := by
  have hBridge1 : q11EdgeS002G036082P06AtanArgument = N3.frac (2328612438702340935283) (341946429650000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (341946429650000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 341946429649999999999 rfl
  have hInt5 : (0 : Int) * 341946429650000000000 ≤ (2328612438702340935283 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2328612438702340935283 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS002G036082P06AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS002G036082P06AtanMagnitude = N3.frac (2328612438702340935283) (341946429650000000000) := rfl
  have hInt8 : (341946429650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (341946429650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2328612438702340935283 : Int) * 341946429650000000000 = (2328612438702340935283 : Int) * 341946429650000000000 := rfl
  have hBridge11 : q11EdgeS002G036082P06AtanArgument = q11EdgeS002G036082P06AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS002G036082P06AtanReduced_exact : q11AtanPArg082 q11EdgeS002G036082P06AtanMagnitude = q11EdgeS002G036082P06AtanReduced := by
  have hBridge1 : q11EdgeS002G036082P06AtanMagnitude = N3.frac (2328612438702340935283) (341946429650000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (341946429650000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 341946429649999999999 rfl
  have hInt5 : (1 : Int) * 341946429650000000000 < (2328612438702340935283 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1986666009052340935282 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS002G036082P06AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (341946429650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (2328612438702340935283 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2328612438702340935283 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 341946429650000000000 * (2328612438702340935283 : Int) = (341946429650000000000 : Int) * 1 * (2328612438702340935283 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS002G036082P06AtanMagnitude) = N3.frac (341946429650000000000) (2328612438702340935283) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS002G036082P06AtanReduced = N3.frac (341946429650000000000) (2328612438702340935283) := rfl
  have hInt14 : (2328612438702340935283 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (2328612438702340935283 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (341946429650000000000 : Int) * 2328612438702340935283 = (341946429650000000000 : Int) * 2328612438702340935283 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS002G036082P06AtanMagnitude) = q11EdgeS002G036082P06AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS002G036082P06AtanIndex_exact : atIdx q11EdgeS002G036082P06AtanReduced = q11EdgeS002G036082P06AtanIndex := by
  have hBridge1 : q11EdgeS002G036082P06AtanReduced = N3.frac (341946429650000000000) (2328612438702340935283) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (2328612438702340935283 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2328612438702340935282 rfl
  have hInt12 : (1 : Int) * 2328612438702340935283 ≤ (341946429650000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 406958998497659064717 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS002G036082P06AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (2328612438702340935283 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2328612438702340935282 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (341946429650000000000 : Int) * 8 < (3 : Int) * 2328612438702340935283 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4250265878907022805848 rfl
  have hBridge25 : q11EdgeS002G036082P06AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS002G036082P06AtanIndex]
theorem q11EdgeS002G036082P06AtanRatio_exact : (q11EdgeS002G036082P06AtanReduced - (q11EdgeS002G036082P06AtanIndex : Rat) / 4) / (1 + q11EdgeS002G036082P06AtanReduced * ((q11EdgeS002G036082P06AtanIndex : Rat) / 4)) = q11EdgeS002G036082P06AtanRatio := by
  have hBridge1 : q11EdgeS002G036082P06AtanReduced = N3.frac (341946429650000000000) (2328612438702340935283) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS002G036082P06AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS002G036082P06AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS002G036082P06AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS002G036082P06AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (2328612438702340935283 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9314449754809363741132 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((341946429650000000000 : Int) * 4 - (1 : Int) * 2328612438702340935283) * (9314449754809363741132 : Int) = (-960826720102340935283 : Int) * 2328612438702340935283 * 4 := rfl
  have hBridge16 : (q11EdgeS002G036082P06AtanReduced - ((q11EdgeS002G036082P06AtanIndex : Rat) / (4 : Rat))) = N3.frac (-960826720102340935283) (9314449754809363741132) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (2328612438702340935283 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2328612438702340935283 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (341946429650000000000 : Int) * (1 : Int) * (2328612438702340935283 : Int) = (85486607412500000000 : Int) * 2328612438702340935283 * 4 := rfl
  have hBridge22 : (q11EdgeS002G036082P06AtanReduced * ((q11EdgeS002G036082P06AtanIndex : Rat) / (4 : Rat))) = N3.frac (85486607412500000000) (2328612438702340935283) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2328612438702340935283 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2328612438702340935283 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 2328612438702340935283 + (85486607412500000000 : Int) * 1) * (2328612438702340935283 : Int) = (2414099046114840935283 : Int) * 1 * 2328612438702340935283 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS002G036082P06AtanReduced * ((q11EdgeS002G036082P06AtanIndex : Rat) / (4 : Rat)))) = N3.frac (2414099046114840935283) (2328612438702340935283) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (9314449754809363741132 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (2328612438702340935283 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (9656396184459363741132 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2414099046114840935283 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-960826720102340935283 : Int) * 2328612438702340935283 * (9656396184459363741132 : Int) = (-960826720102340935283 : Int) * 9314449754809363741132 * (2414099046114840935283 : Int) := rfl
  have hBridge33 : ((q11EdgeS002G036082P06AtanReduced - ((q11EdgeS002G036082P06AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G036082P06AtanReduced * ((q11EdgeS002G036082P06AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-960826720102340935283) (9656396184459363741132) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS002G036082P06AtanRatio = N3.frac (-960826720102340935283) (9656396184459363741132) := rfl
  have hInt35 : (9656396184459363741132 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (9656396184459363741132 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-960826720102340935283 : Int) * 9656396184459363741132 = (-960826720102340935283 : Int) * 9656396184459363741132 := rfl
  have hBridge38 : ((q11EdgeS002G036082P06AtanReduced - ((q11EdgeS002G036082P06AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G036082P06AtanReduced * ((q11EdgeS002G036082P06AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS002G036082P06AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS002G036082P06AtanDown_exact : rdn q11EdgeS002G036082P06AtanRatio = q11EdgeS002G036082P06AtanDown := by
  have hBridge1 : q11EdgeS002G036082P06AtanRatio = N3.frac (-960826720102340935283) (9656396184459363741132) := rfl
  have hInt2 : 0 < (9656396184459363741132 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-109403149048 : Int) * 9656396184459363741132 ≤ (-960826720102340935283 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4546249609181483021728 rfl
  have hInt4 : (-960826720102340935283 : Int) * 1099511627776 < ((-109403149048 : Int)+1) * 9656396184459363741132 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5110146575277880719403 rfl
  have hBridge5 : (rdn q11EdgeS002G036082P06AtanRatio) = N3.frac (-109403149048) 1099511627776 := root129_rdn_cert (-109403149048 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G036082P06AtanDown = N3.frac (-13675393631) (137438953472) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-109403149048 : Int) * 137438953472 = (-13675393631 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS002G036082P06AtanRatio) = q11EdgeS002G036082P06AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS002G036082P06AtanUp_exact : rup q11EdgeS002G036082P06AtanRatio = q11EdgeS002G036082P06AtanUp := by
  have hBridge1 : q11EdgeS002G036082P06AtanRatio = N3.frac (-960826720102340935283) (9656396184459363741132) := rfl
  have hInt2 : 0 < (9656396184459363741132 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-109403149047 : Int)-1) * 9656396184459363741132 < (-960826720102340935283 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4546249609181483021727 rfl
  have hInt4 : (-960826720102340935283 : Int) * 1099511627776 ≤ (-109403149047 : Int) * 9656396184459363741132 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5110146575277880719404 rfl
  have hBridge5 : (rup q11EdgeS002G036082P06AtanRatio) = N3.frac (-109403149047) 1099511627776 := root129_rup_cert (-109403149047 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G036082P06AtanUp = N3.frac (-109403149047) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-109403149047 : Int) * 1099511627776 = (-109403149047 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS002G036082P06AtanRatio) = q11EdgeS002G036082P06AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS002G036082P06AtanH0 : Rat := ((8305666580038101898182978217883902796365485927232540108793590964939213746713007581584007081320377675266482855508997 : Rat) / (3465 * 2 ^ 370))
def q11EdgeS002G036082P06AtanH1 : Rat := ((146181146561323729157530330297340904686401645141898312848874293714821448866424610333395021883 : Rat) / (3465 * 2 ^ 296))
def q11EdgeS002G036082P06AtanH2 : Rat := ((4638031863712638329504497936238163474834125312132746252653790146687877 : Rat) / (3465 * 2 ^ 222))
def q11EdgeS002G036082P06AtanH3 : Rat := ((35054570567272873513853662313607269336174006719 : Rat) / (693 * 2 ^ 148))
def q11EdgeS002G036082P06AtanH4 : Rat := ((206100977727599231125175 : Rat) / (99 * 2 ^ 74))
def q11EdgeS002G036082P06AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G036082P06AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G036082P06AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G036082P06AtanP1 : Rat := ((187016390962795364161 : Rat) / (1 * 2 ^ 74))
def q11EdgeS002G036082P06AtanP2 : Rat := ((34975130488749127555226110829912603233921 : Rat) / (1 * 2 ^ 148))
def q11EdgeS002G036082P06AtanP3 : Rat := ((6540922677458690946521623059055122087491681727596475462905281 : Rat) / (1 * 2 ^ 222))
def q11EdgeS002G036082P06AtanP4 : Rat := ((1223259752705028786136940497335885593215709550522924429775682761123581067445034241 : Rat) / (1 * 2 ^ 296))
def q11EdgeS002G036082P06AtanP5 : Rat := ((228769624160936037498545652421265355643102911480872526821181354115126230644305034533356833914709236801 : Rat) / (1 * 2 ^ 370))
def q11EdgeS002G036082P06AtanP6 : Rat := ((42783669472493370356886154460060418975254744370456778023501524628742093612901356768920673044867462976848643250249177688961 : Rat) / (1 * 2 ^ 444))
theorem q11EdgeS002G036082P06AtanH6_exact : hsum (-q11EdgeS002G036082P06AtanDown ^ 2) 6 0 = q11EdgeS002G036082P06AtanH6 := by
  have hBridge1 : q11EdgeS002G036082P06AtanDown = N3.frac (-13675393631) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-13675393631 : Int) * (-13675393631 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (187016390962795364161 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS002G036082P06AtanDown * q11EdgeS002G036082P06AtanDown) = N3.frac (187016390962795364161) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G036082P06AtanDown ^ 2) = (q11EdgeS002G036082P06AtanDown * q11EdgeS002G036082P06AtanDown) := pow_two q11EdgeS002G036082P06AtanDown
  have hBridge8 : (q11EdgeS002G036082P06AtanDown ^ 2) = N3.frac (187016390962795364161) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G036082P06AtanDown ^ 2)) = N3.frac (-187016390962795364161) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (187016390962795364161) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G036082P06AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS002G036082P06AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS002G036082P06AtanH5_exact : hsum (-q11EdgeS002G036082P06AtanDown ^ 2) 5 1 = q11EdgeS002G036082P06AtanH5 := by
  have hBridge1 : q11EdgeS002G036082P06AtanDown = N3.frac (-13675393631) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-13675393631 : Int) * (-13675393631 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (187016390962795364161 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS002G036082P06AtanDown * q11EdgeS002G036082P06AtanDown) = N3.frac (187016390962795364161) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G036082P06AtanDown ^ 2) = (q11EdgeS002G036082P06AtanDown * q11EdgeS002G036082P06AtanDown) := pow_two q11EdgeS002G036082P06AtanDown
  have hBridge8 : (q11EdgeS002G036082P06AtanDown ^ 2) = N3.frac (187016390962795364161) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G036082P06AtanDown ^ 2)) = N3.frac (-187016390962795364161) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (187016390962795364161) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G036082P06AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G036082P06AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-187016390962795364161 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS002G036082P06AtanDown ^ 2)) * q11EdgeS002G036082P06AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G036082P06AtanDown ^ 2)) * q11EdgeS002G036082P06AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G036082P06AtanDown ^ 2)) * q11EdgeS002G036082P06AtanH6)) = q11EdgeS002G036082P06AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G036082P06AtanDown ^ 2) 5 0 q11EdgeS002G036082P06AtanH6 q11EdgeS002G036082P06AtanH5 q11EdgeS002G036082P06AtanH6_exact hBridge33
private theorem root158SharedFracBridge_d3e57730a5bf3016 : q11EdgeS002G036082P06AtanH4 = N3.frac (206100977727599231125175) (((99 * 2 ^ 74 : Nat) : Int)) := by simp only [q11EdgeS002G036082P06AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G036082P06AtanH4_exact : hsum (-q11EdgeS002G036082P06AtanDown ^ 2) 4 2 = q11EdgeS002G036082P06AtanH4 := by
  have hBridge1 : q11EdgeS002G036082P06AtanDown = N3.frac (-13675393631) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-13675393631 : Int) * (-13675393631 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (187016390962795364161 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS002G036082P06AtanDown * q11EdgeS002G036082P06AtanDown) = N3.frac (187016390962795364161) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G036082P06AtanDown ^ 2) = (q11EdgeS002G036082P06AtanDown * q11EdgeS002G036082P06AtanDown) := pow_two q11EdgeS002G036082P06AtanDown
  have hBridge8 : (q11EdgeS002G036082P06AtanDown ^ 2) = N3.frac (187016390962795364161) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G036082P06AtanDown ^ 2)) = N3.frac (-187016390962795364161) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (187016390962795364161) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G036082P06AtanH4 = N3.frac (206100977727599231125175) (((99 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_d3e57730a5bf3016
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G036082P06AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-187016390962795364161 : Int) * (1 : Int) * (((11 * 2 ^ 74 : Nat) : Int) : Int) = (-187016390962795364161 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS002G036082P06AtanDown ^ 2)) * q11EdgeS002G036082P06AtanH5) = N3.frac (-187016390962795364161) (((11 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 74 : Nat) : Int) + (-187016390962795364161 : Int) * 9) * (((99 * 2 ^ 74 : Nat) : Int) : Int) = (206100977727599231125175 : Int) * 9 * ((11 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G036082P06AtanDown ^ 2)) * q11EdgeS002G036082P06AtanH5)) = N3.frac (206100977727599231125175) (((99 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (206100977727599231125175 : Int) * ((99 * 2 ^ 74 : Nat) : Int) = (206100977727599231125175 : Int) * ((99 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G036082P06AtanDown ^ 2)) * q11EdgeS002G036082P06AtanH5)) = q11EdgeS002G036082P06AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G036082P06AtanDown ^ 2) 4 1 q11EdgeS002G036082P06AtanH5 q11EdgeS002G036082P06AtanH4 q11EdgeS002G036082P06AtanH5_exact hBridge33
private theorem root158SharedFracBridge_0edeea175fb1a996 : q11EdgeS002G036082P06AtanH3 = N3.frac (35054570567272873513853662313607269336174006719) (((693 * 2 ^ 148 : Nat) : Int)) := by simp only [q11EdgeS002G036082P06AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G036082P06AtanH3_exact : hsum (-q11EdgeS002G036082P06AtanDown ^ 2) 3 3 = q11EdgeS002G036082P06AtanH3 := by
  have hBridge1 : q11EdgeS002G036082P06AtanDown = N3.frac (-13675393631) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-13675393631 : Int) * (-13675393631 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (187016390962795364161 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS002G036082P06AtanDown * q11EdgeS002G036082P06AtanDown) = N3.frac (187016390962795364161) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G036082P06AtanDown ^ 2) = (q11EdgeS002G036082P06AtanDown * q11EdgeS002G036082P06AtanDown) := pow_two q11EdgeS002G036082P06AtanDown
  have hBridge8 : (q11EdgeS002G036082P06AtanDown ^ 2) = N3.frac (187016390962795364161) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G036082P06AtanDown ^ 2)) = N3.frac (-187016390962795364161) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (187016390962795364161) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G036082P06AtanH3 = N3.frac (35054570567272873513853662313607269336174006719) (((693 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_0edeea175fb1a996
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G036082P06AtanH4 = N3.frac (206100977727599231125175) (((99 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_d3e57730a5bf3016
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-187016390962795364161 : Int) * (206100977727599231125175 : Int) * (((99 * 2 ^ 148 : Nat) : Int) : Int) = (-38544261028519077476987918609676469899853175 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((99 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G036082P06AtanDown ^ 2)) * q11EdgeS002G036082P06AtanH4) = N3.frac (-38544261028519077476987918609676469899853175) (((99 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 148 : Nat) : Int) + (-38544261028519077476987918609676469899853175 : Int) * 7) * (((693 * 2 ^ 148 : Nat) : Int) : Int) = (35054570567272873513853662313607269336174006719 : Int) * 7 * ((99 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G036082P06AtanDown ^ 2)) * q11EdgeS002G036082P06AtanH4)) = N3.frac (35054570567272873513853662313607269336174006719) (((693 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (35054570567272873513853662313607269336174006719 : Int) * ((693 * 2 ^ 148 : Nat) : Int) = (35054570567272873513853662313607269336174006719 : Int) * ((693 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G036082P06AtanDown ^ 2)) * q11EdgeS002G036082P06AtanH4)) = q11EdgeS002G036082P06AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G036082P06AtanDown ^ 2) 3 2 q11EdgeS002G036082P06AtanH4 q11EdgeS002G036082P06AtanH3 q11EdgeS002G036082P06AtanH4_exact hBridge33
private theorem root158SharedFracBridge_49dee2e583fac5ae : q11EdgeS002G036082P06AtanH2 = N3.frac (4638031863712638329504497936238163474834125312132746252653790146687877) (((3465 * 2 ^ 222 : Nat) : Int)) := by simp only [q11EdgeS002G036082P06AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G036082P06AtanH2_exact : hsum (-q11EdgeS002G036082P06AtanDown ^ 2) 2 4 = q11EdgeS002G036082P06AtanH2 := by
  have hBridge1 : q11EdgeS002G036082P06AtanDown = N3.frac (-13675393631) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-13675393631 : Int) * (-13675393631 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (187016390962795364161 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS002G036082P06AtanDown * q11EdgeS002G036082P06AtanDown) = N3.frac (187016390962795364161) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G036082P06AtanDown ^ 2) = (q11EdgeS002G036082P06AtanDown * q11EdgeS002G036082P06AtanDown) := pow_two q11EdgeS002G036082P06AtanDown
  have hBridge8 : (q11EdgeS002G036082P06AtanDown ^ 2) = N3.frac (187016390962795364161) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G036082P06AtanDown ^ 2)) = N3.frac (-187016390962795364161) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (187016390962795364161) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G036082P06AtanH2 = N3.frac (4638031863712638329504497936238163474834125312132746252653790146687877) (((3465 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_49dee2e583fac5ae
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G036082P06AtanH3 = N3.frac (35054570567272873513853662313607269336174006719) (((693 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_0edeea175fb1a996
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-187016390962795364161 : Int) * (35054570567272873513853662313607269336174006719 : Int) * (((693 * 2 ^ 222 : Nat) : Int) : Int) = (-6555779274242002984312485517597507874701991814481585939482065797759 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((693 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G036082P06AtanDown ^ 2)) * q11EdgeS002G036082P06AtanH3) = N3.frac (-6555779274242002984312485517597507874701991814481585939482065797759) (((693 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 222 : Nat) : Int) + (-6555779274242002984312485517597507874701991814481585939482065797759 : Int) * 5) * (((3465 * 2 ^ 222 : Nat) : Int) : Int) = (4638031863712638329504497936238163474834125312132746252653790146687877 : Int) * 5 * ((693 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G036082P06AtanDown ^ 2)) * q11EdgeS002G036082P06AtanH3)) = N3.frac (4638031863712638329504497936238163474834125312132746252653790146687877) (((3465 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (4638031863712638329504497936238163474834125312132746252653790146687877 : Int) * ((3465 * 2 ^ 222 : Nat) : Int) = (4638031863712638329504497936238163474834125312132746252653790146687877 : Int) * ((3465 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G036082P06AtanDown ^ 2)) * q11EdgeS002G036082P06AtanH3)) = q11EdgeS002G036082P06AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G036082P06AtanDown ^ 2) 2 3 q11EdgeS002G036082P06AtanH3 q11EdgeS002G036082P06AtanH2 q11EdgeS002G036082P06AtanH3_exact hBridge33
private theorem root158SharedFracBridge_1416fe4e42119f9d : q11EdgeS002G036082P06AtanH1 = N3.frac (146181146561323729157530330297340904686401645141898312848874293714821448866424610333395021883) (((3465 * 2 ^ 296 : Nat) : Int)) := by simp only [q11EdgeS002G036082P06AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G036082P06AtanH1_exact : hsum (-q11EdgeS002G036082P06AtanDown ^ 2) 1 5 = q11EdgeS002G036082P06AtanH1 := by
  have hBridge1 : q11EdgeS002G036082P06AtanDown = N3.frac (-13675393631) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-13675393631 : Int) * (-13675393631 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (187016390962795364161 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS002G036082P06AtanDown * q11EdgeS002G036082P06AtanDown) = N3.frac (187016390962795364161) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G036082P06AtanDown ^ 2) = (q11EdgeS002G036082P06AtanDown * q11EdgeS002G036082P06AtanDown) := pow_two q11EdgeS002G036082P06AtanDown
  have hBridge8 : (q11EdgeS002G036082P06AtanDown ^ 2) = N3.frac (187016390962795364161) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G036082P06AtanDown ^ 2)) = N3.frac (-187016390962795364161) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (187016390962795364161) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G036082P06AtanH1 = N3.frac (146181146561323729157530330297340904686401645141898312848874293714821448866424610333395021883) (((3465 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_1416fe4e42119f9d
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G036082P06AtanH2 = N3.frac (4638031863712638329504497936238163474834125312132746252653790146687877) (((3465 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_49dee2e583fac5ae
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-187016390962795364161 : Int) * (4638031863712638329504497936238163474834125312132746252653790146687877 : Int) * (((3465 * 2 ^ 296 : Nat) : Int) : Int) = (-867387980321985194973092834711081314501229525861460243922094972947951210241258144218976197 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((3465 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G036082P06AtanDown ^ 2)) * q11EdgeS002G036082P06AtanH2) = N3.frac (-867387980321985194973092834711081314501229525861460243922094972947951210241258144218976197) (((3465 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 296 : Nat) : Int) + (-867387980321985194973092834711081314501229525861460243922094972947951210241258144218976197 : Int) * 3) * (((3465 * 2 ^ 296 : Nat) : Int) : Int) = (146181146561323729157530330297340904686401645141898312848874293714821448866424610333395021883 : Int) * 3 * ((3465 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G036082P06AtanDown ^ 2)) * q11EdgeS002G036082P06AtanH2)) = N3.frac (146181146561323729157530330297340904686401645141898312848874293714821448866424610333395021883) (((3465 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (146181146561323729157530330297340904686401645141898312848874293714821448866424610333395021883 : Int) * ((3465 * 2 ^ 296 : Nat) : Int) = (146181146561323729157530330297340904686401645141898312848874293714821448866424610333395021883 : Int) * ((3465 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G036082P06AtanDown ^ 2)) * q11EdgeS002G036082P06AtanH2)) = q11EdgeS002G036082P06AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G036082P06AtanDown ^ 2) 1 4 q11EdgeS002G036082P06AtanH2 q11EdgeS002G036082P06AtanH1 q11EdgeS002G036082P06AtanH2_exact hBridge33
private theorem root158SharedFracBridge_6538b50252a05032 : q11EdgeS002G036082P06AtanH0 = N3.frac (8305666580038101898182978217883902796365485927232540108793590964939213746713007581584007081320377675266482855508997) (((3465 * 2 ^ 370 : Nat) : Int)) := by simp only [q11EdgeS002G036082P06AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G036082P06AtanH0_exact : hsum (-q11EdgeS002G036082P06AtanDown ^ 2) 0 6 = q11EdgeS002G036082P06AtanH0 := by
  have hBridge1 : q11EdgeS002G036082P06AtanDown = N3.frac (-13675393631) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-13675393631 : Int) * (-13675393631 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (187016390962795364161 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS002G036082P06AtanDown * q11EdgeS002G036082P06AtanDown) = N3.frac (187016390962795364161) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G036082P06AtanDown ^ 2) = (q11EdgeS002G036082P06AtanDown * q11EdgeS002G036082P06AtanDown) := pow_two q11EdgeS002G036082P06AtanDown
  have hBridge8 : (q11EdgeS002G036082P06AtanDown ^ 2) = N3.frac (187016390962795364161) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G036082P06AtanDown ^ 2)) = N3.frac (-187016390962795364161) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (187016390962795364161) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G036082P06AtanH0 = N3.frac (8305666580038101898182978217883902796365485927232540108793590964939213746713007581584007081320377675266482855508997) (((3465 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_6538b50252a05032
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G036082P06AtanH1 = N3.frac (146181146561323729157530330297340904686401645141898312848874293714821448866424610333395021883) (((3465 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_1416fe4e42119f9d
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-187016390962795364161 : Int) * (146181146561323729157530330297340904686401645141898312848874293714821448866424610333395021883 : Int) * (((3465 * 2 ^ 370 : Nat) : Int) : Int) = (-27338270456702207685361256420151270687815865502004123655190568612509027837641513176151156788523246083307548935163 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((3465 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G036082P06AtanDown ^ 2)) * q11EdgeS002G036082P06AtanH1) = N3.frac (-27338270456702207685361256420151270687815865502004123655190568612509027837641513176151156788523246083307548935163) (((3465 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 370 : Nat) : Int) + (-27338270456702207685361256420151270687815865502004123655190568612509027837641513176151156788523246083307548935163 : Int) * 1) * (((3465 * 2 ^ 370 : Nat) : Int) : Int) = (8305666580038101898182978217883902796365485927232540108793590964939213746713007581584007081320377675266482855508997 : Int) * 1 * ((3465 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G036082P06AtanDown ^ 2)) * q11EdgeS002G036082P06AtanH1)) = N3.frac (8305666580038101898182978217883902796365485927232540108793590964939213746713007581584007081320377675266482855508997) (((3465 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8305666580038101898182978217883902796365485927232540108793590964939213746713007581584007081320377675266482855508997 : Int) * ((3465 * 2 ^ 370 : Nat) : Int) = (8305666580038101898182978217883902796365485927232540108793590964939213746713007581584007081320377675266482855508997 : Int) * ((3465 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G036082P06AtanDown ^ 2)) * q11EdgeS002G036082P06AtanH1)) = q11EdgeS002G036082P06AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G036082P06AtanDown ^ 2) 0 5 q11EdgeS002G036082P06AtanH1 q11EdgeS002G036082P06AtanH0 q11EdgeS002G036082P06AtanH1_exact hBridge33
theorem q11EdgeS002G036082P06AtanP0_exact : (q11EdgeS002G036082P06AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS002G036082P06AtanP0 := by
  have hBridge1 : q11EdgeS002G036082P06AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G036082P06AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_1f8c8bc3f0acb48d : q11EdgeS002G036082P06AtanP1 = N3.frac (187016390962795364161) (((1 * 2 ^ 74 : Nat) : Int)) := by simp only [q11EdgeS002G036082P06AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G036082P06AtanP1_exact : (q11EdgeS002G036082P06AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS002G036082P06AtanP1 := by
  have hBridge1 : q11EdgeS002G036082P06AtanP1 = N3.frac (187016390962795364161) (((1 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_1f8c8bc3f0acb48d
  have hBridge2 : q11EdgeS002G036082P06AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G036082P06AtanDown = N3.frac (-13675393631) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-13675393631 : Int) * (-13675393631 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (187016390962795364161 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS002G036082P06AtanDown * q11EdgeS002G036082P06AtanDown) = N3.frac (187016390962795364161) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G036082P06AtanDown ^ 2) = (q11EdgeS002G036082P06AtanDown * q11EdgeS002G036082P06AtanDown) := pow_two q11EdgeS002G036082P06AtanDown
  have hBridge10 : (q11EdgeS002G036082P06AtanDown ^ 2) = N3.frac (187016390962795364161) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (187016390962795364161 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (187016390962795364161 : Int) * 1 * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G036082P06AtanP0 * (q11EdgeS002G036082P06AtanDown ^ 2)) = N3.frac (187016390962795364161) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (187016390962795364161 : Int) * ((1 * 2 ^ 74 : Nat) : Int) = (187016390962795364161 : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G036082P06AtanP0 * (q11EdgeS002G036082P06AtanDown ^ 2)) = q11EdgeS002G036082P06AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G036082P06AtanDown ^ 2) 0 q11EdgeS002G036082P06AtanP0 q11EdgeS002G036082P06AtanP1 q11EdgeS002G036082P06AtanP0_exact hBridge19
private theorem root158SharedFracBridge_a2f8bb53e420ce92 : q11EdgeS002G036082P06AtanP2 = N3.frac (34975130488749127555226110829912603233921) (((1 * 2 ^ 148 : Nat) : Int)) := by simp only [q11EdgeS002G036082P06AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G036082P06AtanP2_exact : (q11EdgeS002G036082P06AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS002G036082P06AtanP2 := by
  have hBridge1 : q11EdgeS002G036082P06AtanP2 = N3.frac (34975130488749127555226110829912603233921) (((1 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_a2f8bb53e420ce92
  have hBridge2 : q11EdgeS002G036082P06AtanP1 = N3.frac (187016390962795364161) (((1 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_1f8c8bc3f0acb48d
  have hBridge3 : q11EdgeS002G036082P06AtanDown = N3.frac (-13675393631) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-13675393631 : Int) * (-13675393631 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (187016390962795364161 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS002G036082P06AtanDown * q11EdgeS002G036082P06AtanDown) = N3.frac (187016390962795364161) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G036082P06AtanDown ^ 2) = (q11EdgeS002G036082P06AtanDown * q11EdgeS002G036082P06AtanDown) := pow_two q11EdgeS002G036082P06AtanDown
  have hBridge10 : (q11EdgeS002G036082P06AtanDown ^ 2) = N3.frac (187016390962795364161) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (187016390962795364161 : Int) * (187016390962795364161 : Int) * (((1 * 2 ^ 148 : Nat) : Int) : Int) = (34975130488749127555226110829912603233921 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G036082P06AtanP1 * (q11EdgeS002G036082P06AtanDown ^ 2)) = N3.frac (34975130488749127555226110829912603233921) (((1 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (34975130488749127555226110829912603233921 : Int) * ((1 * 2 ^ 148 : Nat) : Int) = (34975130488749127555226110829912603233921 : Int) * ((1 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G036082P06AtanP1 * (q11EdgeS002G036082P06AtanDown ^ 2)) = q11EdgeS002G036082P06AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G036082P06AtanDown ^ 2) 1 q11EdgeS002G036082P06AtanP1 q11EdgeS002G036082P06AtanP2 q11EdgeS002G036082P06AtanP1_exact hBridge19
private theorem root158SharedFracBridge_371aeb20b978edc5 : q11EdgeS002G036082P06AtanP3 = N3.frac (6540922677458690946521623059055122087491681727596475462905281) (((1 * 2 ^ 222 : Nat) : Int)) := by simp only [q11EdgeS002G036082P06AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G036082P06AtanP3_exact : (q11EdgeS002G036082P06AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS002G036082P06AtanP3 := by
  have hBridge1 : q11EdgeS002G036082P06AtanP3 = N3.frac (6540922677458690946521623059055122087491681727596475462905281) (((1 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_371aeb20b978edc5
  have hBridge2 : q11EdgeS002G036082P06AtanP2 = N3.frac (34975130488749127555226110829912603233921) (((1 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_a2f8bb53e420ce92
  have hBridge3 : q11EdgeS002G036082P06AtanDown = N3.frac (-13675393631) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-13675393631 : Int) * (-13675393631 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (187016390962795364161 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS002G036082P06AtanDown * q11EdgeS002G036082P06AtanDown) = N3.frac (187016390962795364161) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G036082P06AtanDown ^ 2) = (q11EdgeS002G036082P06AtanDown * q11EdgeS002G036082P06AtanDown) := pow_two q11EdgeS002G036082P06AtanDown
  have hBridge10 : (q11EdgeS002G036082P06AtanDown ^ 2) = N3.frac (187016390962795364161) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (34975130488749127555226110829912603233921 : Int) * (187016390962795364161 : Int) * (((1 * 2 ^ 222 : Nat) : Int) : Int) = (6540922677458690946521623059055122087491681727596475462905281 : Int) * ((1 * 2 ^ 148 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G036082P06AtanP2 * (q11EdgeS002G036082P06AtanDown ^ 2)) = N3.frac (6540922677458690946521623059055122087491681727596475462905281) (((1 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (6540922677458690946521623059055122087491681727596475462905281 : Int) * ((1 * 2 ^ 222 : Nat) : Int) = (6540922677458690946521623059055122087491681727596475462905281 : Int) * ((1 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G036082P06AtanP2 * (q11EdgeS002G036082P06AtanDown ^ 2)) = q11EdgeS002G036082P06AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G036082P06AtanDown ^ 2) 2 q11EdgeS002G036082P06AtanP2 q11EdgeS002G036082P06AtanP3 q11EdgeS002G036082P06AtanP2_exact hBridge19
private theorem root158SharedFracBridge_2cf421609c734d8d : q11EdgeS002G036082P06AtanP4 = N3.frac (1223259752705028786136940497335885593215709550522924429775682761123581067445034241) (((1 * 2 ^ 296 : Nat) : Int)) := by simp only [q11EdgeS002G036082P06AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G036082P06AtanP4_exact : (q11EdgeS002G036082P06AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS002G036082P06AtanP4 := by
  have hBridge1 : q11EdgeS002G036082P06AtanP4 = N3.frac (1223259752705028786136940497335885593215709550522924429775682761123581067445034241) (((1 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_2cf421609c734d8d
  have hBridge2 : q11EdgeS002G036082P06AtanP3 = N3.frac (6540922677458690946521623059055122087491681727596475462905281) (((1 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_371aeb20b978edc5
  have hBridge3 : q11EdgeS002G036082P06AtanDown = N3.frac (-13675393631) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-13675393631 : Int) * (-13675393631 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (187016390962795364161 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS002G036082P06AtanDown * q11EdgeS002G036082P06AtanDown) = N3.frac (187016390962795364161) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G036082P06AtanDown ^ 2) = (q11EdgeS002G036082P06AtanDown * q11EdgeS002G036082P06AtanDown) := pow_two q11EdgeS002G036082P06AtanDown
  have hBridge10 : (q11EdgeS002G036082P06AtanDown ^ 2) = N3.frac (187016390962795364161) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (6540922677458690946521623059055122087491681727596475462905281 : Int) * (187016390962795364161 : Int) * (((1 * 2 ^ 296 : Nat) : Int) : Int) = (1223259752705028786136940497335885593215709550522924429775682761123581067445034241 : Int) * ((1 * 2 ^ 222 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G036082P06AtanP3 * (q11EdgeS002G036082P06AtanDown ^ 2)) = N3.frac (1223259752705028786136940497335885593215709550522924429775682761123581067445034241) (((1 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1223259752705028786136940497335885593215709550522924429775682761123581067445034241 : Int) * ((1 * 2 ^ 296 : Nat) : Int) = (1223259752705028786136940497335885593215709550522924429775682761123581067445034241 : Int) * ((1 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G036082P06AtanP3 * (q11EdgeS002G036082P06AtanDown ^ 2)) = q11EdgeS002G036082P06AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G036082P06AtanDown ^ 2) 3 q11EdgeS002G036082P06AtanP3 q11EdgeS002G036082P06AtanP4 q11EdgeS002G036082P06AtanP3_exact hBridge19
private theorem root158SharedFracBridge_64e3d82481635573 : q11EdgeS002G036082P06AtanP5 = N3.frac (228769624160936037498545652421265355643102911480872526821181354115126230644305034533356833914709236801) (((1 * 2 ^ 370 : Nat) : Int)) := by simp only [q11EdgeS002G036082P06AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G036082P06AtanP5_exact : (q11EdgeS002G036082P06AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS002G036082P06AtanP5 := by
  have hBridge1 : q11EdgeS002G036082P06AtanP5 = N3.frac (228769624160936037498545652421265355643102911480872526821181354115126230644305034533356833914709236801) (((1 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_64e3d82481635573
  have hBridge2 : q11EdgeS002G036082P06AtanP4 = N3.frac (1223259752705028786136940497335885593215709550522924429775682761123581067445034241) (((1 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_2cf421609c734d8d
  have hBridge3 : q11EdgeS002G036082P06AtanDown = N3.frac (-13675393631) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-13675393631 : Int) * (-13675393631 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (187016390962795364161 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS002G036082P06AtanDown * q11EdgeS002G036082P06AtanDown) = N3.frac (187016390962795364161) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G036082P06AtanDown ^ 2) = (q11EdgeS002G036082P06AtanDown * q11EdgeS002G036082P06AtanDown) := pow_two q11EdgeS002G036082P06AtanDown
  have hBridge10 : (q11EdgeS002G036082P06AtanDown ^ 2) = N3.frac (187016390962795364161) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1223259752705028786136940497335885593215709550522924429775682761123581067445034241 : Int) * (187016390962795364161 : Int) * (((1 * 2 ^ 370 : Nat) : Int) : Int) = (228769624160936037498545652421265355643102911480872526821181354115126230644305034533356833914709236801 : Int) * ((1 * 2 ^ 296 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G036082P06AtanP4 * (q11EdgeS002G036082P06AtanDown ^ 2)) = N3.frac (228769624160936037498545652421265355643102911480872526821181354115126230644305034533356833914709236801) (((1 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (228769624160936037498545652421265355643102911480872526821181354115126230644305034533356833914709236801 : Int) * ((1 * 2 ^ 370 : Nat) : Int) = (228769624160936037498545652421265355643102911480872526821181354115126230644305034533356833914709236801 : Int) * ((1 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G036082P06AtanP4 * (q11EdgeS002G036082P06AtanDown ^ 2)) = q11EdgeS002G036082P06AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G036082P06AtanDown ^ 2) 4 q11EdgeS002G036082P06AtanP4 q11EdgeS002G036082P06AtanP5 q11EdgeS002G036082P06AtanP4_exact hBridge19
private theorem root158SharedFracBridge_ca6191bf577fe69a : q11EdgeS002G036082P06AtanP6 = N3.frac (42783669472493370356886154460060418975254744370456778023501524628742093612901356768920673044867462976848643250249177688961) (((1 * 2 ^ 444 : Nat) : Int)) := by simp only [q11EdgeS002G036082P06AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G036082P06AtanP6_exact : (q11EdgeS002G036082P06AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS002G036082P06AtanP6 := by
  have hBridge1 : q11EdgeS002G036082P06AtanP6 = N3.frac (42783669472493370356886154460060418975254744370456778023501524628742093612901356768920673044867462976848643250249177688961) (((1 * 2 ^ 444 : Nat) : Int)) := root158SharedFracBridge_ca6191bf577fe69a
  have hBridge2 : q11EdgeS002G036082P06AtanP5 = N3.frac (228769624160936037498545652421265355643102911480872526821181354115126230644305034533356833914709236801) (((1 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_64e3d82481635573
  have hBridge3 : q11EdgeS002G036082P06AtanDown = N3.frac (-13675393631) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-13675393631 : Int) * (-13675393631 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (187016390962795364161 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS002G036082P06AtanDown * q11EdgeS002G036082P06AtanDown) = N3.frac (187016390962795364161) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G036082P06AtanDown ^ 2) = (q11EdgeS002G036082P06AtanDown * q11EdgeS002G036082P06AtanDown) := pow_two q11EdgeS002G036082P06AtanDown
  have hBridge10 : (q11EdgeS002G036082P06AtanDown ^ 2) = N3.frac (187016390962795364161) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (228769624160936037498545652421265355643102911480872526821181354115126230644305034533356833914709236801 : Int) * (187016390962795364161 : Int) * (((1 * 2 ^ 444 : Nat) : Int) : Int) = (42783669472493370356886154460060418975254744370456778023501524628742093612901356768920673044867462976848643250249177688961 : Int) * ((1 * 2 ^ 370 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G036082P06AtanP5 * (q11EdgeS002G036082P06AtanDown ^ 2)) = N3.frac (42783669472493370356886154460060418975254744370456778023501524628742093612901356768920673044867462976848643250249177688961) (((1 * 2 ^ 444 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (42783669472493370356886154460060418975254744370456778023501524628742093612901356768920673044867462976848643250249177688961 : Int) * ((1 * 2 ^ 444 : Nat) : Int) = (42783669472493370356886154460060418975254744370456778023501524628742093612901356768920673044867462976848643250249177688961 : Int) * ((1 * 2 ^ 444 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G036082P06AtanP5 * (q11EdgeS002G036082P06AtanDown ^ 2)) = q11EdgeS002G036082P06AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G036082P06AtanDown ^ 2) 5 q11EdgeS002G036082P06AtanP5 q11EdgeS002G036082P06AtanP6 q11EdgeS002G036082P06AtanP5_exact hBridge19
def q11EdgeS002G036082P06AtanSeries : QI := ⟨((-27891852525165390784182013211269497310666006743321210046136316144865629240903325389280645164647583012456998793572829485157823147460150927863330230359 : Rat) / (45045 * 2 ^ 481)), ((-27891852524905551387132195170894280696966261838610520628603893949396018552874421489436460485203842138528623776360457676623674731533159821630122110889 : Rat) / (45045 * 2 ^ 481))⟩
def q11EdgeS002G036082P06AtanShifted : QI := ⟨((3910592729409670455119345961539994979649971894263012376812102344662126085495958839404016469169674807474718767238595532029790729590427451706440669771248123959600473 : Rat) / (4295825958251953125 * 2 ^ 481)), ((3910592729434450671108677654633404717613656080585684469488475312269146004890519348211149586782922320612693675195896842750017592724472685580428815192075432923994791 : Rat) / (4295825958251953125 * 2 ^ 481))⟩
def q11EdgeS002G036082P06AtanPositive : QI := ⟨((38219699289958525928034632191234726764605945402229232925751755971468624630061477655540828217894026244792555618490046813869600994885642843310433830990674278779741529 : Rat) / (4295825958251953125 * 2 ^ 481)), ((38219699289983306144158068768903964930897747004186091931195964177853132900791993522134449744525920324663241544449376585894391765750137526083047783281460027391449767 : Rat) / (4295825958251953125 * 2 ^ 481))⟩
def q11EdgeS002G036082P06AtanValue : QI := ⟨((1566796165267 : Rat) / 1099511627776), ((1566796165269 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_6d1f6c9e81761289 : q11EdgeS002G036082P06AtanSeries.lo = N3.frac (-27891852525165390784182013211269497310666006743321210046136316144865629240903325389280645164647583012456998793572829485157823147460150927863330230359) (((45045 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS002G036082P06AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_9da3635db0c9c63d : q11EdgeS002G036082P06AtanSeries.hi = N3.frac (-27891852524905551387132195170894280696966261838610520628603893949396018552874421489436460485203842138528623776360457676623674731533159821630122110889) (((45045 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS002G036082P06AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G036082P06AtanSeries_exact : atser q11EdgeS002G036082P06AtanRatio = q11EdgeS002G036082P06AtanSeries := by
  refine q11Atser082_exact q11EdgeS002G036082P06AtanRatio q11EdgeS002G036082P06AtanDown q11EdgeS002G036082P06AtanUp q11EdgeS002G036082P06AtanH0 q11EdgeS002G036082P06AtanP6 q11EdgeS002G036082P06AtanSeries
    q11EdgeS002G036082P06AtanDown_exact q11EdgeS002G036082P06AtanUp_exact q11EdgeS002G036082P06AtanH0_exact q11EdgeS002G036082P06AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G036082P06AtanDown = N3.frac (-13675393631) (137438953472) := rfl
  have hBridge5 : q11EdgeS002G036082P06AtanUp = N3.frac (-109403149047) (1099511627776) := rfl
  have hBridge6 : q11EdgeS002G036082P06AtanH0 = N3.frac (8305666580038101898182978217883902796365485927232540108793590964939213746713007581584007081320377675266482855508997) (((3465 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_6538b50252a05032
  have hBridge7 : q11EdgeS002G036082P06AtanP6 = N3.frac (42783669472493370356886154460060418975254744370456778023501524628742093612901356768920673044867462976848643250249177688961) (((1 * 2 ^ 444 : Nat) : Int)) := root158SharedFracBridge_ca6191bf577fe69a
  have hInt8 : 0 < (137438953472 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 137438953471 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-13675393631 : Int) * 1 < (0 : Int) * 137438953472 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 13675393630 rfl
  have hBridge11 : q11EdgeS002G036082P06AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (-13675393631 : Int) * (8305666580038101898182978217883902796365485927232540108793590964939213746713007581584007081320377675266482855508997 : Int) * (((3465 * 2 ^ 407 : Nat) : Int) : Int) = (-113583259849862610435740510793461254598839656197496008459747920975548867973946711066048643331347591930853845869998430836998107 : Int) * 137438953472 * ((3465 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS002G036082P06AtanDown * q11EdgeS002G036082P06AtanH0) = N3.frac (-113583259849862610435740510793461254598839656197496008459747920975548867973946711066048643331347591930853845869998430836998107) (((3465 * 2 ^ 407 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS002G036082P06AtanDown) = N3.frac (13675393631) (137438953472) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-13675393631) (137438953472))
  have hInt18 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (13675393631 : Int) * (42783669472493370356886154460060418975254744370456778023501524628742093612901356768920673044867462976848643250249177688961 : Int) * (((1 * 2 ^ 481 : Nat) : Int) : Int) = (585083521014944966668285113695192497529390277766277726743373518226689266535476993788956510902013880432724236355448743730604558407391 : Int) * 137438953472 * ((1 * 2 ^ 444 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS002G036082P06AtanDown) * q11EdgeS002G036082P06AtanP6) = N3.frac (585083521014944966668285113695192497529390277766277726743373518226689266535476993788956510902013880432724236355448743730604558407391) (((1 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (585083521014944966668285113695192497529390277766277726743373518226689266535476993788956510902013880432724236355448743730604558407391 : Int) * 1 * (((13 * 2 ^ 481 : Nat) : Int) : Int) = (585083521014944966668285113695192497529390277766277726743373518226689266535476993788956510902013880432724236355448743730604558407391 : Int) * ((1 * 2 ^ 481 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS002G036082P06AtanDown) * q11EdgeS002G036082P06AtanP6) / (13 : Rat)) = N3.frac (585083521014944966668285113695192497529390277766277726743373518226689266535476993788956510902013880432724236355448743730604558407391) (((13 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((3465 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt33 : ((-113583259849862610435740510793461254598839656197496008459747920975548867973946711066048643331347591930853845869998430836998107 : Int) * ((13 * 2 ^ 481 : Nat) : Int) - (585083521014944966668285113695192497529390277766277726743373518226689266535476993788956510902013880432724236355448743730604558407391 : Int) * ((3465 * 2 ^ 407 : Nat) : Int)) * (((45045 * 2 ^ 481 : Nat) : Int) : Int) = (-27891852525165390784182013211269497310666006743321210046136316144865629240903325389280645164647583012456998793572829485157823147460150927863330230359 : Int) * ((3465 * 2 ^ 407 : Nat) : Int) * ((13 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS002G036082P06AtanDown * q11EdgeS002G036082P06AtanH0) - (((-q11EdgeS002G036082P06AtanDown) * q11EdgeS002G036082P06AtanP6) / (13 : Rat))) = N3.frac (-27891852525165390784182013211269497310666006743321210046136316144865629240903325389280645164647583012456998793572829485157823147460150927863330230359) (((45045 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((3465 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt36 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt38 : ((-113583259849862610435740510793461254598839656197496008459747920975548867973946711066048643331347591930853845869998430836998107 : Int) * ((13 * 2 ^ 481 : Nat) : Int) + (585083521014944966668285113695192497529390277766277726743373518226689266535476993788956510902013880432724236355448743730604558407391 : Int) * ((3465 * 2 ^ 407 : Nat) : Int)) * (((45045 * 2 ^ 481 : Nat) : Int) : Int) = (-27891852525161336155381379642650486094828099059313331371511395840219297662422014432663554309080625543836447837381430706199879887666097838273567010729 : Int) * ((3465 * 2 ^ 407 : Nat) : Int) * ((13 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS002G036082P06AtanDown * q11EdgeS002G036082P06AtanH0) + (((-q11EdgeS002G036082P06AtanDown) * q11EdgeS002G036082P06AtanP6) / (13 : Rat))) = N3.frac (-27891852525161336155381379642650486094828099059313331371511395840219297662422014432663554309080625543836447837381430706199879887666097838273567010729) (((45045 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-109403149047 : Int) * 137438953472 - (-13675393631 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 137438953472 := rfl
  have hBridge44 : (q11EdgeS002G036082P06AtanUp - q11EdgeS002G036082P06AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt48 : ((-27891852525161336155381379642650486094828099059313331371511395840219297662422014432663554309080625543836447837381430706199879887666097838273567010729 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 481 : Nat) : Int)) * (((45045 * 2 ^ 481 : Nat) : Int) : Int) = (-27891852524905551387132195170894280696966261838610520628603893949396018552874421489436460485203842138528623776360457676623674731533159821630122110889 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS002G036082P06AtanDown * q11EdgeS002G036082P06AtanH0) + (((-q11EdgeS002G036082P06AtanDown) * q11EdgeS002G036082P06AtanP6) / (13 : Rat))) + (q11EdgeS002G036082P06AtanUp - q11EdgeS002G036082P06AtanDown)) = N3.frac (-27891852524905551387132195170894280696966261838610520628603893949396018552874421489436460485203842138528623776360457676623674731533159821630122110889) (((45045 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS002G036082P06AtanSeries.lo = N3.frac (-27891852525165390784182013211269497310666006743321210046136316144865629240903325389280645164647583012456998793572829485157823147460150927863330230359) (((45045 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_6d1f6c9e81761289
  have hBridge53 : q11EdgeS002G036082P06AtanSeries.hi = N3.frac (-27891852524905551387132195170894280696966261838610520628603893949396018552874421489436460485203842138528623776360457676623674731533159821630122110889) (((45045 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_9da3635db0c9c63d
  have hInt54 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt56 : (-27891852525165390784182013211269497310666006743321210046136316144865629240903325389280645164647583012456998793572829485157823147460150927863330230359 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) = (-27891852525165390784182013211269497310666006743321210046136316144865629240903325389280645164647583012456998793572829485157823147460150927863330230359 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS002G036082P06AtanDown * q11EdgeS002G036082P06AtanH0) - (((-q11EdgeS002G036082P06AtanDown) * q11EdgeS002G036082P06AtanP6) / (13 : Rat))) = q11EdgeS002G036082P06AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt60 : (-27891852524905551387132195170894280696966261838610520628603893949396018552874421489436460485203842138528623776360457676623674731533159821630122110889 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) = (-27891852524905551387132195170894280696966261838610520628603893949396018552874421489436460485203842138528623776360457676623674731533159821630122110889 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS002G036082P06AtanDown * q11EdgeS002G036082P06AtanH0) + (((-q11EdgeS002G036082P06AtanDown) * q11EdgeS002G036082P06AtanP6) / (13 : Rat))) + (q11EdgeS002G036082P06AtanUp - q11EdgeS002G036082P06AtanDown)) = q11EdgeS002G036082P06AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_507e1d5f362c1fe6 : q11EdgeS002G036082P06AtanShifted.lo = N3.frac (3910592729409670455119345961539994979649971894263012376812102344662126085495958839404016469169674807474718767238595532029790729590427451706440669771248123959600473) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS002G036082P06AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_106cc90cffdf3d06 : q11EdgeS002G036082P06AtanShifted.hi = N3.frac (3910592729434450671108677654633404717613656080585684469488475312269146004890519348211149586782922320612693675195896842750017592724472685580428815192075432923994791) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS002G036082P06AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G036082P06AtanShifted_exact : atanS q11EdgeS002G036082P06AtanReduced = q11EdgeS002G036082P06AtanShifted := by
  refine q11AtanS082_exact q11EdgeS002G036082P06AtanReduced q11EdgeS002G036082P06AtanRatio q11EdgeS002G036082P06AtanIndex q11EdgeS002G036082P06AtanSeries q11EdgeS002G036082P06AtanShifted
    q11EdgeS002G036082P06AtanIndex_exact q11EdgeS002G036082P06AtanRatio_exact q11EdgeS002G036082P06AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS002G036082P06AtanSeries.lo = N3.frac (-27891852525165390784182013211269497310666006743321210046136316144865629240903325389280645164647583012456998793572829485157823147460150927863330230359) (((45045 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_6d1f6c9e81761289
  have hBridge9 : q11EdgeS002G036082P06AtanSeries.hi = N3.frac (-27891852524905551387132195170894280696966261838610520628603893949396018552874421489436460485203842138528623776360457676623674731533159821630122110889) (((45045 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_9da3635db0c9c63d
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt12 : (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((244978663126864154172 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) + (-27891852525165390784182013211269497310666006743321210046136316144865629240903325389280645164647583012456998793572829485157823147460150927863330230359 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) = (3910592729409670455119345961539994979649971894263012376812102344662126085495958839404016469169674807474718767238595532029790729590427451706440669771248123959600473 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS002G036082P06AtanSeries.lo) = N3.frac (3910592729409670455119345961539994979649971894263012376812102344662126085495958839404016469169674807474718767238595532029790729590427451706440669771248123959600473) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt17 : (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((244978663126864154174 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) + (-27891852524905551387132195170894280696966261838610520628603893949396018552874421489436460485203842138528623776360457676623674731533159821630122110889 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) = (3910592729434450671108677654633404717613656080585684469488475312269146004890519348211149586782922320612693675195896842750017592724472685580428815192075432923994791 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS002G036082P06AtanSeries.hi) = N3.frac (3910592729434450671108677654633404717613656080585684469488475312269146004890519348211149586782922320612693675195896842750017592724472685580428815192075432923994791) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS002G036082P06AtanShifted.lo = N3.frac (3910592729409670455119345961539994979649971894263012376812102344662126085495958839404016469169674807474718767238595532029790729590427451706440669771248123959600473) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_507e1d5f362c1fe6
  have hBridge21 : q11EdgeS002G036082P06AtanShifted.hi = N3.frac (3910592729434450671108677654633404717613656080585684469488475312269146004890519348211149586782922320612693675195896842750017592724472685580428815192075432923994791) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_106cc90cffdf3d06
  have hInt22 : (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (3910592729409670455119345961539994979649971894263012376812102344662126085495958839404016469169674807474718767238595532029790729590427451706440669771248123959600473 : Int) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) = (3910592729409670455119345961539994979649971894263012376812102344662126085495958839404016469169674807474718767238595532029790729590427451706440669771248123959600473 : Int) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS002G036082P06AtanSeries.lo) = q11EdgeS002G036082P06AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt27 : (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt28 : (3910592729434450671108677654633404717613656080585684469488475312269146004890519348211149586782922320612693675195896842750017592724472685580428815192075432923994791 : Int) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) = (3910592729434450671108677654633404717613656080585684469488475312269146004890519348211149586782922320612693675195896842750017592724472685580428815192075432923994791 : Int) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS002G036082P06AtanSeries.hi) = q11EdgeS002G036082P06AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS002G036082P06AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_8ae7fc4f21ec2962 : q11EdgeS002G036082P06AtanPositive.lo = N3.frac (38219699289958525928034632191234726764605945402229232925751755971468624630061477655540828217894026244792555618490046813869600994885642843310433830990674278779741529) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS002G036082P06AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_6d8bd0629fb5e77f : q11EdgeS002G036082P06AtanPositive.hi = N3.frac (38219699289983306144158068768903964930897747004186091931195964177853132900791993522134449744525920324663241544449376585894391765750137526083047783281460027391449767) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS002G036082P06AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G036082P06AtanPositive_exact : atanP q11EdgeS002G036082P06AtanMagnitude = q11EdgeS002G036082P06AtanPositive := by
  refine q11AtanP082_exact q11EdgeS002G036082P06AtanMagnitude q11EdgeS002G036082P06AtanReduced q11EdgeS002G036082P06AtanShifted q11EdgeS002G036082P06AtanPositive
    q11EdgeS002G036082P06AtanReduced_exact q11EdgeS002G036082P06AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G036082P06AtanMagnitude = N3.frac (2328612438702340935283) (341946429650000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (341946429650000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 341946429649999999999 rfl
  have hInt7 : (1 : Int) * 341946429650000000000 < (2328612438702340935283 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1986666009052340935282 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS002G036082P06AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS002G036082P06AtanShifted.lo = N3.frac (3910592729409670455119345961539994979649971894263012376812102344662126085495958839404016469169674807474718767238595532029790729590427451706440669771248123959600473) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_507e1d5f362c1fe6
  have hBridge24 : q11EdgeS002G036082P06AtanShifted.hi = N3.frac (3910592729434450671108677654633404717613656080585684469488475312269146004890519348211149586782922320612693675195896842750017592724472685580428815192075432923994791) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_106cc90cffdf3d06
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt32 : (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt33 : ((157079632679489661923 : Int) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) - (3910592729434450671108677654633404717613656080585684469488475312269146004890519348211149586782922320612693675195896842750017592724472685580428815192075432923994791 : Int) * 100000000000000000000) * (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) = (38219699289958525928034632191234726764605945402229232925751755971468624630061477655540828217894026244792555618490046813869600994885642843310433830990674278779741529 : Int) * 100000000000000000000 * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G036082P06AtanShifted.hi) = N3.frac (38219699289958525928034632191234726764605945402229232925751755971468624630061477655540828217894026244792555618490046813869600994885642843310433830990674278779741529) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt42 : (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt43 : ((314159265358979323847 : Int) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) - (3910592729409670455119345961539994979649971894263012376812102344662126085495958839404016469169674807474718767238595532029790729590427451706440669771248123959600473 : Int) * 200000000000000000000) * (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) = (38219699289983306144158068768903964930897747004186091931195964177853132900791993522134449744525920324663241544449376585894391765750137526083047783281460027391449767 : Int) * 200000000000000000000 * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G036082P06AtanShifted.lo) = N3.frac (38219699289983306144158068768903964930897747004186091931195964177853132900791993522134449744525920324663241544449376585894391765750137526083047783281460027391449767) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS002G036082P06AtanPositive.lo = N3.frac (38219699289958525928034632191234726764605945402229232925751755971468624630061477655540828217894026244792555618490046813869600994885642843310433830990674278779741529) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_8ae7fc4f21ec2962
  have hBridge46 : q11EdgeS002G036082P06AtanPositive.hi = N3.frac (38219699289983306144158068768903964930897747004186091931195964177853132900791993522134449744525920324663241544449376585894391765750137526083047783281460027391449767) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_6d8bd0629fb5e77f
  have hInt47 : (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt48 : (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt49 : (38219699289958525928034632191234726764605945402229232925751755971468624630061477655540828217894026244792555618490046813869600994885642843310433830990674278779741529 : Int) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) = (38219699289958525928034632191234726764605945402229232925751755971468624630061477655540828217894026244792555618490046813869600994885642843310433830990674278779741529 : Int) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G036082P06AtanShifted.hi) = q11EdgeS002G036082P06AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt52 : (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt53 : (38219699289983306144158068768903964930897747004186091931195964177853132900791993522134449744525920324663241544449376585894391765750137526083047783281460027391449767 : Int) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) = (38219699289983306144158068768903964930897747004186091931195964177853132900791993522134449744525920324663241544449376585894391765750137526083047783281460027391449767 : Int) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G036082P06AtanShifted.lo) = q11EdgeS002G036082P06AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS002G036082P06AtanValue_exact : atanI q11EdgeS002G036082P06AtanArgument = q11EdgeS002G036082P06AtanValue := by
  refine q11AtanI082_exact q11EdgeS002G036082P06AtanArgument q11EdgeS002G036082P06AtanMagnitude q11EdgeS002G036082P06AtanPositive q11EdgeS002G036082P06AtanValue
    q11EdgeS002G036082P06AtanMagnitude_exact q11EdgeS002G036082P06AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G036082P06AtanArgument = N3.frac (2328612438702340935283) (341946429650000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (341946429650000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 341946429649999999999 rfl
  have hInt7 : (0 : Int) * 341946429650000000000 ≤ (2328612438702340935283 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2328612438702340935283 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS002G036082P06AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G036082P06AtanPositive.lo = N3.frac (38219699289958525928034632191234726764605945402229232925751755971468624630061477655540828217894026244792555618490046813869600994885642843310433830990674278779741529) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_8ae7fc4f21ec2962
  have hBridge10 : q11EdgeS002G036082P06AtanPositive.hi = N3.frac (38219699289983306144158068768903964930897747004186091931195964177853132900791993522134449744525920324663241544449376585894391765750137526083047783281460027391449767) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_6d8bd0629fb5e77f
  have hInt11 : 0 < ((4295825958251953125 * 2 ^ 481) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt12 : (1566796165267 : Int) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) ≤ (38219699289958525928034632191234726764605945402229232925751755971468624630061477655540828217894026244792555618490046813869600994885642843310433830990674278779741529 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 15202777819275703293454585818138376924437761497793957125193961038969228954180984192254567201682111972883090620129317327416737005558855407372622936928423523337109504 rfl
  have hInt13 : (38219699289958525928034632191234726764605945402229232925751755971468624630061477655540828217894026244792555618490046813869600994885642843310433830990674278779741529 : Int) * 1099511627776 < ((1566796165267 : Int)+1) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 11618199095889982372168897308699005629129286257703713141997110518328452849548329154287636398723580288029690925960572452308424368432832522090161063071576476662890495 rfl
  have hBridge14 : (rdn q11EdgeS002G036082P06AtanPositive.lo) = N3.frac (1566796165267) 1099511627776 := root129_rdn_cert (1566796165267 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((4295825958251953125 * 2 ^ 481) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt16 : ((1566796165269 : Int)-1) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) < (38219699289983306144158068768903964930897747004186091931195964177853132900791993522134449744525920324663241544449376585894391765750137526083047783281460027391449767 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 15627936670630849684033811032625147542101185746382097811290933981915944264999735891620358117912057749166801086996115446733959010580679035600481479050480458705928191 rfl
  have hInt17 : (38219699289983306144158068768903964930897747004186091931195964177853132900791993522134449744525920324663241544449376585894391765750137526083047783281460027391449767 : Int) * 1099511627776 ≤ (1566796165269 : Int) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 11193040244534835981589672094212235011465862009115572455900137575381737538729577454921845482493634511745980459093774332991202363411008893862302520949519541294071808 rfl
  have hBridge18 : (rup q11EdgeS002G036082P06AtanPositive.hi) = N3.frac (1566796165269) 1099511627776 := root129_rup_cert (1566796165269 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS002G036082P06AtanValue.lo = N3.frac (1566796165267) (1099511627776) := rfl
  have hBridge20 : q11EdgeS002G036082P06AtanValue.hi = N3.frac (1566796165269) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1566796165267 : Int) * 1099511627776 = (1566796165267 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS002G036082P06AtanPositive.lo) = q11EdgeS002G036082P06AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1566796165269 : Int) * 1099511627776 = (1566796165269 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS002G036082P06AtanPositive.hi) = q11EdgeS002G036082P06AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS002G036082P06 : EV := ⟨⟨((-345656627811 : Rat) / 549755813888), ((-691313255619 : Rat) / 1099511627776)⟩, ⟨((741333185527 : Rat) / 2199023255552), ((741333185529 : Rat) / 2199023255552)⟩, ⟨((1566796165267 : Rat) / 1099511627776), ((1566796165269 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS002G036082P06AtU_exact : edge q11EdgeS002G036082P06U q11EdgeS002G036082Y = q11EdgeS002G036082P06 := by
  refine q11Edge082_exact q11EdgeS002G036082P06U q11EdgeS002G036082Y q11EdgeS002G036082P06LogArgument q11EdgeS002G036082P06AtanArgument q11EdgeS002G036082P06LogValue q11EdgeS002G036082P06AtanValue q11EdgeS002G036082P06
    q11EdgeS002G036082P06LogArgument_exact q11EdgeS002G036082P06AtanArgument_exact q11EdgeS002G036082P06LogValue_exact q11EdgeS002G036082P06AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G036082P06U = N3.frac (6985837316107022805849) (5040134484344442005000) := rfl
  have hBridge5 : q11EdgeS002G036082Y = N3.frac (205167857790000000) (1008026896868888401) := rfl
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
  have hInt17 : 0 < (5040134484344442005000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5040134484344442004999 rfl
  have hInt18 : (0 : Int) * 5040134484344442005000 ≤ (6985837316107022805849 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6985837316107022805849 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS002G036082P06U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1008026896868888401 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1008026896868888400 rfl
  have hInt22 : (0 : Int) * 1008026896868888401 ≤ (205167857790000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 205167857790000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS002G036082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS002G036082P06LogValue.lo = N3.frac (741333185527) (1099511627776) := rfl
  have hBridge25 : q11EdgeS002G036082P06LogValue.hi = N3.frac (741333185529) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (741333185527 : Int) * (2199023255552 : Int) = (741333185527 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G036082P06LogValue.lo) = N3.frac (741333185527) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (741333185529 : Int) * (2199023255552 : Int) = (741333185529 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G036082P06LogValue.hi) = N3.frac (741333185529) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS002G036082P06AtanValue.lo = N3.frac (1566796165267) (1099511627776) := rfl
  have hBridge37 : q11EdgeS002G036082P06AtanValue.hi = N3.frac (1566796165269) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((741333185527 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1457690070025 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G036082P06LogValue.lo) - (1 : Rat)) = N3.frac (-1457690070025) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5040134484344442005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (443334917687320625374078330470400 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (6985837316107022805849 : Int) * (-1457690070025 : Int) * (443334917687320625374078330470400 : Int) = (-407327427459972165370092031583049 : Int) * 5040134484344442005000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS002G036082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G036082P06LogValue.lo) - (1 : Rat))) = N3.frac (-407327427459972165370092031583049) (443334917687320625374078330470400) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1008026896868888401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (8658885111080480964337467392 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (205167857790000000 : Int) * (1566796165267 : Int) * (8658885111080480964337467392 : Int) = (2511376662667321823280703125 : Int) * 1008026896868888401 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS002G036082Y * q11EdgeS002G036082P06AtanValue.lo) = N3.frac (2511376662667321823280703125) (8658885111080480964337467392) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (443334917687320625374078330470400 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (8658885111080480964337467392 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (443334917687320625374078330470400 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-407327427459972165370092031583049 : Int) * 8658885111080480964337467392 + (2511376662667321823280703125 : Int) * 443334917687320625374078330470400) * (443334917687320625374078330470400 : Int) = (-278744942331405288018120031583049 : Int) * 443334917687320625374078330470400 * 8658885111080480964337467392 := rfl
  have hBridge57 : ((q11EdgeS002G036082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G036082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS002G036082Y * q11EdgeS002G036082P06AtanValue.lo)) = N3.frac (-278744942331405288018120031583049) (443334917687320625374078330470400) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((741333185529 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1457690070023 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G036082P06LogValue.hi) - (1 : Rat)) = N3.frac (-1457690070023) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5040134484344442005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (11083372942183015634351958261760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (6985837316107022805849 : Int) * (-1457690070023 : Int) * (11083372942183015634351958261760000 : Int) = (-10183185686485332459620086743964527 : Int) * 5040134484344442005000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS002G036082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G036082P06LogValue.hi) - (1 : Rat))) = N3.frac (-10183185686485332459620086743964527) (11083372942183015634351958261760000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1008026896868888401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (8658885111080480964337467392 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (205167857790000000 : Int) * (1566796165269 : Int) * (8658885111080480964337467392 : Int) = (2511376662670527571058671875 : Int) * 1008026896868888401 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS002G036082Y * q11EdgeS002G036082P06AtanValue.hi) = N3.frac (2511376662670527571058671875) (8658885111080480964337467392) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (11083372942183015634351958261760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (8658885111080480964337467392 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (11083372942183015634351958261760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-10183185686485332459620086743964527 : Int) * 8658885111080480964337467392 + (2511376662670527571058671875 : Int) * 11083372942183015634351958261760000) * (11083372942183015634351958261760000 : Int) = (-6968623558267057168664986743964527 : Int) * 11083372942183015634351958261760000 * 8658885111080480964337467392 := rfl
  have hBridge77 : ((q11EdgeS002G036082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G036082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS002G036082Y * q11EdgeS002G036082P06AtanValue.hi)) = N3.frac (-6968623558267057168664986743964527) (11083372942183015634351958261760000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (443334917687320625374078330470400 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-691313255622 : Int) * 443334917687320625374078330470400 ≤ (-278744942331405288018120031583049 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 202335883125847335903890585419776 rfl
  have hInt80 : (-278744942331405288018120031583049 : Int) * 1099511627776 < ((-691313255622 : Int)+1) * 443334917687320625374078330470400 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 240999034561473289470187745050623 rfl
  have hBridge81 : (rdn ((q11EdgeS002G036082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G036082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS002G036082Y * q11EdgeS002G036082P06AtanValue.lo))) = N3.frac (-691313255622) 1099511627776 := root129_rdn_cert (-691313255622 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (11083372942183015634351958261760000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-691313255619 : Int)-1) * 11083372942183015634351958261760000 < (-6968623558267057168664986743964527 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2765358817122419185762525719298047 rfl
  have hInt84 : (-6968623558267057168664986743964527 : Int) * 1099511627776 ≤ (-691313255619 : Int) * 11083372942183015634351958261760000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8318014125060596448589432542461952 rfl
  have hBridge85 : (rup ((q11EdgeS002G036082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G036082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS002G036082Y * q11EdgeS002G036082P06AtanValue.hi))) = N3.frac (-691313255619) 1099511627776 := root129_rup_cert (-691313255619 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS002G036082P06.g.lo = N3.frac (-345656627811) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-691313255622 : Int) * 549755813888 = (-345656627811 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS002G036082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G036082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS002G036082Y * q11EdgeS002G036082P06AtanValue.lo))) = q11EdgeS002G036082P06.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS002G036082P06.g.hi = N3.frac (-691313255619) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-691313255619 : Int) * 1099511627776 = (-691313255619 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS002G036082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G036082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS002G036082Y * q11EdgeS002G036082P06AtanValue.hi))) = q11EdgeS002G036082P06.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS002G036082P06.l.lo = N3.frac (741333185527) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (741333185527 : Int) * 2199023255552 = (741333185527 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G036082P06LogValue.lo) = q11EdgeS002G036082P06.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS002G036082P06.l.hi = N3.frac (741333185529) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (741333185529 : Int) * 2199023255552 = (741333185529 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G036082P06LogValue.hi) = q11EdgeS002G036082P06.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS002G036082P06.a.lo = N3.frac (1566796165267) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1566796165267 : Int) * 1099511627776 = (1566796165267 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS002G036082P06AtanValue.lo = q11EdgeS002G036082P06.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS002G036082P06.a.hi = N3.frac (1566796165269) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1566796165269 : Int) * 1099511627776 = (1566796165269 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS002G036082P06AtanValue.hi = q11EdgeS002G036082P06.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS002G036082P06_exact : edge (q11EdgeS002G036082X - pinnedEdge 6) q11EdgeS002G036082Y = q11EdgeS002G036082P06 := by
  rw [q11EdgeS002G036082P06U_exact]
  exact q11EdgeS002G036082P06AtU_exact

end Li2Lean.P0.Q11Data
end
