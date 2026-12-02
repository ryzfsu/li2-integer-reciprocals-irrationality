/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S004G033.Coordinates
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
def q11EdgeS004G033082P03U : Rat := ((120286769282479012239 : Rat) / 102486591482870211250)
def q11EdgeS004G033082P03LogArgument : Rat := ((24449736699988186059885689562521111793121 : Rat) / 10503501433776724926088338412619626562500)
def q11EdgeS004G033082P03AtanArgument : Rat := ((120286769282479012239 : Rat) / 99904103196875000000)
theorem q11EdgeS004G033082P03U_exact : q11EdgeS004G033082X - pinnedEdge 3 = q11EdgeS004G033082P03U := by
  have hBridge1 : q11EdgeS004G033082X = N3.frac (737363555837091577081) (409946365931480845000) := rfl
  have hBridge2 : pinnedEdge 3 = N3.frac (20) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (409946365931480845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (102486591482870211250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((737363555837091577081 : Int) * 32 - (20 : Int) * 409946365931480845000) * (102486591482870211250 : Int) = (120286769282479012239 : Int) * 409946365931480845000 * 32 := rfl
  have hBridge7 : (q11EdgeS004G033082X - pinnedEdge 3) = N3.frac (120286769282479012239) (102486591482870211250) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS004G033082P03U = N3.frac (120286769282479012239) (102486591482870211250) := rfl
  have hInt9 : (102486591482870211250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (102486591482870211250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (120286769282479012239 : Int) * 102486591482870211250 = (120286769282479012239 : Int) * 102486591482870211250 := rfl
  have hBridge12 : (q11EdgeS004G033082X - pinnedEdge 3) = q11EdgeS004G033082P03U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS004G033082P03LogArgument_exact : q11EdgeS004G033082P03U ^ 2 + q11EdgeS004G033082Y ^ 2 = q11EdgeS004G033082P03LogArgument := by
  have hBridge1 : q11EdgeS004G033082P03U = N3.frac (120286769282479012239) (102486591482870211250) := rfl
  have hInt2 : (102486591482870211250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (102486591482870211250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (10503501433776724926088338412619626562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (120286769282479012239 : Int) * (120286769282479012239 : Int) * (10503501433776724926088338412619626562500 : Int) = (14468906864416336464875923937521111793121 : Int) * 102486591482870211250 * 102486591482870211250 := rfl
  have hBridge6 : (q11EdgeS004G033082P03U * q11EdgeS004G033082P03U) = N3.frac (14468906864416336464875923937521111793121) (10503501433776724926088338412619626562500) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G033082P03U ^ 2) = (q11EdgeS004G033082P03U * q11EdgeS004G033082P03U) := pow_two q11EdgeS004G033082P03U
  have hBridge8 : (q11EdgeS004G033082P03U ^ 2) = N3.frac (14468906864416336464875923937521111793121) (10503501433776724926088338412619626562500) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G033082Y = N3.frac (79923282557500000) (81989273186296169) := rfl
  have hInt10 : (81989273186296169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (81989273186296169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6722240917617103952696536584076561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (79923282557500000 : Int) * (79923282557500000 : Int) * (6722240917617103952696536584076561 : Int) = (6387731094765983740806250000000000 : Int) * 81989273186296169 * 81989273186296169 := rfl
  have hBridge14 : (q11EdgeS004G033082Y * q11EdgeS004G033082Y) = N3.frac (6387731094765983740806250000000000) (6722240917617103952696536584076561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS004G033082Y ^ 2) = (q11EdgeS004G033082Y * q11EdgeS004G033082Y) := pow_two q11EdgeS004G033082Y
  have hBridge16 : (q11EdgeS004G033082Y ^ 2) = N3.frac (6387731094765983740806250000000000) (6722240917617103952696536584076561) := hBridge15.trans hBridge14
  have hInt17 : (10503501433776724926088338412619626562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (6722240917617103952696536584076561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (10503501433776724926088338412619626562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((14468906864416336464875923937521111793121 : Int) * 6722240917617103952696536584076561 + (6387731094765983740806250000000000 : Int) * 10503501433776724926088338412619626562500) * (10503501433776724926088338412619626562500 : Int) = (24449736699988186059885689562521111793121 : Int) * 10503501433776724926088338412619626562500 * 6722240917617103952696536584076561 := rfl
  have hBridge21 : ((q11EdgeS004G033082P03U ^ 2) + (q11EdgeS004G033082Y ^ 2)) = N3.frac (24449736699988186059885689562521111793121) (10503501433776724926088338412619626562500) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS004G033082P03LogArgument = N3.frac (24449736699988186059885689562521111793121) (10503501433776724926088338412619626562500) := rfl
  have hInt23 : (10503501433776724926088338412619626562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (10503501433776724926088338412619626562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (24449736699988186059885689562521111793121 : Int) * 10503501433776724926088338412619626562500 = (24449736699988186059885689562521111793121 : Int) * 10503501433776724926088338412619626562500 := rfl
  have hBridge26 : ((q11EdgeS004G033082P03U ^ 2) + (q11EdgeS004G033082Y ^ 2)) = q11EdgeS004G033082P03LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS004G033082P03AtanArgument_exact : q11EdgeS004G033082P03U / q11EdgeS004G033082Y = q11EdgeS004G033082P03AtanArgument := by
  have hBridge1 : q11EdgeS004G033082P03U = N3.frac (120286769282479012239) (102486591482870211250) := rfl
  have hBridge2 : q11EdgeS004G033082Y = N3.frac (79923282557500000) (81989273186296169) := rfl
  have hInt3 : (102486591482870211250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (81989273186296169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (99904103196875000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (79923282557500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (120286769282479012239 : Int) * 81989273186296169 * (99904103196875000000 : Int) = (120286769282479012239 : Int) * 102486591482870211250 * (79923282557500000 : Int) := rfl
  have hBridge8 : (q11EdgeS004G033082P03U / q11EdgeS004G033082Y) = N3.frac (120286769282479012239) (99904103196875000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS004G033082P03AtanArgument = N3.frac (120286769282479012239) (99904103196875000000) := rfl
  have hInt10 : (99904103196875000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (99904103196875000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (120286769282479012239 : Int) * 99904103196875000000 = (120286769282479012239 : Int) * 99904103196875000000 := rfl
  have hBridge13 : (q11EdgeS004G033082P03U / q11EdgeS004G033082Y) = q11EdgeS004G033082P03AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS004G033082P03LogK : Int := 1
def q11EdgeS004G033082P03LogDown : Rat := ((2499424125 : Rat) / 2147483648)
def q11EdgeS004G033082P03LogUp : Rat := ((1279705152001 : Rat) / 1099511627776)
def q11EdgeS004G033082P03LogY : Rat := ((351940477 : Rat) / 4646907773)
theorem q11EdgeS004G033082P03LogK_exact : logRed q11EdgeS004G033082P03LogArgument = q11EdgeS004G033082P03LogK := by
  have hBridge1 : q11EdgeS004G033082P03LogArgument = N3.frac (24449736699988186059885689562521111793121) (10503501433776724926088338412619626562500) := rfl
  have hInt2 : (10503501433776724926088338412619626562500 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (2306945198247310049462674868087010810781 : Int) * 24449736699988186059885689562521111793121 + (-5370038080545833886497244004960873879407 : Int) * 10503501433776724926088338412619626562500 = 1 := rfl
  have hBridge4 : q11EdgeS004G033082P03LogArgument.num = (24449736699988186059885689562521111793121 : Int) ∧ q11EdgeS004G033082P03LogArgument.den = (10503501433776724926088338412619626562500 : Nat) := N3.canonical hInt2 (2306945198247310049462674868087010810781) (-5370038080545833886497244004960873879407) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 134 ≤ 24449736699988186059885689562521111793121 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (24449736699988186059885689562521111793121 : Nat) < 2 ^ (134 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 24449736699988186059885689562521111793121 = 134 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 132 ≤ 10503501433776724926088338412619626562500 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (10503501433776724926088338412619626562500 : Nat) < 2 ^ (132 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 10503501433776724926088338412619626562500 = 132 := N3.log2 hInt8 hInt9
  have hBridge11 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt12 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt13 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge14 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := hBridge14
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge11
  have hInt17 : (10503501433776724926088338412619626562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (42014005735106899704353353650478506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (24449736699988186059885689562521111793121 : Int) * 1 * (42014005735106899704353353650478506250000 : Int) = (24449736699988186059885689562521111793121 : Int) * 10503501433776724926088338412619626562500 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS004G033082P03LogArgument / pow2z (2 : Int)) = N3.frac (24449736699988186059885689562521111793121) (42014005735106899704353353650478506250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (42014005735106899704353353650478506250000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 42014005735106899704353353650478506249999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (24449736699988186059885689562521111793121 : Int) * 3 ≤ (4 : Int) * 42014005735106899704353353650478506250000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 94706812840463040637756345914350689620637 rfl
  have hBridge42 : (q11EdgeS004G033082P03LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (42014005735106899704353353650478506250000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 42014005735106899704353353650478506249999 rfl
  have hInt44 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt45 : (24449736699988186059885689562521111793121 : Int) * 3 < (2 : Int) * 42014005735106899704353353650478506250000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10678801370249241229049638613393677120636 rfl
  have hBridge46 : (q11EdgeS004G033082P03LogArgument / pow2z (2 : Int)) < ((2 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge38] using N3.lt hInt43 hInt44 hInt45
  have hInt47 : (134 : Int) - 132 = 2 := rfl
  have he : (Nat.log2 q11EdgeS004G033082P03LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS004G033082P03LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 24449736699988186059885689562521111793121 : Int) - (Nat.log2 10503501433776724926088338412619626562500 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_lower q11EdgeS004G033082P03LogArgument 2 he hBridge42 hBridge46
theorem q11EdgeS004G033082P03LogDown_exact : rdn (q11EdgeS004G033082P03LogArgument / pow2z q11EdgeS004G033082P03LogK) = q11EdgeS004G033082P03LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G033082P03LogK = pow2z (1 : Int) := by simp only [q11EdgeS004G033082P03LogK]
  have hBridge8 : pow2z q11EdgeS004G033082P03LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G033082P03LogArgument = N3.frac (24449736699988186059885689562521111793121) (10503501433776724926088338412619626562500) := rfl
  have hInt10 : (10503501433776724926088338412619626562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (21007002867553449852176676825239253125000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (24449736699988186059885689562521111793121 : Int) * 1 * (21007002867553449852176676825239253125000 : Int) = (24449736699988186059885689562521111793121 : Int) * 10503501433776724926088338412619626562500 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS004G033082P03LogArgument / pow2z q11EdgeS004G033082P03LogK) = N3.frac (24449736699988186059885689562521111793121) (21007002867553449852176676825239253125000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (21007002867553449852176676825239253125000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1279705152000 : Int) * 21007002867553449852176676825239253125000 ≤ (24449736699988186059885689562521111793121 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 11693603470334599878125093325140869328896 rfl
  have hInt18 : (24449736699988186059885689562521111793121 : Int) * 1099511627776 < ((1279705152000 : Int)+1) * 21007002867553449852176676825239253125000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9313399397218849974051583500098383796103 rfl
  have hBridge19 : (rdn (q11EdgeS004G033082P03LogArgument / pow2z q11EdgeS004G033082P03LogK)) = N3.frac (1279705152000) 1099511627776 := root129_rdn_cert (1279705152000 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G033082P03LogDown = N3.frac (2499424125) (2147483648) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2147483648 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1279705152000 : Int) * 2147483648 = (2499424125 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS004G033082P03LogArgument / pow2z q11EdgeS004G033082P03LogK)) = q11EdgeS004G033082P03LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G033082P03LogUp_exact : rup (q11EdgeS004G033082P03LogArgument / pow2z q11EdgeS004G033082P03LogK) = q11EdgeS004G033082P03LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G033082P03LogK = pow2z (1 : Int) := by simp only [q11EdgeS004G033082P03LogK]
  have hBridge8 : pow2z q11EdgeS004G033082P03LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G033082P03LogArgument = N3.frac (24449736699988186059885689562521111793121) (10503501433776724926088338412619626562500) := rfl
  have hInt10 : (10503501433776724926088338412619626562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (21007002867553449852176676825239253125000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (24449736699988186059885689562521111793121 : Int) * 1 * (21007002867553449852176676825239253125000 : Int) = (24449736699988186059885689562521111793121 : Int) * 10503501433776724926088338412619626562500 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS004G033082P03LogArgument / pow2z q11EdgeS004G033082P03LogK) = N3.frac (24449736699988186059885689562521111793121) (21007002867553449852176676825239253125000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (21007002867553449852176676825239253125000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1279705152001 : Int)-1) * 21007002867553449852176676825239253125000 < (24449736699988186059885689562521111793121 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11693603470334599878125093325140869328895 rfl
  have hInt18 : (24449736699988186059885689562521111793121 : Int) * 1099511627776 ≤ (1279705152001 : Int) * 21007002867553449852176676825239253125000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9313399397218849974051583500098383796104 rfl
  have hBridge19 : (rup (q11EdgeS004G033082P03LogArgument / pow2z q11EdgeS004G033082P03LogK)) = N3.frac (1279705152001) 1099511627776 := root129_rup_cert (1279705152001 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G033082P03LogUp = N3.frac (1279705152001) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1279705152001 : Int) * 1099511627776 = (1279705152001 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS004G033082P03LogArgument / pow2z q11EdgeS004G033082P03LogK)) = q11EdgeS004G033082P03LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G033082P03LogY_exact : logCoordinate q11EdgeS004G033082P03LogDown = q11EdgeS004G033082P03LogY := by
  have hBridge1 : q11EdgeS004G033082P03LogDown = N3.frac (2499424125) (2147483648) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (2147483648 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2147483648 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((2499424125 : Int) * 1 - (1 : Int) * 2147483648) * (2147483648 : Int) = (351940477 : Int) * 2147483648 * 1 := rfl
  have hBridge7 : (q11EdgeS004G033082P03LogDown - (1 : Rat)) = N3.frac (351940477) (2147483648) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (2147483648 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (2147483648 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((2499424125 : Int) * 1 + (1 : Int) * 2147483648) * (2147483648 : Int) = (4646907773 : Int) * 2147483648 * 1 := rfl
  have hBridge13 : (q11EdgeS004G033082P03LogDown + (1 : Rat)) = N3.frac (4646907773) (2147483648) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (2147483648 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (2147483648 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (4646907773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4646907773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (351940477 : Int) * 2147483648 * (4646907773 : Int) = (351940477 : Int) * 2147483648 * (4646907773 : Int) := rfl
  have hBridge19 : ((q11EdgeS004G033082P03LogDown - (1 : Rat)) / (q11EdgeS004G033082P03LogDown + (1 : Rat))) = N3.frac (351940477) (4646907773) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS004G033082P03LogDown = ((q11EdgeS004G033082P03LogDown - (1 : Rat)) / (q11EdgeS004G033082P03LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS004G033082P03LogDown = N3.frac (351940477) (4646907773) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS004G033082P03LogY = N3.frac (351940477) (4646907773) := rfl
  have hInt23 : (4646907773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (4646907773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (351940477 : Int) * 4646907773 = (351940477 : Int) * 4646907773 := rfl
  have hBridge26 : logCoordinate q11EdgeS004G033082P03LogDown = q11EdgeS004G033082P03LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS004G033082P03LogH0 : Rat := ((2328510361995673259710998181644604790929972085423382467454961658859477313409178732074217667676687956 : Rat) / 2324051407482934761713230522191026133537168830846028546753937004951322217268074455481823285144781255)
def q11EdgeS004G033082P03LogH1 : Rat := ((35999345531058509384733101367900085555448916051053786602928854792778808266336869 : Rat) / 107626105159687538798007200696991014952290318091625612398873836664696243967894095)
def q11EdgeS004G033082P03LogH2 : Rat := ((1000928816366037201604538544028942643690924944307975522927776 : Rat) / 4984131794394989542827450570441621358496024907230229859580055)
def q11EdgeS004G033082P03LogH3 : Rat := ((46369636167556358265720700897711143875999 : Rat) / 323139052461829271456395047761475850815813)
def q11EdgeS004G033082P03LogH4 : Rat := ((238646029252604902580 : Rat) / 2137781433226014133371)
def q11EdgeS004G033082P03LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G033082P03LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G033082P03LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G033082P03LogP1 : Rat := ((123862099350987529 : Rat) / 21593751850767819529)
def q11EdgeS004G033082P03LogP2 : Rat := ((15341819655633905252718987513525841 : Rat) / 466290118992538631250209304129113781841)
def q11EdgeS004G033082P03LogP3 : Rat := ((1900269990411060051463474583852059515754548010236889 : Rat) / 10068953119989877864297879940286103754537424055010565372889)
def q11EdgeS004G033082P03LogP4 : Rat := ((235371430345994839156545645522845375034819556339839935394923374757281 : Rat) / 217426475070075835955570102418163666570283470892172954341159265989285341349281)
def q11EdgeS004G033082P03LogP5 : Rat := ((29153599489899653755433476886077980902028359567050936762636306321384234643218032948649 : Rat) / 4695053348450373255986324287254598249570038042113188983341286878689539832864796879761259161908649)
def q11EdgeS004G033082P03LogP6 : Rat := ((3611026036456850259936763031552768968330270991613785279699115786026596569847234052650118347137896398321 : Rat) / 101383816932553895780282252125889528317340857007521143580432963647960072079022181033915904646693298516894283616206321)
theorem q11EdgeS004G033082P03LogH6_exact : hsum (q11EdgeS004G033082P03LogY ^ 2) 6 0 = q11EdgeS004G033082P03LogH6 := by
  have hBridge1 : q11EdgeS004G033082P03LogY = N3.frac (351940477) (4646907773) := rfl
  have hInt2 : (4646907773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (4646907773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (21593751850767819529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (351940477 : Int) * (351940477 : Int) * (21593751850767819529 : Int) = (123862099350987529 : Int) * 4646907773 * 4646907773 := rfl
  have hBridge6 : (q11EdgeS004G033082P03LogY * q11EdgeS004G033082P03LogY) = N3.frac (123862099350987529) (21593751850767819529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G033082P03LogY ^ 2) = (q11EdgeS004G033082P03LogY * q11EdgeS004G033082P03LogY) := pow_two q11EdgeS004G033082P03LogY
  have hBridge8 : (q11EdgeS004G033082P03LogY ^ 2) = N3.frac (123862099350987529) (21593751850767819529) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G033082P03LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS004G033082P03LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS004G033082P03LogH5_exact : hsum (q11EdgeS004G033082P03LogY ^ 2) 5 1 = q11EdgeS004G033082P03LogH5 := by
  have hBridge1 : q11EdgeS004G033082P03LogY = N3.frac (351940477) (4646907773) := rfl
  have hInt2 : (4646907773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (4646907773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (21593751850767819529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (351940477 : Int) * (351940477 : Int) * (21593751850767819529 : Int) = (123862099350987529 : Int) * 4646907773 * 4646907773 := rfl
  have hBridge6 : (q11EdgeS004G033082P03LogY * q11EdgeS004G033082P03LogY) = N3.frac (123862099350987529) (21593751850767819529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G033082P03LogY ^ 2) = (q11EdgeS004G033082P03LogY * q11EdgeS004G033082P03LogY) := pow_two q11EdgeS004G033082P03LogY
  have hBridge8 : (q11EdgeS004G033082P03LogY ^ 2) = N3.frac (123862099350987529) (21593751850767819529) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G033082P03LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G033082P03LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (21593751850767819529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (123862099350987529 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 21593751850767819529 * 1 := rfl
  have hBridge23 : ((q11EdgeS004G033082P03LogY ^ 2) * q11EdgeS004G033082P03LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G033082P03LogY ^ 2) * q11EdgeS004G033082P03LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G033082P03LogY ^ 2) * q11EdgeS004G033082P03LogH6)) = q11EdgeS004G033082P03LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G033082P03LogY ^ 2) 5 0 q11EdgeS004G033082P03LogH6 q11EdgeS004G033082P03LogH5 q11EdgeS004G033082P03LogH6_exact hBridge32
theorem q11EdgeS004G033082P03LogH4_exact : hsum (q11EdgeS004G033082P03LogY ^ 2) 4 2 = q11EdgeS004G033082P03LogH4 := by
  have hBridge1 : q11EdgeS004G033082P03LogY = N3.frac (351940477) (4646907773) := rfl
  have hInt2 : (4646907773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (4646907773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (21593751850767819529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (351940477 : Int) * (351940477 : Int) * (21593751850767819529 : Int) = (123862099350987529 : Int) * 4646907773 * 4646907773 := rfl
  have hBridge6 : (q11EdgeS004G033082P03LogY * q11EdgeS004G033082P03LogY) = N3.frac (123862099350987529) (21593751850767819529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G033082P03LogY ^ 2) = (q11EdgeS004G033082P03LogY * q11EdgeS004G033082P03LogY) := pow_two q11EdgeS004G033082P03LogY
  have hBridge8 : (q11EdgeS004G033082P03LogY ^ 2) = N3.frac (123862099350987529) (21593751850767819529) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G033082P03LogH4 = N3.frac (238646029252604902580) (2137781433226014133371) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G033082P03LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (21593751850767819529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (237531270358446014819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (123862099350987529 : Int) * (1 : Int) * (237531270358446014819 : Int) = (123862099350987529 : Int) * 21593751850767819529 * 11 := rfl
  have hBridge23 : ((q11EdgeS004G033082P03LogY ^ 2) * q11EdgeS004G033082P03LogH5) = N3.frac (123862099350987529) (237531270358446014819) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (237531270358446014819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2137781433226014133371 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 237531270358446014819 + (123862099350987529 : Int) * 9) * (2137781433226014133371 : Int) = (238646029252604902580 : Int) * 9 * 237531270358446014819 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G033082P03LogY ^ 2) * q11EdgeS004G033082P03LogH5)) = N3.frac (238646029252604902580) (2137781433226014133371) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2137781433226014133371 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2137781433226014133371 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (238646029252604902580 : Int) * 2137781433226014133371 = (238646029252604902580 : Int) * 2137781433226014133371 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G033082P03LogY ^ 2) * q11EdgeS004G033082P03LogH5)) = q11EdgeS004G033082P03LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G033082P03LogY ^ 2) 4 1 q11EdgeS004G033082P03LogH5 q11EdgeS004G033082P03LogH4 q11EdgeS004G033082P03LogH5_exact hBridge32
theorem q11EdgeS004G033082P03LogH3_exact : hsum (q11EdgeS004G033082P03LogY ^ 2) 3 3 = q11EdgeS004G033082P03LogH3 := by
  have hBridge1 : q11EdgeS004G033082P03LogY = N3.frac (351940477) (4646907773) := rfl
  have hInt2 : (4646907773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (4646907773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (21593751850767819529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (351940477 : Int) * (351940477 : Int) * (21593751850767819529 : Int) = (123862099350987529 : Int) * 4646907773 * 4646907773 := rfl
  have hBridge6 : (q11EdgeS004G033082P03LogY * q11EdgeS004G033082P03LogY) = N3.frac (123862099350987529) (21593751850767819529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G033082P03LogY ^ 2) = (q11EdgeS004G033082P03LogY * q11EdgeS004G033082P03LogY) := pow_two q11EdgeS004G033082P03LogY
  have hBridge8 : (q11EdgeS004G033082P03LogY ^ 2) = N3.frac (123862099350987529) (21593751850767819529) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G033082P03LogH3 = N3.frac (46369636167556358265720700897711143875999) (323139052461829271456395047761475850815813) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G033082P03LogH4 = N3.frac (238646029252604902580) (2137781433226014133371) := rfl
  have hInt19 : (21593751850767819529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2137781433226014133371 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (46162721780261324493770721108782264402259 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (123862099350987529 : Int) * (238646029252604902580 : Int) * (46162721780261324493770721108782264402259 : Int) = (29559198185004824564282826989839924820 : Int) * 21593751850767819529 * 2137781433226014133371 := rfl
  have hBridge23 : ((q11EdgeS004G033082P03LogY ^ 2) * q11EdgeS004G033082P03LogH4) = N3.frac (29559198185004824564282826989839924820) (46162721780261324493770721108782264402259) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (46162721780261324493770721108782264402259 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (323139052461829271456395047761475850815813 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 46162721780261324493770721108782264402259 + (29559198185004824564282826989839924820 : Int) * 7) * (323139052461829271456395047761475850815813 : Int) = (46369636167556358265720700897711143875999 : Int) * 7 * 46162721780261324493770721108782264402259 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G033082P03LogY ^ 2) * q11EdgeS004G033082P03LogH4)) = N3.frac (46369636167556358265720700897711143875999) (323139052461829271456395047761475850815813) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (323139052461829271456395047761475850815813 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (323139052461829271456395047761475850815813 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (46369636167556358265720700897711143875999 : Int) * 323139052461829271456395047761475850815813 = (46369636167556358265720700897711143875999 : Int) * 323139052461829271456395047761475850815813 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G033082P03LogY ^ 2) * q11EdgeS004G033082P03LogH4)) = q11EdgeS004G033082P03LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G033082P03LogY ^ 2) 3 2 q11EdgeS004G033082P03LogH4 q11EdgeS004G033082P03LogH3 q11EdgeS004G033082P03LogH4_exact hBridge32
theorem q11EdgeS004G033082P03LogH2_exact : hsum (q11EdgeS004G033082P03LogY ^ 2) 2 4 = q11EdgeS004G033082P03LogH2 := by
  have hBridge1 : q11EdgeS004G033082P03LogY = N3.frac (351940477) (4646907773) := rfl
  have hInt2 : (4646907773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (4646907773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (21593751850767819529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (351940477 : Int) * (351940477 : Int) * (21593751850767819529 : Int) = (123862099350987529 : Int) * 4646907773 * 4646907773 := rfl
  have hBridge6 : (q11EdgeS004G033082P03LogY * q11EdgeS004G033082P03LogY) = N3.frac (123862099350987529) (21593751850767819529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G033082P03LogY ^ 2) = (q11EdgeS004G033082P03LogY * q11EdgeS004G033082P03LogY) := pow_two q11EdgeS004G033082P03LogY
  have hBridge8 : (q11EdgeS004G033082P03LogY ^ 2) = N3.frac (123862099350987529) (21593751850767819529) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G033082P03LogH2 = N3.frac (1000928816366037201604538544028942643690924944307975522927776) (4984131794394989542827450570441621358496024907230229859580055) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G033082P03LogH3 = N3.frac (46369636167556358265720700897711143875999) (323139052461829271456395047761475850815813) := rfl
  have hInt19 : (21593751850767819529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (323139052461829271456395047761475850815813 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (996826358878997908565490114088324271699204981446045971916011 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (123862099350987529 : Int) * (46369636167556358265720700897711143875999 : Int) * (996826358878997908565490114088324271699204981446045971916011 : Int) = (820491497407858607809685988123674398343992572385910202353 : Int) * 21593751850767819529 * 323139052461829271456395047761475850815813 := rfl
  have hBridge23 : ((q11EdgeS004G033082P03LogY ^ 2) * q11EdgeS004G033082P03LogH3) = N3.frac (820491497407858607809685988123674398343992572385910202353) (996826358878997908565490114088324271699204981446045971916011) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (996826358878997908565490114088324271699204981446045971916011 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (4984131794394989542827450570441621358496024907230229859580055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 996826358878997908565490114088324271699204981446045971916011 + (820491497407858607809685988123674398343992572385910202353 : Int) * 5) * (4984131794394989542827450570441621358496024907230229859580055 : Int) = (1000928816366037201604538544028942643690924944307975522927776 : Int) * 5 * 996826358878997908565490114088324271699204981446045971916011 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G033082P03LogY ^ 2) * q11EdgeS004G033082P03LogH3)) = N3.frac (1000928816366037201604538544028942643690924944307975522927776) (4984131794394989542827450570441621358496024907230229859580055) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (4984131794394989542827450570441621358496024907230229859580055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4984131794394989542827450570441621358496024907230229859580055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1000928816366037201604538544028942643690924944307975522927776 : Int) * 4984131794394989542827450570441621358496024907230229859580055 = (1000928816366037201604538544028942643690924944307975522927776 : Int) * 4984131794394989542827450570441621358496024907230229859580055 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G033082P03LogY ^ 2) * q11EdgeS004G033082P03LogH3)) = q11EdgeS004G033082P03LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G033082P03LogY ^ 2) 2 3 q11EdgeS004G033082P03LogH3 q11EdgeS004G033082P03LogH2 q11EdgeS004G033082P03LogH3_exact hBridge32
theorem q11EdgeS004G033082P03LogH1_exact : hsum (q11EdgeS004G033082P03LogY ^ 2) 1 5 = q11EdgeS004G033082P03LogH1 := by
  have hBridge1 : q11EdgeS004G033082P03LogY = N3.frac (351940477) (4646907773) := rfl
  have hInt2 : (4646907773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (4646907773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (21593751850767819529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (351940477 : Int) * (351940477 : Int) * (21593751850767819529 : Int) = (123862099350987529 : Int) * 4646907773 * 4646907773 := rfl
  have hBridge6 : (q11EdgeS004G033082P03LogY * q11EdgeS004G033082P03LogY) = N3.frac (123862099350987529) (21593751850767819529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G033082P03LogY ^ 2) = (q11EdgeS004G033082P03LogY * q11EdgeS004G033082P03LogY) := pow_two q11EdgeS004G033082P03LogY
  have hBridge8 : (q11EdgeS004G033082P03LogY ^ 2) = N3.frac (123862099350987529) (21593751850767819529) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G033082P03LogH1 = N3.frac (35999345531058509384733101367900085555448916051053786602928854792778808266336869) (107626105159687538798007200696991014952290318091625612398873836664696243967894095) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G033082P03LogH2 = N3.frac (1000928816366037201604538544028942643690924944307975522927776) (4984131794394989542827450570441621358496024907230229859580055) := rfl
  have hInt19 : (21593751850767819529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4984131794394989542827450570441621358496024907230229859580055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (107626105159687538798007200696991014952290318091625612398873836664696243967894095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (123862099350987529 : Int) * (1000928816366037201604538544028942643690924944307975522927776 : Int) * (107626105159687538798007200696991014952290318091625612398873836664696243967894095 : Int) = (123977144495996452064034468903080571352143353845249136637575904546726943705504 : Int) * 21593751850767819529 * 4984131794394989542827450570441621358496024907230229859580055 := rfl
  have hBridge23 : ((q11EdgeS004G033082P03LogY ^ 2) * q11EdgeS004G033082P03LogH2) = N3.frac (123977144495996452064034468903080571352143353845249136637575904546726943705504) (107626105159687538798007200696991014952290318091625612398873836664696243967894095) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (107626105159687538798007200696991014952290318091625612398873836664696243967894095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (107626105159687538798007200696991014952290318091625612398873836664696243967894095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 107626105159687538798007200696991014952290318091625612398873836664696243967894095 + (123977144495996452064034468903080571352143353845249136637575904546726943705504 : Int) * 3) * (107626105159687538798007200696991014952290318091625612398873836664696243967894095 : Int) = (35999345531058509384733101367900085555448916051053786602928854792778808266336869 : Int) * 3 * 107626105159687538798007200696991014952290318091625612398873836664696243967894095 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G033082P03LogY ^ 2) * q11EdgeS004G033082P03LogH2)) = N3.frac (35999345531058509384733101367900085555448916051053786602928854792778808266336869) (107626105159687538798007200696991014952290318091625612398873836664696243967894095) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (107626105159687538798007200696991014952290318091625612398873836664696243967894095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (107626105159687538798007200696991014952290318091625612398873836664696243967894095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (35999345531058509384733101367900085555448916051053786602928854792778808266336869 : Int) * 107626105159687538798007200696991014952290318091625612398873836664696243967894095 = (35999345531058509384733101367900085555448916051053786602928854792778808266336869 : Int) * 107626105159687538798007200696991014952290318091625612398873836664696243967894095 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G033082P03LogY ^ 2) * q11EdgeS004G033082P03LogH2)) = q11EdgeS004G033082P03LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G033082P03LogY ^ 2) 1 4 q11EdgeS004G033082P03LogH2 q11EdgeS004G033082P03LogH1 q11EdgeS004G033082P03LogH2_exact hBridge32
theorem q11EdgeS004G033082P03LogH0_exact : hsum (q11EdgeS004G033082P03LogY ^ 2) 0 6 = q11EdgeS004G033082P03LogH0 := by
  have hBridge1 : q11EdgeS004G033082P03LogY = N3.frac (351940477) (4646907773) := rfl
  have hInt2 : (4646907773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (4646907773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (21593751850767819529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (351940477 : Int) * (351940477 : Int) * (21593751850767819529 : Int) = (123862099350987529 : Int) * 4646907773 * 4646907773 := rfl
  have hBridge6 : (q11EdgeS004G033082P03LogY * q11EdgeS004G033082P03LogY) = N3.frac (123862099350987529) (21593751850767819529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G033082P03LogY ^ 2) = (q11EdgeS004G033082P03LogY * q11EdgeS004G033082P03LogY) := pow_two q11EdgeS004G033082P03LogY
  have hBridge8 : (q11EdgeS004G033082P03LogY ^ 2) = N3.frac (123862099350987529) (21593751850767819529) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G033082P03LogH0 = N3.frac (2328510361995673259710998181644604790929972085423382467454961658859477313409178732074217667676687956) (2324051407482934761713230522191026133537168830846028546753937004951322217268074455481823285144781255) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G033082P03LogH1 = N3.frac (35999345531058509384733101367900085555448916051053786602928854792778808266336869) (107626105159687538798007200696991014952290318091625612398873836664696243967894095) := rfl
  have hInt19 : (21593751850767819529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (107626105159687538798007200696991014952290318091625612398873836664696243967894095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2324051407482934761713230522191026133537168830846028546753937004951322217268074455481823285144781255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (123862099350987529 : Int) * (35999345531058509384733101367900085555448916051053786602928854792778808266336869 : Int) * (2324051407482934761713230522191026133537168830846028546753937004951322217268074455481823285144781255 : Int) = (4458954512738497997767659453578657392803254577353920701024653908155096141104276592394382531906701 : Int) * 21593751850767819529 * 107626105159687538798007200696991014952290318091625612398873836664696243967894095 := rfl
  have hBridge23 : ((q11EdgeS004G033082P03LogY ^ 2) * q11EdgeS004G033082P03LogH1) = N3.frac (4458954512738497997767659453578657392803254577353920701024653908155096141104276592394382531906701) (2324051407482934761713230522191026133537168830846028546753937004951322217268074455481823285144781255) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2324051407482934761713230522191026133537168830846028546753937004951322217268074455481823285144781255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2324051407482934761713230522191026133537168830846028546753937004951322217268074455481823285144781255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2324051407482934761713230522191026133537168830846028546753937004951322217268074455481823285144781255 + (4458954512738497997767659453578657392803254577353920701024653908155096141104276592394382531906701 : Int) * 1) * (2324051407482934761713230522191026133537168830846028546753937004951322217268074455481823285144781255 : Int) = (2328510361995673259710998181644604790929972085423382467454961658859477313409178732074217667676687956 : Int) * 1 * 2324051407482934761713230522191026133537168830846028546753937004951322217268074455481823285144781255 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G033082P03LogY ^ 2) * q11EdgeS004G033082P03LogH1)) = N3.frac (2328510361995673259710998181644604790929972085423382467454961658859477313409178732074217667676687956) (2324051407482934761713230522191026133537168830846028546753937004951322217268074455481823285144781255) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2324051407482934761713230522191026133537168830846028546753937004951322217268074455481823285144781255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2324051407482934761713230522191026133537168830846028546753937004951322217268074455481823285144781255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2328510361995673259710998181644604790929972085423382467454961658859477313409178732074217667676687956 : Int) * 2324051407482934761713230522191026133537168830846028546753937004951322217268074455481823285144781255 = (2328510361995673259710998181644604790929972085423382467454961658859477313409178732074217667676687956 : Int) * 2324051407482934761713230522191026133537168830846028546753937004951322217268074455481823285144781255 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G033082P03LogY ^ 2) * q11EdgeS004G033082P03LogH1)) = q11EdgeS004G033082P03LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G033082P03LogY ^ 2) 0 5 q11EdgeS004G033082P03LogH1 q11EdgeS004G033082P03LogH0 q11EdgeS004G033082P03LogH1_exact hBridge32
theorem q11EdgeS004G033082P03LogP0_exact : (q11EdgeS004G033082P03LogY ^ 2) ^ (0 : Nat) = q11EdgeS004G033082P03LogP0 := by
  have hBridge1 : q11EdgeS004G033082P03LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G033082P03LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS004G033082P03LogP1_exact : (q11EdgeS004G033082P03LogY ^ 2) ^ (1 : Nat) = q11EdgeS004G033082P03LogP1 := by
  have hBridge1 : q11EdgeS004G033082P03LogP1 = N3.frac (123862099350987529) (21593751850767819529) := rfl
  have hBridge2 : q11EdgeS004G033082P03LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G033082P03LogY = N3.frac (351940477) (4646907773) := rfl
  have hInt4 : (4646907773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (4646907773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (21593751850767819529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (351940477 : Int) * (351940477 : Int) * (21593751850767819529 : Int) = (123862099350987529 : Int) * 4646907773 * 4646907773 := rfl
  have hBridge8 : (q11EdgeS004G033082P03LogY * q11EdgeS004G033082P03LogY) = N3.frac (123862099350987529) (21593751850767819529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G033082P03LogY ^ 2) = (q11EdgeS004G033082P03LogY * q11EdgeS004G033082P03LogY) := pow_two q11EdgeS004G033082P03LogY
  have hBridge10 : (q11EdgeS004G033082P03LogY ^ 2) = N3.frac (123862099350987529) (21593751850767819529) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (21593751850767819529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (21593751850767819529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (123862099350987529 : Int) * (21593751850767819529 : Int) = (123862099350987529 : Int) * 1 * 21593751850767819529 := rfl
  have hBridge15 : (q11EdgeS004G033082P03LogP0 * (q11EdgeS004G033082P03LogY ^ 2)) = N3.frac (123862099350987529) (21593751850767819529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (21593751850767819529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (21593751850767819529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (123862099350987529 : Int) * 21593751850767819529 = (123862099350987529 : Int) * 21593751850767819529 := rfl
  have hBridge19 : (q11EdgeS004G033082P03LogP0 * (q11EdgeS004G033082P03LogY ^ 2)) = q11EdgeS004G033082P03LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G033082P03LogY ^ 2) 0 q11EdgeS004G033082P03LogP0 q11EdgeS004G033082P03LogP1 q11EdgeS004G033082P03LogP0_exact hBridge19
theorem q11EdgeS004G033082P03LogP2_exact : (q11EdgeS004G033082P03LogY ^ 2) ^ (2 : Nat) = q11EdgeS004G033082P03LogP2 := by
  have hBridge1 : q11EdgeS004G033082P03LogP2 = N3.frac (15341819655633905252718987513525841) (466290118992538631250209304129113781841) := rfl
  have hBridge2 : q11EdgeS004G033082P03LogP1 = N3.frac (123862099350987529) (21593751850767819529) := rfl
  have hBridge3 : q11EdgeS004G033082P03LogY = N3.frac (351940477) (4646907773) := rfl
  have hInt4 : (4646907773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (4646907773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (21593751850767819529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (351940477 : Int) * (351940477 : Int) * (21593751850767819529 : Int) = (123862099350987529 : Int) * 4646907773 * 4646907773 := rfl
  have hBridge8 : (q11EdgeS004G033082P03LogY * q11EdgeS004G033082P03LogY) = N3.frac (123862099350987529) (21593751850767819529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G033082P03LogY ^ 2) = (q11EdgeS004G033082P03LogY * q11EdgeS004G033082P03LogY) := pow_two q11EdgeS004G033082P03LogY
  have hBridge10 : (q11EdgeS004G033082P03LogY ^ 2) = N3.frac (123862099350987529) (21593751850767819529) := hBridge9.trans hBridge8
  have hInt11 : (21593751850767819529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (21593751850767819529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (466290118992538631250209304129113781841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (123862099350987529 : Int) * (123862099350987529 : Int) * (466290118992538631250209304129113781841 : Int) = (15341819655633905252718987513525841 : Int) * 21593751850767819529 * 21593751850767819529 := rfl
  have hBridge15 : (q11EdgeS004G033082P03LogP1 * (q11EdgeS004G033082P03LogY ^ 2)) = N3.frac (15341819655633905252718987513525841) (466290118992538631250209304129113781841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (466290118992538631250209304129113781841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (466290118992538631250209304129113781841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (15341819655633905252718987513525841 : Int) * 466290118992538631250209304129113781841 = (15341819655633905252718987513525841 : Int) * 466290118992538631250209304129113781841 := rfl
  have hBridge19 : (q11EdgeS004G033082P03LogP1 * (q11EdgeS004G033082P03LogY ^ 2)) = q11EdgeS004G033082P03LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G033082P03LogY ^ 2) 1 q11EdgeS004G033082P03LogP1 q11EdgeS004G033082P03LogP2 q11EdgeS004G033082P03LogP1_exact hBridge19
theorem q11EdgeS004G033082P03LogP3_exact : (q11EdgeS004G033082P03LogY ^ 2) ^ (3 : Nat) = q11EdgeS004G033082P03LogP3 := by
  have hBridge1 : q11EdgeS004G033082P03LogP3 = N3.frac (1900269990411060051463474583852059515754548010236889) (10068953119989877864297879940286103754537424055010565372889) := rfl
  have hBridge2 : q11EdgeS004G033082P03LogP2 = N3.frac (15341819655633905252718987513525841) (466290118992538631250209304129113781841) := rfl
  have hBridge3 : q11EdgeS004G033082P03LogY = N3.frac (351940477) (4646907773) := rfl
  have hInt4 : (4646907773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (4646907773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (21593751850767819529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (351940477 : Int) * (351940477 : Int) * (21593751850767819529 : Int) = (123862099350987529 : Int) * 4646907773 * 4646907773 := rfl
  have hBridge8 : (q11EdgeS004G033082P03LogY * q11EdgeS004G033082P03LogY) = N3.frac (123862099350987529) (21593751850767819529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G033082P03LogY ^ 2) = (q11EdgeS004G033082P03LogY * q11EdgeS004G033082P03LogY) := pow_two q11EdgeS004G033082P03LogY
  have hBridge10 : (q11EdgeS004G033082P03LogY ^ 2) = N3.frac (123862099350987529) (21593751850767819529) := hBridge9.trans hBridge8
  have hInt11 : (466290118992538631250209304129113781841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (21593751850767819529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (10068953119989877864297879940286103754537424055010565372889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (15341819655633905252718987513525841 : Int) * (123862099350987529 : Int) * (10068953119989877864297879940286103754537424055010565372889 : Int) = (1900269990411060051463474583852059515754548010236889 : Int) * 466290118992538631250209304129113781841 * 21593751850767819529 := rfl
  have hBridge15 : (q11EdgeS004G033082P03LogP2 * (q11EdgeS004G033082P03LogY ^ 2)) = N3.frac (1900269990411060051463474583852059515754548010236889) (10068953119989877864297879940286103754537424055010565372889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (10068953119989877864297879940286103754537424055010565372889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (10068953119989877864297879940286103754537424055010565372889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1900269990411060051463474583852059515754548010236889 : Int) * 10068953119989877864297879940286103754537424055010565372889 = (1900269990411060051463474583852059515754548010236889 : Int) * 10068953119989877864297879940286103754537424055010565372889 := rfl
  have hBridge19 : (q11EdgeS004G033082P03LogP2 * (q11EdgeS004G033082P03LogY ^ 2)) = q11EdgeS004G033082P03LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G033082P03LogY ^ 2) 2 q11EdgeS004G033082P03LogP2 q11EdgeS004G033082P03LogP3 q11EdgeS004G033082P03LogP2_exact hBridge19
theorem q11EdgeS004G033082P03LogP4_exact : (q11EdgeS004G033082P03LogY ^ 2) ^ (4 : Nat) = q11EdgeS004G033082P03LogP4 := by
  have hBridge1 : q11EdgeS004G033082P03LogP4 = N3.frac (235371430345994839156545645522845375034819556339839935394923374757281) (217426475070075835955570102418163666570283470892172954341159265989285341349281) := rfl
  have hBridge2 : q11EdgeS004G033082P03LogP3 = N3.frac (1900269990411060051463474583852059515754548010236889) (10068953119989877864297879940286103754537424055010565372889) := rfl
  have hBridge3 : q11EdgeS004G033082P03LogY = N3.frac (351940477) (4646907773) := rfl
  have hInt4 : (4646907773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (4646907773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (21593751850767819529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (351940477 : Int) * (351940477 : Int) * (21593751850767819529 : Int) = (123862099350987529 : Int) * 4646907773 * 4646907773 := rfl
  have hBridge8 : (q11EdgeS004G033082P03LogY * q11EdgeS004G033082P03LogY) = N3.frac (123862099350987529) (21593751850767819529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G033082P03LogY ^ 2) = (q11EdgeS004G033082P03LogY * q11EdgeS004G033082P03LogY) := pow_two q11EdgeS004G033082P03LogY
  have hBridge10 : (q11EdgeS004G033082P03LogY ^ 2) = N3.frac (123862099350987529) (21593751850767819529) := hBridge9.trans hBridge8
  have hInt11 : (10068953119989877864297879940286103754537424055010565372889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (21593751850767819529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (217426475070075835955570102418163666570283470892172954341159265989285341349281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1900269990411060051463474583852059515754548010236889 : Int) * (123862099350987529 : Int) * (217426475070075835955570102418163666570283470892172954341159265989285341349281 : Int) = (235371430345994839156545645522845375034819556339839935394923374757281 : Int) * 10068953119989877864297879940286103754537424055010565372889 * 21593751850767819529 := rfl
  have hBridge15 : (q11EdgeS004G033082P03LogP3 * (q11EdgeS004G033082P03LogY ^ 2)) = N3.frac (235371430345994839156545645522845375034819556339839935394923374757281) (217426475070075835955570102418163666570283470892172954341159265989285341349281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (217426475070075835955570102418163666570283470892172954341159265989285341349281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (217426475070075835955570102418163666570283470892172954341159265989285341349281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (235371430345994839156545645522845375034819556339839935394923374757281 : Int) * 217426475070075835955570102418163666570283470892172954341159265989285341349281 = (235371430345994839156545645522845375034819556339839935394923374757281 : Int) * 217426475070075835955570102418163666570283470892172954341159265989285341349281 := rfl
  have hBridge19 : (q11EdgeS004G033082P03LogP3 * (q11EdgeS004G033082P03LogY ^ 2)) = q11EdgeS004G033082P03LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G033082P03LogY ^ 2) 3 q11EdgeS004G033082P03LogP3 q11EdgeS004G033082P03LogP4 q11EdgeS004G033082P03LogP3_exact hBridge19
theorem q11EdgeS004G033082P03LogP5_exact : (q11EdgeS004G033082P03LogY ^ 2) ^ (5 : Nat) = q11EdgeS004G033082P03LogP5 := by
  have hBridge1 : q11EdgeS004G033082P03LogP5 = N3.frac (29153599489899653755433476886077980902028359567050936762636306321384234643218032948649) (4695053348450373255986324287254598249570038042113188983341286878689539832864796879761259161908649) := rfl
  have hBridge2 : q11EdgeS004G033082P03LogP4 = N3.frac (235371430345994839156545645522845375034819556339839935394923374757281) (217426475070075835955570102418163666570283470892172954341159265989285341349281) := rfl
  have hBridge3 : q11EdgeS004G033082P03LogY = N3.frac (351940477) (4646907773) := rfl
  have hInt4 : (4646907773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (4646907773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (21593751850767819529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (351940477 : Int) * (351940477 : Int) * (21593751850767819529 : Int) = (123862099350987529 : Int) * 4646907773 * 4646907773 := rfl
  have hBridge8 : (q11EdgeS004G033082P03LogY * q11EdgeS004G033082P03LogY) = N3.frac (123862099350987529) (21593751850767819529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G033082P03LogY ^ 2) = (q11EdgeS004G033082P03LogY * q11EdgeS004G033082P03LogY) := pow_two q11EdgeS004G033082P03LogY
  have hBridge10 : (q11EdgeS004G033082P03LogY ^ 2) = N3.frac (123862099350987529) (21593751850767819529) := hBridge9.trans hBridge8
  have hInt11 : (217426475070075835955570102418163666570283470892172954341159265989285341349281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (21593751850767819529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4695053348450373255986324287254598249570038042113188983341286878689539832864796879761259161908649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (235371430345994839156545645522845375034819556339839935394923374757281 : Int) * (123862099350987529 : Int) * (4695053348450373255986324287254598249570038042113188983341286878689539832864796879761259161908649 : Int) = (29153599489899653755433476886077980902028359567050936762636306321384234643218032948649 : Int) * 217426475070075835955570102418163666570283470892172954341159265989285341349281 * 21593751850767819529 := rfl
  have hBridge15 : (q11EdgeS004G033082P03LogP4 * (q11EdgeS004G033082P03LogY ^ 2)) = N3.frac (29153599489899653755433476886077980902028359567050936762636306321384234643218032948649) (4695053348450373255986324287254598249570038042113188983341286878689539832864796879761259161908649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4695053348450373255986324287254598249570038042113188983341286878689539832864796879761259161908649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4695053348450373255986324287254598249570038042113188983341286878689539832864796879761259161908649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (29153599489899653755433476886077980902028359567050936762636306321384234643218032948649 : Int) * 4695053348450373255986324287254598249570038042113188983341286878689539832864796879761259161908649 = (29153599489899653755433476886077980902028359567050936762636306321384234643218032948649 : Int) * 4695053348450373255986324287254598249570038042113188983341286878689539832864796879761259161908649 := rfl
  have hBridge19 : (q11EdgeS004G033082P03LogP4 * (q11EdgeS004G033082P03LogY ^ 2)) = q11EdgeS004G033082P03LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G033082P03LogY ^ 2) 4 q11EdgeS004G033082P03LogP4 q11EdgeS004G033082P03LogP5 q11EdgeS004G033082P03LogP4_exact hBridge19
theorem q11EdgeS004G033082P03LogP6_exact : (q11EdgeS004G033082P03LogY ^ 2) ^ (6 : Nat) = q11EdgeS004G033082P03LogP6 := by
  have hBridge1 : q11EdgeS004G033082P03LogP6 = N3.frac (3611026036456850259936763031552768968330270991613785279699115786026596569847234052650118347137896398321) (101383816932553895780282252125889528317340857007521143580432963647960072079022181033915904646693298516894283616206321) := rfl
  have hBridge2 : q11EdgeS004G033082P03LogP5 = N3.frac (29153599489899653755433476886077980902028359567050936762636306321384234643218032948649) (4695053348450373255986324287254598249570038042113188983341286878689539832864796879761259161908649) := rfl
  have hBridge3 : q11EdgeS004G033082P03LogY = N3.frac (351940477) (4646907773) := rfl
  have hInt4 : (4646907773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (4646907773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (21593751850767819529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (351940477 : Int) * (351940477 : Int) * (21593751850767819529 : Int) = (123862099350987529 : Int) * 4646907773 * 4646907773 := rfl
  have hBridge8 : (q11EdgeS004G033082P03LogY * q11EdgeS004G033082P03LogY) = N3.frac (123862099350987529) (21593751850767819529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G033082P03LogY ^ 2) = (q11EdgeS004G033082P03LogY * q11EdgeS004G033082P03LogY) := pow_two q11EdgeS004G033082P03LogY
  have hBridge10 : (q11EdgeS004G033082P03LogY ^ 2) = N3.frac (123862099350987529) (21593751850767819529) := hBridge9.trans hBridge8
  have hInt11 : (4695053348450373255986324287254598249570038042113188983341286878689539832864796879761259161908649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (21593751850767819529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (101383816932553895780282252125889528317340857007521143580432963647960072079022181033915904646693298516894283616206321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (29153599489899653755433476886077980902028359567050936762636306321384234643218032948649 : Int) * (123862099350987529 : Int) * (101383816932553895780282252125889528317340857007521143580432963647960072079022181033915904646693298516894283616206321 : Int) = (3611026036456850259936763031552768968330270991613785279699115786026596569847234052650118347137896398321 : Int) * 4695053348450373255986324287254598249570038042113188983341286878689539832864796879761259161908649 * 21593751850767819529 := rfl
  have hBridge15 : (q11EdgeS004G033082P03LogP5 * (q11EdgeS004G033082P03LogY ^ 2)) = N3.frac (3611026036456850259936763031552768968330270991613785279699115786026596569847234052650118347137896398321) (101383816932553895780282252125889528317340857007521143580432963647960072079022181033915904646693298516894283616206321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (101383816932553895780282252125889528317340857007521143580432963647960072079022181033915904646693298516894283616206321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (101383816932553895780282252125889528317340857007521143580432963647960072079022181033915904646693298516894283616206321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3611026036456850259936763031552768968330270991613785279699115786026596569847234052650118347137896398321 : Int) * 101383816932553895780282252125889528317340857007521143580432963647960072079022181033915904646693298516894283616206321 = (3611026036456850259936763031552768968330270991613785279699115786026596569847234052650118347137896398321 : Int) * 101383816932553895780282252125889528317340857007521143580432963647960072079022181033915904646693298516894283616206321 := rfl
  have hBridge19 : (q11EdgeS004G033082P03LogP5 * (q11EdgeS004G033082P03LogY ^ 2)) = q11EdgeS004G033082P03LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G033082P03LogY ^ 2) 5 q11EdgeS004G033082P03LogP5 q11EdgeS004G033082P03LogP6 q11EdgeS004G033082P03LogP5_exact hBridge19
def q11EdgeS004G033082P03LogPositive : QI := ⟨((928989222081 : Rat) / 1099511627776), ((928989222083 : Rat) / 1099511627776)⟩
theorem q11EdgeS004G033082P03LogPositive_exact : logPos q11EdgeS004G033082P03LogArgument q11EdgeS004G033082P03LogK = q11EdgeS004G033082P03LogPositive := by
  refine q11LogPos082_exact q11EdgeS004G033082P03LogArgument q11EdgeS004G033082P03LogK q11EdgeS004G033082P03LogDown q11EdgeS004G033082P03LogUp q11EdgeS004G033082P03LogY q11EdgeS004G033082P03LogH0 q11EdgeS004G033082P03LogP6 q11EdgeS004G033082P03LogPositive
    q11EdgeS004G033082P03LogDown_exact q11EdgeS004G033082P03LogUp_exact q11EdgeS004G033082P03LogY_exact q11EdgeS004G033082P03LogH0_exact q11EdgeS004G033082P03LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G033082P03LogDown = N3.frac (2499424125) (2147483648) := rfl
  have hBridge5 : q11EdgeS004G033082P03LogUp = N3.frac (1279705152001) (1099511627776) := rfl
  have hBridge6 : q11EdgeS004G033082P03LogY = N3.frac (351940477) (4646907773) := rfl
  have hBridge7 : q11EdgeS004G033082P03LogH0 = N3.frac (2328510361995673259710998181644604790929972085423382467454961658859477313409178732074217667676687956) (2324051407482934761713230522191026133537168830846028546753937004951322217268074455481823285144781255) := rfl
  have hBridge8 : q11EdgeS004G033082P03LogP6 = N3.frac (3611026036456850259936763031552768968330270991613785279699115786026596569847234052650118347137896398321) (101383816932553895780282252125889528317340857007521143580432963647960072079022181033915904646693298516894283616206321) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (2147483648 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2147483647 rfl
  have hInt11 : (0 : Int) * 2147483648 < (2499424125 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2499424124 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS004G033082P03LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (4646907773 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4646907772 rfl
  have hInt15 : (0 : Int) * 4646907773 ≤ (351940477 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 351940477 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS004G033082P03LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (4646907773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2324051407482934761713230522191026133537168830846028546753937004951322217268074455481823285144781255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (10799652550284039909057113710510328330780005824471732220090763786660638698050610011921227083951679444244195115 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (351940477 : Int) * (2328510361995673259710998181644604790929972085423382467454961658859477313409178732074217667676687956 : Int) * (10799652550284039909057113710510328330780005824471732220090763786660638698050610011921227083951679444244195115 : Int) = (819497047500199918958833582194134854596379649340589972549536182235715721651904859144455365363961041014795012 : Int) * 4646907773 * 2324051407482934761713230522191026133537168830846028546753937004951322217268074455481823285144781255 := rfl
  have hBridge21 : (q11EdgeS004G033082P03LogY * q11EdgeS004G033082P03LogH0) = N3.frac (819497047500199918958833582194134854596379649340589972549536182235715721651904859144455365363961041014795012) (10799652550284039909057113710510328330780005824471732220090763786660638698050610011921227083951679444244195115) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (10799652550284039909057113710510328330780005824471732220090763786660638698050610011921227083951679444244195115 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (10799652550284039909057113710510328330780005824471732220090763786660638698050610011921227083951679444244195115 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (819497047500199918958833582194134854596379649340589972549536182235715721651904859144455365363961041014795012 : Int) * (10799652550284039909057113710510328330780005824471732220090763786660638698050610011921227083951679444244195115 : Int) = (1638994095000399837917667164388269709192759298681179945099072364471431443303809718288910730727922082029590024 : Int) * 1 * 10799652550284039909057113710510328330780005824471732220090763786660638698050610011921227083951679444244195115 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS004G033082P03LogY * q11EdgeS004G033082P03LogH0)) = N3.frac (1638994095000399837917667164388269709192759298681179945099072364471431443303809718288910730727922082029590024) (10799652550284039909057113710510328330780005824471732220090763786660638698050610011921227083951679444244195115) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (4646907773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (101383816932553895780282252125889528317340857007521143580432963647960072079022181033915904646693298516894283616206321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (471121246960293715042825497537741823677154839118731521565762989481132094537648443285916993931045907625165418355415701826633133 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (351940477 : Int) * (3611026036456850259936763031552768968330270991613785279699115786026596569847234052650118347137896398321 : Int) * (471121246960293715042825497537741823677154839118731521565762989481132094537648443285916993931045907625165418355415701826633133 : Int) = (1270866225730043270399718371160647561384953466327818591112885226212430331478599369620325765198162843201674739117 : Int) * 4646907773 * 101383816932553895780282252125889528317340857007521143580432963647960072079022181033915904646693298516894283616206321 := rfl
  have hBridge31 : (q11EdgeS004G033082P03LogY * q11EdgeS004G033082P03LogP6) = N3.frac (1270866225730043270399718371160647561384953466327818591112885226212430331478599369620325765198162843201674739117) (471121246960293715042825497537741823677154839118731521565762989481132094537648443285916993931045907625165418355415701826633133) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (4646907773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (4646907773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (21593751850767819529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (351940477 : Int) * (351940477 : Int) * (21593751850767819529 : Int) = (123862099350987529 : Int) * 4646907773 * 4646907773 := rfl
  have hBridge36 : (q11EdgeS004G033082P03LogY * q11EdgeS004G033082P03LogY) = N3.frac (123862099350987529) (21593751850767819529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS004G033082P03LogY ^ 2) = (q11EdgeS004G033082P03LogY * q11EdgeS004G033082P03LogY) := pow_two q11EdgeS004G033082P03LogY
  have hBridge38 : (q11EdgeS004G033082P03LogY ^ 2) = N3.frac (123862099350987529) (21593751850767819529) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (21593751850767819529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (21593751850767819529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 21593751850767819529 - (123862099350987529 : Int) * 1) * (21593751850767819529 : Int) = (21469889751416832000 : Int) * 1 * 21593751850767819529 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS004G033082P03LogY ^ 2)) = N3.frac (21469889751416832000) (21593751850767819529) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (471121246960293715042825497537741823677154839118731521565762989481132094537648443285916993931045907625165418355415701826633133 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (21593751850767819529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (468418888097385780513495544748079543496642476899639676705392660197478930402246672573800753659731167691057711286638308491264000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (21469889751416832000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (1270866225730043270399718371160647561384953466327818591112885226212430331478599369620325765198162843201674739117 : Int) * 21593751850767819529 * (468418888097385780513495544748079543496642476899639676705392660197478930402246672573800753659731167691057711286638308491264000 : Int) = (1270866225730043270399718371160647561384953466327818591112885226212430331478599369620325765198162843201674739117 : Int) * 471121246960293715042825497537741823677154839118731521565762989481132094537648443285916993931045907625165418355415701826633133 * (21469889751416832000 : Int) := rfl
  have hBridge49 : ((q11EdgeS004G033082P03LogY * q11EdgeS004G033082P03LogP6) / ((1 : Rat) - (q11EdgeS004G033082P03LogY ^ 2))) = N3.frac (1270866225730043270399718371160647561384953466327818591112885226212430331478599369620325765198162843201674739117) (468418888097385780513495544748079543496642476899639676705392660197478930402246672573800753659731167691057711286638308491264000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (468418888097385780513495544748079543496642476899639676705392660197478930402246672573800753659731167691057711286638308491264000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (234209444048692890256747772374039771748321238449819838352696330098739465201123336286900376829865583845528855643319154245632000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (1270866225730043270399718371160647561384953466327818591112885226212430331478599369620325765198162843201674739117 : Int) * (234209444048692890256747772374039771748321238449819838352696330098739465201123336286900376829865583845528855643319154245632000 : Int) = (1270866225730043270399718371160647561384953466327818591112885226212430331478599369620325765198162843201674739117 : Int) * 1 * 468418888097385780513495544748079543496642476899639676705392660197478930402246672573800753659731167691057711286638308491264000 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS004G033082P03LogY * q11EdgeS004G033082P03LogP6) / ((1 : Rat) - (q11EdgeS004G033082P03LogY ^ 2)))) = N3.frac (1270866225730043270399718371160647561384953466327818591112885226212430331478599369620325765198162843201674739117) (234209444048692890256747772374039771748321238449819838352696330098739465201123336286900376829865583845528855643319154245632000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge60 : (q11EdgeS004G033082P03LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS004G033082P03LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge61 : (q11EdgeS004G033082P03LogK : Rat) = N3.frac (1) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS004G033082P03LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (2147483648 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((1279705152001 : Int) * 2147483648 - (2499424125 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 2147483648 := rfl
  have hBridge70 : (q11EdgeS004G033082P03LogUp - q11EdgeS004G033082P03LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (2147483648 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1279705152000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (2499424125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 2147483648 * (1279705152000 : Int) = (1 : Int) * 1099511627776 * (2499424125 : Int) := rfl
  have hBridge76 : ((q11EdgeS004G033082P03LogUp - q11EdgeS004G033082P03LogDown) / q11EdgeS004G033082P03LogDown) = N3.frac (1) (1279705152000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (10799652550284039909057113710510328330780005824471732220090763786660638698050610011921227083951679444244195115 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (234209444048692890256747772374039771748321238449819838352696330098739465201123336286900376829865583845528855643319154245632000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (702628332146078670770243317122119315244963715349459515058088990296218395603370008860701130489596751536586566929957462736896000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((1638994095000399837917667164388269709192759298681179945099072364471431443303809718288910730727922082029590024 : Int) * 234209444048692890256747772374039771748321238449819838352696330098739465201123336286900376829865583845528855643319154245632000 - (1270866225730043270399718371160647561384953466327818591112885226212430331478599369620325765198162843201674739117 : Int) * 10799652550284039909057113710510328330780005824471732220090763786660638698050610011921227083951679444244195115) * (702628332146078670770243317122119315244963715349459515058088990296218395603370008860701130489596751536586566929957462736896000 : Int) = (106633401584486460151679749566454985855455198631822661393713713624372294704063658349370701677961255132414882336640098287552249 : Int) * 10799652550284039909057113710510328330780005824471732220090763786660638698050610011921227083951679444244195115 * 234209444048692890256747772374039771748321238449819838352696330098739465201123336286900376829865583845528855643319154245632000 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS004G033082P03LogY * q11EdgeS004G033082P03LogH0)) - ((2 : Rat) * ((q11EdgeS004G033082P03LogY * q11EdgeS004G033082P03LogP6) / ((1 : Rat) - (q11EdgeS004G033082P03LogY ^ 2))))) = N3.frac (106633401584486460151679749566454985855455198631822661393713713624372294704063658349370701677961255132414882336640098287552249) (702628332146078670770243317122119315244963715349459515058088990296218395603370008860701130489596751536586566929957462736896000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS004G033082P03LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (702628332146078670770243317122119315244963715349459515058088990296218395603370008860701130489596751536586566929957462736896000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (2680314377388300593453381794441678296069960461995924053413730584320901472486000094836048623999011045595499294013814784000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((106633401584486460151679749566454985855455198631822661393713713624372294704063658349370701677961255132414882336640098287552249 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 702628332146078670770243317122119315244963715349459515058088990296218395603370008860701130489596751536586566929957462736896000) * (2680314377388300593453381794441678296069960461995924053413730584320901472486000094836048623999011045595499294013814784000000000000000000000 : Int) = (2264626499149618826686511999859488192609231418908144422617670646210326578829960245128162518001863818972471137118276239468336504334028161553 : Int) * 702628332146078670770243317122119315244963715349459515058088990296218395603370008860701130489596751536586566929957462736896000 * 1000000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS004G033082P03LogY * q11EdgeS004G033082P03LogH0)) - ((2 : Rat) * ((q11EdgeS004G033082P03LogY * q11EdgeS004G033082P03LogP6) / ((1 : Rat) - (q11EdgeS004G033082P03LogY ^ 2))))) + ((q11EdgeS004G033082P03LogK : Rat) * L2.lo)) = N3.frac (2264626499149618826686511999859488192609231418908144422617670646210326578829960245128162518001863818972471137118276239468336504334028161553) (2680314377388300593453381794441678296069960461995924053413730584320901472486000094836048623999011045595499294013814784000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (10799652550284039909057113710510328330780005824471732220090763786660638698050610011921227083951679444244195115 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (234209444048692890256747772374039771748321238449819838352696330098739465201123336286900376829865583845528855643319154245632000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (702628332146078670770243317122119315244963715349459515058088990296218395603370008860701130489596751536586566929957462736896000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((1638994095000399837917667164388269709192759298681179945099072364471431443303809718288910730727922082029590024 : Int) * 234209444048692890256747772374039771748321238449819838352696330098739465201123336286900376829865583845528855643319154245632000 + (1270866225730043270399718371160647561384953466327818591112885226212430331478599369620325765198162843201674739117 : Int) * 10799652550284039909057113710510328330780005824471732220090763786660638698050610011921227083951679444244195115) * (702628332146078670770243317122119315244963715349459515058088990296218395603370008860701130489596751536586566929957462736896000 : Int) = (106633401584494085349034129826077384165682162517190971114511680535918972015420932931359573274178977087006071313699308335986951 : Int) * 10799652550284039909057113710510328330780005824471732220090763786660638698050610011921227083951679444244195115 * 234209444048692890256747772374039771748321238449819838352696330098739465201123336286900376829865583845528855643319154245632000 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS004G033082P03LogY * q11EdgeS004G033082P03LogH0)) + ((2 : Rat) * ((q11EdgeS004G033082P03LogY * q11EdgeS004G033082P03LogP6) / ((1 : Rat) - (q11EdgeS004G033082P03LogY ^ 2))))) = N3.frac (106633401584494085349034129826077384165682162517190971114511680535918972015420932931359573274178977087006071313699308335986951) (702628332146078670770243317122119315244963715349459515058088990296218395603370008860701130489596751536586566929957462736896000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (702628332146078670770243317122119315244963715349459515058088990296218395603370008860701130489596751536586566929957462736896000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1279705152000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (702628332146078670770243317122119315244963715349459515058088990296218395603370008860701130489596751536586566929957462736896000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((106633401584494085349034129826077384165682162517190971114511680535918972015420932931359573274178977087006071313699308335986951 : Int) * 1279705152000 + (1 : Int) * 702628332146078670770243317122119315244963715349459515058088990296218395603370008860701130489596751536586566929957462736896000) * (702628332146078670770243317122119315244963715349459515058088990296218395603370008860701130489596751536586566929957462736896000 : Int) = (106633401585043140208310088004583055538584566300937685072688711861223888026493004004496403162366143759043972706423080512321799 : Int) * 702628332146078670770243317122119315244963715349459515058088990296218395603370008860701130489596751536586566929957462736896000 * 1279705152000 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS004G033082P03LogY * q11EdgeS004G033082P03LogH0)) + ((2 : Rat) * ((q11EdgeS004G033082P03LogY * q11EdgeS004G033082P03LogP6) / ((1 : Rat) - (q11EdgeS004G033082P03LogY ^ 2))))) + ((q11EdgeS004G033082P03LogUp - q11EdgeS004G033082P03LogDown) / q11EdgeS004G033082P03LogDown)) = N3.frac (106633401585043140208310088004583055538584566300937685072688711861223888026493004004496403162366143759043972706423080512321799) (702628332146078670770243317122119315244963715349459515058088990296218395603370008860701130489596751536586566929957462736896000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS004G033082P03LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (702628332146078670770243317122119315244963715349459515058088990296218395603370008860701130489596751536586566929957462736896000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (2680314377388300593453381794441678296069960461995924053413730584320901472486000094836048623999011045595499294013814784000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((106633401585043140208310088004583055538584566300937685072688711861223888026493004004496403162366143759043972706423080512321799 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 702628332146078670770243317122119315244963715349459515058088990296218395603370008860701130489596751536586566929957462736896000) * (2680314377388300593453381794441678296069960461995924053413730584320901472486000094836048623999011045595499294013814784000000000000000000000 : Int) = (2264626499151742392579048036428221973866477859743094461505533660249179472039369709565349407192569151291691838336967412931418385158803695087 : Int) * 702628332146078670770243317122119315244963715349459515058088990296218395603370008860701130489596751536586566929957462736896000 * 500000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS004G033082P03LogY * q11EdgeS004G033082P03LogH0)) + ((2 : Rat) * ((q11EdgeS004G033082P03LogY * q11EdgeS004G033082P03LogP6) / ((1 : Rat) - (q11EdgeS004G033082P03LogY ^ 2))))) + ((q11EdgeS004G033082P03LogUp - q11EdgeS004G033082P03LogDown) / q11EdgeS004G033082P03LogDown)) + ((q11EdgeS004G033082P03LogK : Rat) * L2.hi)) = N3.frac (2264626499151742392579048036428221973866477859743094461505533660249179472039369709565349407192569151291691838336967412931418385158803695087) (2680314377388300593453381794441678296069960461995924053413730584320901472486000094836048623999011045595499294013814784000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (2680314377388300593453381794441678296069960461995924053413730584320901472486000094836048623999011045595499294013814784000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (928989222081 : Int) * 2680314377388300593453381794441678296069960461995924053413730584320901472486000094836048623999011045595499294013814784000000000000000000000 ≤ (2264626499149618826686511999859488192609231418908144422617670646210326578829960245128162518001863818972471137118276239468336504334028161553 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2184451117174242872200375943934080945955167762472855143778147756470117373200907463368452039212221165415105641677601187228982736163730096128 rfl
  have hInt114 : (2264626499149618826686511999859488192609231418908144422617670646210326578829960245128162518001863818972471137118276239468336504334028161553 : Int) * 1099511627776 < ((928989222081 : Int)+1) * 2680314377388300593453381794441678296069960461995924053413730584320901472486000094836048623999011045595499294013814784000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 495863260214057721253005850507597350114792699523068909635582827850784099285092631467596584786789880180393652336213596771017263836269903871 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS004G033082P03LogY * q11EdgeS004G033082P03LogH0)) - ((2 : Rat) * ((q11EdgeS004G033082P03LogY * q11EdgeS004G033082P03LogP6) / ((1 : Rat) - (q11EdgeS004G033082P03LogY ^ 2))))) + ((q11EdgeS004G033082P03LogK : Rat) * L2.lo))) = N3.frac (928989222081) 1099511627776 := root129_rdn_cert (928989222081 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (2680314377388300593453381794441678296069960461995924053413730584320901472486000094836048623999011045595499294013814784000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((928989222083 : Int)-1) * 2680314377388300593453381794441678296069960461995924053413730584320901472486000094836048623999011045595499294013814784000000000000000000000 < (2264626499151742392579048036428221973866477859743094461505533660249179472039369709565349407192569151291691838336967412931418385158803695087 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1839022130977834135174935686846956607903601109705694386329101892634112983746647608930562643082584568578885438300520230449571041950943936511 rfl
  have hInt118 : (2264626499151742392579048036428221973866477859743094461505533660249179472039369709565349407192569151291691838336967412931418385158803695087 : Int) * 1099511627776 ≤ (928989222083 : Int) * 2680314377388300593453381794441678296069960461995924053413730584320901472486000094836048623999011045595499294013814784000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 841292246410466458278446107594721688166359352290229667084628691686788488739352485905485980916426477016613855713294553550428958049056063488 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS004G033082P03LogY * q11EdgeS004G033082P03LogH0)) + ((2 : Rat) * ((q11EdgeS004G033082P03LogY * q11EdgeS004G033082P03LogP6) / ((1 : Rat) - (q11EdgeS004G033082P03LogY ^ 2))))) + ((q11EdgeS004G033082P03LogUp - q11EdgeS004G033082P03LogDown) / q11EdgeS004G033082P03LogDown)) + ((q11EdgeS004G033082P03LogK : Rat) * L2.hi))) = N3.frac (928989222083) 1099511627776 := root129_rup_cert (928989222083 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS004G033082P03LogPositive.lo = N3.frac (928989222081) (1099511627776) := rfl
  have hBridge121 : q11EdgeS004G033082P03LogPositive.hi = N3.frac (928989222083) (1099511627776) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (928989222081 : Int) * 1099511627776 = (928989222081 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS004G033082P03LogY * q11EdgeS004G033082P03LogH0)) - ((2 : Rat) * ((q11EdgeS004G033082P03LogY * q11EdgeS004G033082P03LogP6) / ((1 : Rat) - (q11EdgeS004G033082P03LogY ^ 2))))) + ((q11EdgeS004G033082P03LogK : Rat) * L2.lo))) = q11EdgeS004G033082P03LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (928989222083 : Int) * 1099511627776 = (928989222083 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS004G033082P03LogY * q11EdgeS004G033082P03LogH0)) + ((2 : Rat) * ((q11EdgeS004G033082P03LogY * q11EdgeS004G033082P03LogP6) / ((1 : Rat) - (q11EdgeS004G033082P03LogY ^ 2))))) + ((q11EdgeS004G033082P03LogUp - q11EdgeS004G033082P03LogDown) / q11EdgeS004G033082P03LogDown)) + ((q11EdgeS004G033082P03LogK : Rat) * L2.hi))) = q11EdgeS004G033082P03LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS004G033082P03LogValue : QI := ⟨((928989222081 : Rat) / 1099511627776), ((928989222083 : Rat) / 1099511627776)⟩
theorem q11EdgeS004G033082P03LogValue_exact : logI q11EdgeS004G033082P03LogArgument = q11EdgeS004G033082P03LogValue := by
  refine q11LogI082_exact q11EdgeS004G033082P03LogArgument q11EdgeS004G033082P03LogK q11EdgeS004G033082P03LogPositive q11EdgeS004G033082P03LogValue q11EdgeS004G033082P03LogK_exact q11EdgeS004G033082P03LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G033082P03LogArgument = N3.frac (24449736699988186059885689562521111793121) (10503501433776724926088338412619626562500) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (10503501433776724926088338412619626562500 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10503501433776724926088338412619626562499 rfl
  have hInt7 : (0 : Int) * 10503501433776724926088338412619626562500 < (24449736699988186059885689562521111793121 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 24449736699988186059885689562521111793120 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS004G033082P03LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G033082P03LogPositive.lo = N3.frac (928989222081) (1099511627776) := rfl
  have hBridge10 : q11EdgeS004G033082P03LogPositive.hi = N3.frac (928989222083) (1099511627776) := rfl
  have hBridge11 : q11EdgeS004G033082P03LogValue.lo = N3.frac (928989222081) (1099511627776) := rfl
  have hBridge12 : q11EdgeS004G033082P03LogValue.hi = N3.frac (928989222083) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (928989222081 : Int) * 1099511627776 = (928989222081 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS004G033082P03LogPositive.lo = q11EdgeS004G033082P03LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (928989222083 : Int) * 1099511627776 = (928989222083 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS004G033082P03LogPositive.hi = q11EdgeS004G033082P03LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS004G033082P03AtanMagnitude : Rat := ((120286769282479012239 : Rat) / 99904103196875000000)
def q11EdgeS004G033082P03AtanReduced : Rat := ((99904103196875000000 : Rat) / 120286769282479012239)
def q11EdgeS004G033082P03AtanRatio : Rat := ((38756104940062963283 : Rat) / 780859386720541048956)
def q11EdgeS004G033082P03AtanDown : Rat := ((54571653685 : Rat) / 1099511627776)
def q11EdgeS004G033082P03AtanUp : Rat := ((27285826843 : Rat) / 549755813888)
def q11EdgeS004G033082P03AtanIndex : Nat := 3
theorem q11EdgeS004G033082P03AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS004G033082P03AtanArgument = q11EdgeS004G033082P03AtanMagnitude := by
  have hBridge1 : q11EdgeS004G033082P03AtanArgument = N3.frac (120286769282479012239) (99904103196875000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (99904103196875000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 99904103196874999999 rfl
  have hInt5 : (0 : Int) * 99904103196875000000 ≤ (120286769282479012239 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 120286769282479012239 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS004G033082P03AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G033082P03AtanMagnitude = N3.frac (120286769282479012239) (99904103196875000000) := rfl
  have hInt8 : (99904103196875000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (99904103196875000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (120286769282479012239 : Int) * 99904103196875000000 = (120286769282479012239 : Int) * 99904103196875000000 := rfl
  have hBridge11 : q11EdgeS004G033082P03AtanArgument = q11EdgeS004G033082P03AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G033082P03AtanReduced_exact : q11AtanPArg082 q11EdgeS004G033082P03AtanMagnitude = q11EdgeS004G033082P03AtanReduced := by
  have hBridge1 : q11EdgeS004G033082P03AtanMagnitude = N3.frac (120286769282479012239) (99904103196875000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (99904103196875000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 99904103196874999999 rfl
  have hInt5 : (1 : Int) * 99904103196875000000 < (120286769282479012239 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 20382666085604012238 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS004G033082P03AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (99904103196875000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (120286769282479012239 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (120286769282479012239 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 99904103196875000000 * (120286769282479012239 : Int) = (99904103196875000000 : Int) * 1 * (120286769282479012239 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS004G033082P03AtanMagnitude) = N3.frac (99904103196875000000) (120286769282479012239) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS004G033082P03AtanReduced = N3.frac (99904103196875000000) (120286769282479012239) := rfl
  have hInt14 : (120286769282479012239 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (120286769282479012239 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (99904103196875000000 : Int) * 120286769282479012239 = (99904103196875000000 : Int) * 120286769282479012239 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS004G033082P03AtanMagnitude) = q11EdgeS004G033082P03AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS004G033082P03AtanIndex_exact : atIdx q11EdgeS004G033082P03AtanReduced = q11EdgeS004G033082P03AtanIndex := by
  have hBridge1 : q11EdgeS004G033082P03AtanReduced = N3.frac (99904103196875000000) (120286769282479012239) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (120286769282479012239 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 120286769282479012238 rfl
  have hInt12 : (1 : Int) * 120286769282479012239 ≤ (99904103196875000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 678946056292520987761 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS004G033082P03AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt23 : 0 < (120286769282479012239 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 120286769282479012238 rfl
  have hInt24 : (3 : Int) * 120286769282479012239 ≤ (99904103196875000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 438372517727562963283 rfl
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS004G033082P03AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := rfl
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt35 : 0 < (120286769282479012239 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 120286769282479012238 rfl
  have hInt36 : (5 : Int) * 120286769282479012239 ≤ (99904103196875000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 197798979162604938805 rfl
  have hBridge37 : ((5 : Rat) / (8 : Rat)) ≤ q11EdgeS004G033082P03AtanReduced := by simpa only [hBridge33, hBridge1] using N3.le hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_neg (not_lt_of_ge hBridge37), q11EdgeS004G033082P03AtanIndex]
theorem q11EdgeS004G033082P03AtanRatio_exact : (q11EdgeS004G033082P03AtanReduced - (q11EdgeS004G033082P03AtanIndex : Rat) / 4) / (1 + q11EdgeS004G033082P03AtanReduced * ((q11EdgeS004G033082P03AtanIndex : Rat) / 4)) = q11EdgeS004G033082P03AtanRatio := by
  have hBridge1 : q11EdgeS004G033082P03AtanReduced = N3.frac (99904103196875000000) (120286769282479012239) := rfl
  have hBridge2 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge3 : (q11EdgeS004G033082P03AtanIndex : Rat) = (3 : Rat) := by simp only [q11EdgeS004G033082P03AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS004G033082P03AtanIndex : Rat) = N3.frac (3) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (3 : Int) * 1 * (4 : Int) = (3 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS004G033082P03AtanIndex : Rat) / (4 : Rat)) = N3.frac (3) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (120286769282479012239 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (481147077129916048956 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((99904103196875000000 : Int) * 4 - (3 : Int) * 120286769282479012239) * (481147077129916048956 : Int) = (38756104940062963283 : Int) * 120286769282479012239 * 4 := rfl
  have hBridge16 : (q11EdgeS004G033082P03AtanReduced - ((q11EdgeS004G033082P03AtanIndex : Rat) / (4 : Rat))) = N3.frac (38756104940062963283) (481147077129916048956) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (120286769282479012239 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (40095589760826337413 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (99904103196875000000 : Int) * (3 : Int) * (40095589760826337413 : Int) = (24976025799218750000 : Int) * 120286769282479012239 * 4 := rfl
  have hBridge22 : (q11EdgeS004G033082P03AtanReduced * ((q11EdgeS004G033082P03AtanIndex : Rat) / (4 : Rat))) = N3.frac (24976025799218750000) (40095589760826337413) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (40095589760826337413 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (40095589760826337413 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 40095589760826337413 + (24976025799218750000 : Int) * 1) * (40095589760826337413 : Int) = (65071615560045087413 : Int) * 1 * 40095589760826337413 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS004G033082P03AtanReduced * ((q11EdgeS004G033082P03AtanIndex : Rat) / (4 : Rat)))) = N3.frac (65071615560045087413) (40095589760826337413) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (481147077129916048956 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (40095589760826337413 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (780859386720541048956 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (65071615560045087413 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (38756104940062963283 : Int) * 40095589760826337413 * (780859386720541048956 : Int) = (38756104940062963283 : Int) * 481147077129916048956 * (65071615560045087413 : Int) := rfl
  have hBridge33 : ((q11EdgeS004G033082P03AtanReduced - ((q11EdgeS004G033082P03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G033082P03AtanReduced * ((q11EdgeS004G033082P03AtanIndex : Rat) / (4 : Rat))))) = N3.frac (38756104940062963283) (780859386720541048956) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS004G033082P03AtanRatio = N3.frac (38756104940062963283) (780859386720541048956) := rfl
  have hInt35 : (780859386720541048956 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (780859386720541048956 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (38756104940062963283 : Int) * 780859386720541048956 = (38756104940062963283 : Int) * 780859386720541048956 := rfl
  have hBridge38 : ((q11EdgeS004G033082P03AtanReduced - ((q11EdgeS004G033082P03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G033082P03AtanReduced * ((q11EdgeS004G033082P03AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS004G033082P03AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS004G033082P03AtanDown_exact : rdn q11EdgeS004G033082P03AtanRatio = q11EdgeS004G033082P03AtanDown := by
  have hBridge1 : q11EdgeS004G033082P03AtanRatio = N3.frac (38756104940062963283) (780859386720541048956) := rfl
  have hInt2 : 0 < (780859386720541048956 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (54571653685 : Int) * 780859386720541048956 ≤ (38756104940062963283 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 111249675767988145748 rfl
  have hInt4 : (38756104940062963283 : Int) * 1099511627776 < ((54571653685 : Int)+1) * 780859386720541048956 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 669609710952552903207 rfl
  have hBridge5 : (rdn q11EdgeS004G033082P03AtanRatio) = N3.frac (54571653685) 1099511627776 := root129_rdn_cert (54571653685 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G033082P03AtanDown = N3.frac (54571653685) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (54571653685 : Int) * 1099511627776 = (54571653685 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS004G033082P03AtanRatio) = q11EdgeS004G033082P03AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS004G033082P03AtanUp_exact : rup q11EdgeS004G033082P03AtanRatio = q11EdgeS004G033082P03AtanUp := by
  have hBridge1 : q11EdgeS004G033082P03AtanRatio = N3.frac (38756104940062963283) (780859386720541048956) := rfl
  have hInt2 : 0 < (780859386720541048956 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((54571653686 : Int)-1) * 780859386720541048956 < (38756104940062963283 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 111249675767988145747 rfl
  have hInt4 : (38756104940062963283 : Int) * 1099511627776 ≤ (54571653686 : Int) * 780859386720541048956 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 669609710952552903208 rfl
  have hBridge5 : (rup q11EdgeS004G033082P03AtanRatio) = N3.frac (54571653686) 1099511627776 := root129_rup_cert (54571653686 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G033082P03AtanUp = N3.frac (27285826843) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (54571653686 : Int) * 549755813888 = (27285826843 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS004G033082P03AtanRatio) = q11EdgeS004G033082P03AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS004G033082P03AtanH0 : Rat := ((1788031917362069087516405877870389331802194629443558665531139850161361986904789559693012607250685047966564605503227877069593 : Rat) / (693 * 2 ^ 400))
def q11EdgeS004G033082P03AtanH1 : Rat := ((492685002517993908188731473642188048128016943393645389231186439294819209642614253464500003250549471 : Rat) / (693 * 2 ^ 320))
def q11EdgeS004G033082P03AtanH2 : Rat := ((1222274673986891397079623644425524073503365456168816819121123495830572250893 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS004G033082P03AtanH3 : Rat := ((144412000804196171016897551787173062730615346486799 : Rat) / (693 * 2 ^ 160))
def q11EdgeS004G033082P03AtanH4 : Rat := ((13271381427287680755054911 : Rat) / (99 * 2 ^ 80))
def q11EdgeS004G033082P03AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G033082P03AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G033082P03AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G033082P03AtanP1 : Rat := ((2978065385915574079225 : Rat) / (1 * 2 ^ 80))
def q11EdgeS004G033082P03AtanP2 : Rat := ((8868873442788477171324716147798706576600625 : Rat) / (1 * 2 ^ 160))
def q11EdgeS004G033082P03AtanP3 : Rat := ((26412085012034252376928967457285431564051462066382694164934515625 : Rat) / (1 * 2 ^ 240))
def q11EdgeS004G033082P03AtanP4 : Rat := ((78656916144198735853391814252501216818622168060798042647576312811088840050780750390625 : Rat) / (1 * 2 ^ 320))
def q11EdgeS004G033082P03AtanP5 : Rat := ((234245439331902157379147391772101728405304535337417301639939143044372682494965031061812428796876043447265625 : Rat) / (1 * 2 ^ 400))
def q11EdgeS004G033082P03AtanP6 : Rat := ((697598234682924393526623085159733878499811068099589488861278816045581168155737877883704273575746179681418488748581944453369140625 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS004G033082P03AtanH6_exact : hsum (-q11EdgeS004G033082P03AtanDown ^ 2) 6 0 = q11EdgeS004G033082P03AtanH6 := by
  have hBridge1 : q11EdgeS004G033082P03AtanDown = N3.frac (54571653685) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (54571653685 : Int) * (54571653685 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2978065385915574079225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G033082P03AtanDown * q11EdgeS004G033082P03AtanDown) = N3.frac (2978065385915574079225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G033082P03AtanDown ^ 2) = (q11EdgeS004G033082P03AtanDown * q11EdgeS004G033082P03AtanDown) := pow_two q11EdgeS004G033082P03AtanDown
  have hBridge8 : (q11EdgeS004G033082P03AtanDown ^ 2) = N3.frac (2978065385915574079225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G033082P03AtanDown ^ 2)) = N3.frac (-2978065385915574079225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2978065385915574079225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G033082P03AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS004G033082P03AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS004G033082P03AtanH5_exact : hsum (-q11EdgeS004G033082P03AtanDown ^ 2) 5 1 = q11EdgeS004G033082P03AtanH5 := by
  have hBridge1 : q11EdgeS004G033082P03AtanDown = N3.frac (54571653685) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (54571653685 : Int) * (54571653685 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2978065385915574079225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G033082P03AtanDown * q11EdgeS004G033082P03AtanDown) = N3.frac (2978065385915574079225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G033082P03AtanDown ^ 2) = (q11EdgeS004G033082P03AtanDown * q11EdgeS004G033082P03AtanDown) := pow_two q11EdgeS004G033082P03AtanDown
  have hBridge8 : (q11EdgeS004G033082P03AtanDown ^ 2) = N3.frac (2978065385915574079225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G033082P03AtanDown ^ 2)) = N3.frac (-2978065385915574079225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2978065385915574079225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G033082P03AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G033082P03AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-2978065385915574079225 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS004G033082P03AtanDown ^ 2)) * q11EdgeS004G033082P03AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G033082P03AtanDown ^ 2)) * q11EdgeS004G033082P03AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G033082P03AtanDown ^ 2)) * q11EdgeS004G033082P03AtanH6)) = q11EdgeS004G033082P03AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G033082P03AtanDown ^ 2) 5 0 q11EdgeS004G033082P03AtanH6 q11EdgeS004G033082P03AtanH5 q11EdgeS004G033082P03AtanH6_exact hBridge33
private theorem root158SharedFracBridge_6178a8230985a361 : q11EdgeS004G033082P03AtanH4 = N3.frac (13271381427287680755054911) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS004G033082P03AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G033082P03AtanH4_exact : hsum (-q11EdgeS004G033082P03AtanDown ^ 2) 4 2 = q11EdgeS004G033082P03AtanH4 := by
  have hBridge1 : q11EdgeS004G033082P03AtanDown = N3.frac (54571653685) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (54571653685 : Int) * (54571653685 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2978065385915574079225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G033082P03AtanDown * q11EdgeS004G033082P03AtanDown) = N3.frac (2978065385915574079225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G033082P03AtanDown ^ 2) = (q11EdgeS004G033082P03AtanDown * q11EdgeS004G033082P03AtanDown) := pow_two q11EdgeS004G033082P03AtanDown
  have hBridge8 : (q11EdgeS004G033082P03AtanDown ^ 2) = N3.frac (2978065385915574079225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G033082P03AtanDown ^ 2)) = N3.frac (-2978065385915574079225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2978065385915574079225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G033082P03AtanH4 = N3.frac (13271381427287680755054911) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_6178a8230985a361
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G033082P03AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-2978065385915574079225 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-2978065385915574079225 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS004G033082P03AtanDown ^ 2)) * q11EdgeS004G033082P03AtanH5) = N3.frac (-2978065385915574079225) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-2978065385915574079225 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13271381427287680755054911 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G033082P03AtanDown ^ 2)) * q11EdgeS004G033082P03AtanH5)) = N3.frac (13271381427287680755054911) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13271381427287680755054911 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13271381427287680755054911 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G033082P03AtanDown ^ 2)) * q11EdgeS004G033082P03AtanH5)) = q11EdgeS004G033082P03AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G033082P03AtanDown ^ 2) 4 1 q11EdgeS004G033082P03AtanH5 q11EdgeS004G033082P03AtanH4 q11EdgeS004G033082P03AtanH5_exact hBridge33
private theorem root158SharedFracBridge_76c3b10391acab2e : q11EdgeS004G033082P03AtanH3 = N3.frac (144412000804196171016897551787173062730615346486799) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS004G033082P03AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G033082P03AtanH3_exact : hsum (-q11EdgeS004G033082P03AtanDown ^ 2) 3 3 = q11EdgeS004G033082P03AtanH3 := by
  have hBridge1 : q11EdgeS004G033082P03AtanDown = N3.frac (54571653685) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (54571653685 : Int) * (54571653685 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2978065385915574079225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G033082P03AtanDown * q11EdgeS004G033082P03AtanDown) = N3.frac (2978065385915574079225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G033082P03AtanDown ^ 2) = (q11EdgeS004G033082P03AtanDown * q11EdgeS004G033082P03AtanDown) := pow_two q11EdgeS004G033082P03AtanDown
  have hBridge8 : (q11EdgeS004G033082P03AtanDown ^ 2) = N3.frac (2978065385915574079225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G033082P03AtanDown ^ 2)) = N3.frac (-2978065385915574079225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2978065385915574079225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G033082P03AtanH3 = N3.frac (144412000804196171016897551787173062730615346486799) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_76c3b10391acab2e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G033082P03AtanH4 = N3.frac (13271381427287680755054911) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_6178a8230985a361
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-2978065385915574079225 : Int) * (13271381427287680755054911 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-39523041651888269323892378819850887903139323975 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G033082P03AtanDown ^ 2)) * q11EdgeS004G033082P03AtanH4) = N3.frac (-39523041651888269323892378819850887903139323975) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-39523041651888269323892378819850887903139323975 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144412000804196171016897551787173062730615346486799 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G033082P03AtanDown ^ 2)) * q11EdgeS004G033082P03AtanH4)) = N3.frac (144412000804196171016897551787173062730615346486799) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144412000804196171016897551787173062730615346486799 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144412000804196171016897551787173062730615346486799 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G033082P03AtanDown ^ 2)) * q11EdgeS004G033082P03AtanH4)) = q11EdgeS004G033082P03AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G033082P03AtanDown ^ 2) 3 2 q11EdgeS004G033082P03AtanH4 q11EdgeS004G033082P03AtanH3 q11EdgeS004G033082P03AtanH4_exact hBridge33
private theorem root158SharedFracBridge_1dcf4b80bff73819 : q11EdgeS004G033082P03AtanH2 = N3.frac (1222274673986891397079623644425524073503365456168816819121123495830572250893) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS004G033082P03AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G033082P03AtanH2_exact : hsum (-q11EdgeS004G033082P03AtanDown ^ 2) 2 4 = q11EdgeS004G033082P03AtanH2 := by
  have hBridge1 : q11EdgeS004G033082P03AtanDown = N3.frac (54571653685) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (54571653685 : Int) * (54571653685 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2978065385915574079225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G033082P03AtanDown * q11EdgeS004G033082P03AtanDown) = N3.frac (2978065385915574079225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G033082P03AtanDown ^ 2) = (q11EdgeS004G033082P03AtanDown * q11EdgeS004G033082P03AtanDown) := pow_two q11EdgeS004G033082P03AtanDown
  have hBridge8 : (q11EdgeS004G033082P03AtanDown ^ 2) = N3.frac (2978065385915574079225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G033082P03AtanDown ^ 2)) = N3.frac (-2978065385915574079225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2978065385915574079225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G033082P03AtanH2 = N3.frac (1222274673986891397079623644425524073503365456168816819121123495830572250893) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_1dcf4b80bff73819
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G033082P03AtanH3 = N3.frac (144412000804196171016897551787173062730615346486799) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_76c3b10391acab2e
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-2978065385915574079225 : Int) * (144412000804196171016897551787173062730615346486799 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-430068380905788664320304717863691593016176873197423771429920333042650775 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G033082P03AtanDown ^ 2)) * q11EdgeS004G033082P03AtanH3) = N3.frac (-430068380905788664320304717863691593016176873197423771429920333042650775) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-430068380905788664320304717863691593016176873197423771429920333042650775 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1222274673986891397079623644425524073503365456168816819121123495830572250893 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G033082P03AtanDown ^ 2)) * q11EdgeS004G033082P03AtanH3)) = N3.frac (1222274673986891397079623644425524073503365456168816819121123495830572250893) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1222274673986891397079623644425524073503365456168816819121123495830572250893 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1222274673986891397079623644425524073503365456168816819121123495830572250893 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G033082P03AtanDown ^ 2)) * q11EdgeS004G033082P03AtanH3)) = q11EdgeS004G033082P03AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G033082P03AtanDown ^ 2) 2 3 q11EdgeS004G033082P03AtanH3 q11EdgeS004G033082P03AtanH2 q11EdgeS004G033082P03AtanH3_exact hBridge33
private theorem root158SharedFracBridge_a90c79c35f453e9c : q11EdgeS004G033082P03AtanH1 = N3.frac (492685002517993908188731473642188048128016943393645389231186439294819209642614253464500003250549471) (((693 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS004G033082P03AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G033082P03AtanH1_exact : hsum (-q11EdgeS004G033082P03AtanDown ^ 2) 1 5 = q11EdgeS004G033082P03AtanH1 := by
  have hBridge1 : q11EdgeS004G033082P03AtanDown = N3.frac (54571653685) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (54571653685 : Int) * (54571653685 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2978065385915574079225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G033082P03AtanDown * q11EdgeS004G033082P03AtanDown) = N3.frac (2978065385915574079225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G033082P03AtanDown ^ 2) = (q11EdgeS004G033082P03AtanDown * q11EdgeS004G033082P03AtanDown) := pow_two q11EdgeS004G033082P03AtanDown
  have hBridge8 : (q11EdgeS004G033082P03AtanDown ^ 2) = N3.frac (2978065385915574079225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G033082P03AtanDown ^ 2)) = N3.frac (-2978065385915574079225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2978065385915574079225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G033082P03AtanH1 = N3.frac (492685002517993908188731473642188048128016943393645389231186439294819209642614253464500003250549471) (((693 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_a90c79c35f453e9c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G033082P03AtanH2 = N3.frac (1222274673986891397079623644425524073503365456168816819121123495830572250893) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_1dcf4b80bff73819
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-2978065385915574079225 : Int) * (1222274673986891397079623644425524073503365456168816819121123495830572250893 : Int) * (((693 * 2 ^ 320 : Nat) : Int) : Int) = (-728002779736320844518540482978490345207801270741400626580172112113547012713713590804238831799585 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G033082P03AtanDown ^ 2)) * q11EdgeS004G033082P03AtanH2) = N3.frac (-728002779736320844518540482978490345207801270741400626580172112113547012713713590804238831799585) (((693 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 320 : Nat) : Int) + (-728002779736320844518540482978490345207801270741400626580172112113547012713713590804238831799585 : Int) * 3) * (((693 * 2 ^ 320 : Nat) : Int) : Int) = (492685002517993908188731473642188048128016943393645389231186439294819209642614253464500003250549471 : Int) * 3 * ((693 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G033082P03AtanDown ^ 2)) * q11EdgeS004G033082P03AtanH2)) = N3.frac (492685002517993908188731473642188048128016943393645389231186439294819209642614253464500003250549471) (((693 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (492685002517993908188731473642188048128016943393645389231186439294819209642614253464500003250549471 : Int) * ((693 * 2 ^ 320 : Nat) : Int) = (492685002517993908188731473642188048128016943393645389231186439294819209642614253464500003250549471 : Int) * ((693 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G033082P03AtanDown ^ 2)) * q11EdgeS004G033082P03AtanH2)) = q11EdgeS004G033082P03AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G033082P03AtanDown ^ 2) 1 4 q11EdgeS004G033082P03AtanH2 q11EdgeS004G033082P03AtanH1 q11EdgeS004G033082P03AtanH2_exact hBridge33
private theorem root158SharedFracBridge_f3b479586fb33ebb : q11EdgeS004G033082P03AtanH0 = N3.frac (1788031917362069087516405877870389331802194629443558665531139850161361986904789559693012607250685047966564605503227877069593) (((693 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS004G033082P03AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G033082P03AtanH0_exact : hsum (-q11EdgeS004G033082P03AtanDown ^ 2) 0 6 = q11EdgeS004G033082P03AtanH0 := by
  have hBridge1 : q11EdgeS004G033082P03AtanDown = N3.frac (54571653685) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (54571653685 : Int) * (54571653685 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2978065385915574079225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G033082P03AtanDown * q11EdgeS004G033082P03AtanDown) = N3.frac (2978065385915574079225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G033082P03AtanDown ^ 2) = (q11EdgeS004G033082P03AtanDown * q11EdgeS004G033082P03AtanDown) := pow_two q11EdgeS004G033082P03AtanDown
  have hBridge8 : (q11EdgeS004G033082P03AtanDown ^ 2) = N3.frac (2978065385915574079225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G033082P03AtanDown ^ 2)) = N3.frac (-2978065385915574079225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2978065385915574079225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G033082P03AtanH0 = N3.frac (1788031917362069087516405877870389331802194629443558665531139850161361986904789559693012607250685047966564605503227877069593) (((693 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_f3b479586fb33ebb
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G033082P03AtanH1 = N3.frac (492685002517993908188731473642188048128016943393645389231186439294819209642614253464500003250549471) (((693 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_a90c79c35f453e9c
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-2978065385915574079225 : Int) * (492685002517993908188731473642188048128016943393645389231186439294819209642614253464500003250549471 : Int) * (((693 * 2 ^ 400 : Nat) : Int) : Int) = (-1467248152158565115146108327697897108291484987093228860507083921306815152881388185331622572450469218516292673886135839975 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G033082P03AtanDown ^ 2)) * q11EdgeS004G033082P03AtanH1) = N3.frac (-1467248152158565115146108327697897108291484987093228860507083921306815152881388185331622572450469218516292673886135839975) (((693 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 400 : Nat) : Int) + (-1467248152158565115146108327697897108291484987093228860507083921306815152881388185331622572450469218516292673886135839975 : Int) * 1) * (((693 * 2 ^ 400 : Nat) : Int) : Int) = (1788031917362069087516405877870389331802194629443558665531139850161361986904789559693012607250685047966564605503227877069593 : Int) * 1 * ((693 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G033082P03AtanDown ^ 2)) * q11EdgeS004G033082P03AtanH1)) = N3.frac (1788031917362069087516405877870389331802194629443558665531139850161361986904789559693012607250685047966564605503227877069593) (((693 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (1788031917362069087516405877870389331802194629443558665531139850161361986904789559693012607250685047966564605503227877069593 : Int) * ((693 * 2 ^ 400 : Nat) : Int) = (1788031917362069087516405877870389331802194629443558665531139850161361986904789559693012607250685047966564605503227877069593 : Int) * ((693 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G033082P03AtanDown ^ 2)) * q11EdgeS004G033082P03AtanH1)) = q11EdgeS004G033082P03AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G033082P03AtanDown ^ 2) 0 5 q11EdgeS004G033082P03AtanH1 q11EdgeS004G033082P03AtanH0 q11EdgeS004G033082P03AtanH1_exact hBridge33
theorem q11EdgeS004G033082P03AtanP0_exact : (q11EdgeS004G033082P03AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS004G033082P03AtanP0 := by
  have hBridge1 : q11EdgeS004G033082P03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G033082P03AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_9d248d7968f38955 : q11EdgeS004G033082P03AtanP1 = N3.frac (2978065385915574079225) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS004G033082P03AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G033082P03AtanP1_exact : (q11EdgeS004G033082P03AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS004G033082P03AtanP1 := by
  have hBridge1 : q11EdgeS004G033082P03AtanP1 = N3.frac (2978065385915574079225) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_9d248d7968f38955
  have hBridge2 : q11EdgeS004G033082P03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G033082P03AtanDown = N3.frac (54571653685) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (54571653685 : Int) * (54571653685 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2978065385915574079225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G033082P03AtanDown * q11EdgeS004G033082P03AtanDown) = N3.frac (2978065385915574079225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G033082P03AtanDown ^ 2) = (q11EdgeS004G033082P03AtanDown * q11EdgeS004G033082P03AtanDown) := pow_two q11EdgeS004G033082P03AtanDown
  have hBridge10 : (q11EdgeS004G033082P03AtanDown ^ 2) = N3.frac (2978065385915574079225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (2978065385915574079225 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2978065385915574079225 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G033082P03AtanP0 * (q11EdgeS004G033082P03AtanDown ^ 2)) = N3.frac (2978065385915574079225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2978065385915574079225 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (2978065385915574079225 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G033082P03AtanP0 * (q11EdgeS004G033082P03AtanDown ^ 2)) = q11EdgeS004G033082P03AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G033082P03AtanDown ^ 2) 0 q11EdgeS004G033082P03AtanP0 q11EdgeS004G033082P03AtanP1 q11EdgeS004G033082P03AtanP0_exact hBridge19
private theorem root158SharedFracBridge_d592c3c0e640b470 : q11EdgeS004G033082P03AtanP2 = N3.frac (8868873442788477171324716147798706576600625) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS004G033082P03AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G033082P03AtanP2_exact : (q11EdgeS004G033082P03AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS004G033082P03AtanP2 := by
  have hBridge1 : q11EdgeS004G033082P03AtanP2 = N3.frac (8868873442788477171324716147798706576600625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_d592c3c0e640b470
  have hBridge2 : q11EdgeS004G033082P03AtanP1 = N3.frac (2978065385915574079225) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_9d248d7968f38955
  have hBridge3 : q11EdgeS004G033082P03AtanDown = N3.frac (54571653685) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (54571653685 : Int) * (54571653685 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2978065385915574079225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G033082P03AtanDown * q11EdgeS004G033082P03AtanDown) = N3.frac (2978065385915574079225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G033082P03AtanDown ^ 2) = (q11EdgeS004G033082P03AtanDown * q11EdgeS004G033082P03AtanDown) := pow_two q11EdgeS004G033082P03AtanDown
  have hBridge10 : (q11EdgeS004G033082P03AtanDown ^ 2) = N3.frac (2978065385915574079225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2978065385915574079225 : Int) * (2978065385915574079225 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (8868873442788477171324716147798706576600625 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G033082P03AtanP1 * (q11EdgeS004G033082P03AtanDown ^ 2)) = N3.frac (8868873442788477171324716147798706576600625) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (8868873442788477171324716147798706576600625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (8868873442788477171324716147798706576600625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G033082P03AtanP1 * (q11EdgeS004G033082P03AtanDown ^ 2)) = q11EdgeS004G033082P03AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G033082P03AtanDown ^ 2) 1 q11EdgeS004G033082P03AtanP1 q11EdgeS004G033082P03AtanP2 q11EdgeS004G033082P03AtanP1_exact hBridge19
private theorem root158SharedFracBridge_cca4d2b5201a5dc3 : q11EdgeS004G033082P03AtanP3 = N3.frac (26412085012034252376928967457285431564051462066382694164934515625) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS004G033082P03AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G033082P03AtanP3_exact : (q11EdgeS004G033082P03AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS004G033082P03AtanP3 := by
  have hBridge1 : q11EdgeS004G033082P03AtanP3 = N3.frac (26412085012034252376928967457285431564051462066382694164934515625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_cca4d2b5201a5dc3
  have hBridge2 : q11EdgeS004G033082P03AtanP2 = N3.frac (8868873442788477171324716147798706576600625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_d592c3c0e640b470
  have hBridge3 : q11EdgeS004G033082P03AtanDown = N3.frac (54571653685) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (54571653685 : Int) * (54571653685 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2978065385915574079225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G033082P03AtanDown * q11EdgeS004G033082P03AtanDown) = N3.frac (2978065385915574079225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G033082P03AtanDown ^ 2) = (q11EdgeS004G033082P03AtanDown * q11EdgeS004G033082P03AtanDown) := pow_two q11EdgeS004G033082P03AtanDown
  have hBridge10 : (q11EdgeS004G033082P03AtanDown ^ 2) = N3.frac (2978065385915574079225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (8868873442788477171324716147798706576600625 : Int) * (2978065385915574079225 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (26412085012034252376928967457285431564051462066382694164934515625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G033082P03AtanP2 * (q11EdgeS004G033082P03AtanDown ^ 2)) = N3.frac (26412085012034252376928967457285431564051462066382694164934515625) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (26412085012034252376928967457285431564051462066382694164934515625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (26412085012034252376928967457285431564051462066382694164934515625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G033082P03AtanP2 * (q11EdgeS004G033082P03AtanDown ^ 2)) = q11EdgeS004G033082P03AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G033082P03AtanDown ^ 2) 2 q11EdgeS004G033082P03AtanP2 q11EdgeS004G033082P03AtanP3 q11EdgeS004G033082P03AtanP2_exact hBridge19
private theorem root158SharedFracBridge_17b3f0a3f2124c57 : q11EdgeS004G033082P03AtanP4 = N3.frac (78656916144198735853391814252501216818622168060798042647576312811088840050780750390625) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS004G033082P03AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G033082P03AtanP4_exact : (q11EdgeS004G033082P03AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS004G033082P03AtanP4 := by
  have hBridge1 : q11EdgeS004G033082P03AtanP4 = N3.frac (78656916144198735853391814252501216818622168060798042647576312811088840050780750390625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_17b3f0a3f2124c57
  have hBridge2 : q11EdgeS004G033082P03AtanP3 = N3.frac (26412085012034252376928967457285431564051462066382694164934515625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_cca4d2b5201a5dc3
  have hBridge3 : q11EdgeS004G033082P03AtanDown = N3.frac (54571653685) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (54571653685 : Int) * (54571653685 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2978065385915574079225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G033082P03AtanDown * q11EdgeS004G033082P03AtanDown) = N3.frac (2978065385915574079225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G033082P03AtanDown ^ 2) = (q11EdgeS004G033082P03AtanDown * q11EdgeS004G033082P03AtanDown) := pow_two q11EdgeS004G033082P03AtanDown
  have hBridge10 : (q11EdgeS004G033082P03AtanDown ^ 2) = N3.frac (2978065385915574079225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (26412085012034252376928967457285431564051462066382694164934515625 : Int) * (2978065385915574079225 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (78656916144198735853391814252501216818622168060798042647576312811088840050780750390625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G033082P03AtanP3 * (q11EdgeS004G033082P03AtanDown ^ 2)) = N3.frac (78656916144198735853391814252501216818622168060798042647576312811088840050780750390625) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (78656916144198735853391814252501216818622168060798042647576312811088840050780750390625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (78656916144198735853391814252501216818622168060798042647576312811088840050780750390625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G033082P03AtanP3 * (q11EdgeS004G033082P03AtanDown ^ 2)) = q11EdgeS004G033082P03AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G033082P03AtanDown ^ 2) 3 q11EdgeS004G033082P03AtanP3 q11EdgeS004G033082P03AtanP4 q11EdgeS004G033082P03AtanP3_exact hBridge19
private theorem root158SharedFracBridge_ed38ec3dc7de7349 : q11EdgeS004G033082P03AtanP5 = N3.frac (234245439331902157379147391772101728405304535337417301639939143044372682494965031061812428796876043447265625) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS004G033082P03AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G033082P03AtanP5_exact : (q11EdgeS004G033082P03AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS004G033082P03AtanP5 := by
  have hBridge1 : q11EdgeS004G033082P03AtanP5 = N3.frac (234245439331902157379147391772101728405304535337417301639939143044372682494965031061812428796876043447265625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_ed38ec3dc7de7349
  have hBridge2 : q11EdgeS004G033082P03AtanP4 = N3.frac (78656916144198735853391814252501216818622168060798042647576312811088840050780750390625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_17b3f0a3f2124c57
  have hBridge3 : q11EdgeS004G033082P03AtanDown = N3.frac (54571653685) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (54571653685 : Int) * (54571653685 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2978065385915574079225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G033082P03AtanDown * q11EdgeS004G033082P03AtanDown) = N3.frac (2978065385915574079225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G033082P03AtanDown ^ 2) = (q11EdgeS004G033082P03AtanDown * q11EdgeS004G033082P03AtanDown) := pow_two q11EdgeS004G033082P03AtanDown
  have hBridge10 : (q11EdgeS004G033082P03AtanDown ^ 2) = N3.frac (2978065385915574079225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (78656916144198735853391814252501216818622168060798042647576312811088840050780750390625 : Int) * (2978065385915574079225 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (234245439331902157379147391772101728405304535337417301639939143044372682494965031061812428796876043447265625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G033082P03AtanP4 * (q11EdgeS004G033082P03AtanDown ^ 2)) = N3.frac (234245439331902157379147391772101728405304535337417301639939143044372682494965031061812428796876043447265625) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (234245439331902157379147391772101728405304535337417301639939143044372682494965031061812428796876043447265625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (234245439331902157379147391772101728405304535337417301639939143044372682494965031061812428796876043447265625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G033082P03AtanP4 * (q11EdgeS004G033082P03AtanDown ^ 2)) = q11EdgeS004G033082P03AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G033082P03AtanDown ^ 2) 4 q11EdgeS004G033082P03AtanP4 q11EdgeS004G033082P03AtanP5 q11EdgeS004G033082P03AtanP4_exact hBridge19
private theorem root158SharedFracBridge_2f87b07640372dce : q11EdgeS004G033082P03AtanP6 = N3.frac (697598234682924393526623085159733878499811068099589488861278816045581168155737877883704273575746179681418488748581944453369140625) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS004G033082P03AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G033082P03AtanP6_exact : (q11EdgeS004G033082P03AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS004G033082P03AtanP6 := by
  have hBridge1 : q11EdgeS004G033082P03AtanP6 = N3.frac (697598234682924393526623085159733878499811068099589488861278816045581168155737877883704273575746179681418488748581944453369140625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_2f87b07640372dce
  have hBridge2 : q11EdgeS004G033082P03AtanP5 = N3.frac (234245439331902157379147391772101728405304535337417301639939143044372682494965031061812428796876043447265625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_ed38ec3dc7de7349
  have hBridge3 : q11EdgeS004G033082P03AtanDown = N3.frac (54571653685) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (54571653685 : Int) * (54571653685 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2978065385915574079225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G033082P03AtanDown * q11EdgeS004G033082P03AtanDown) = N3.frac (2978065385915574079225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G033082P03AtanDown ^ 2) = (q11EdgeS004G033082P03AtanDown * q11EdgeS004G033082P03AtanDown) := pow_two q11EdgeS004G033082P03AtanDown
  have hBridge10 : (q11EdgeS004G033082P03AtanDown ^ 2) = N3.frac (2978065385915574079225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (234245439331902157379147391772101728405304535337417301639939143044372682494965031061812428796876043447265625 : Int) * (2978065385915574079225 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (697598234682924393526623085159733878499811068099589488861278816045581168155737877883704273575746179681418488748581944453369140625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G033082P03AtanP5 * (q11EdgeS004G033082P03AtanDown ^ 2)) = N3.frac (697598234682924393526623085159733878499811068099589488861278816045581168155737877883704273575746179681418488748581944453369140625) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (697598234682924393526623085159733878499811068099589488861278816045581168155737877883704273575746179681418488748581944453369140625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (697598234682924393526623085159733878499811068099589488861278816045581168155737877883704273575746179681418488748581944453369140625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G033082P03AtanP5 * (q11EdgeS004G033082P03AtanDown ^ 2)) = q11EdgeS004G033082P03AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G033082P03AtanDown ^ 2) 5 q11EdgeS004G033082P03AtanP5 q11EdgeS004G033082P03AtanP6 q11EdgeS004G033082P03AtanP5_exact hBridge19
def q11EdgeS004G033082P03AtanSeries : QI := ⟨((1533505672383978398618044320971423176992325160502945967996031382628562597097814202651558568705770328765500510688119472870345955249906463446550467408482317143415 : Rat) / (9009 * 2 ^ 520)), ((1533505672412102284071598829280033406626445527327913620878730035244050408197246538522845320027045344311773336883040700080927316511116064128135155454647017370249 : Rat) / (9009 * 2 ^ 520))⟩
def q11EdgeS004G033082P03AtanShifted : QI := ⟨((10219648609719682056720320580151540515559114711380082438783207557622694238244781738313612126816648520266772464776928856595545254490642901558703716766723258477418013585840325859 : Rat) / (4295825958251953125 * 2 ^ 520)), ((10219648609733092570352368705117527034941236912810608117718205509094491862029824356360939183029498021510868694376061751709240681668011316536069641621530837445889416569714326301 : Rat) / (4295825958251953125 * 2 ^ 520))⟩
def q11EdgeS004G033082P03AtanPositive : QI := ⟨((12941724368727404359620599922747871421988195901121318440169576817578125292154877296247666764670389329975808131621791342700988533791720778871034130357084106697595503162431685859 : Rat) / (4295825958251953125 * 2 ^ 520)), ((12941724368740814873326372987680198796637690167498643721010374089531927842661057344132938994312763113882262811875334414194114806312352165547705150872446389431110497908937407261 : Rat) / (4295825958251953125 * 2 ^ 520))⟩
def q11EdgeS004G033082P03AtanValue : QI := ⟨((965044965339 : Rat) / 1099511627776), ((965044965341 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_9c27cc5ab42e0926 : q11EdgeS004G033082P03AtanSeries.lo = N3.frac (1533505672383978398618044320971423176992325160502945967996031382628562597097814202651558568705770328765500510688119472870345955249906463446550467408482317143415) (((9009 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G033082P03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_fdac6b48f88fae5d : q11EdgeS004G033082P03AtanSeries.hi = N3.frac (1533505672412102284071598829280033406626445527327913620878730035244050408197246538522845320027045344311773336883040700080927316511116064128135155454647017370249) (((9009 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G033082P03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G033082P03AtanSeries_exact : atser q11EdgeS004G033082P03AtanRatio = q11EdgeS004G033082P03AtanSeries := by
  refine q11Atser082_exact q11EdgeS004G033082P03AtanRatio q11EdgeS004G033082P03AtanDown q11EdgeS004G033082P03AtanUp q11EdgeS004G033082P03AtanH0 q11EdgeS004G033082P03AtanP6 q11EdgeS004G033082P03AtanSeries
    q11EdgeS004G033082P03AtanDown_exact q11EdgeS004G033082P03AtanUp_exact q11EdgeS004G033082P03AtanH0_exact q11EdgeS004G033082P03AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G033082P03AtanDown = N3.frac (54571653685) (1099511627776) := rfl
  have hBridge5 : q11EdgeS004G033082P03AtanUp = N3.frac (27285826843) (549755813888) := rfl
  have hBridge6 : q11EdgeS004G033082P03AtanH0 = N3.frac (1788031917362069087516405877870389331802194629443558665531139850161361986904789559693012607250685047966564605503227877069593) (((693 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_f3b479586fb33ebb
  have hBridge7 : q11EdgeS004G033082P03AtanP6 = N3.frac (697598234682924393526623085159733878499811068099589488861278816045581168155737877883704273575746179681418488748581944453369140625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_2f87b07640372dce
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (54571653685 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 54571653685 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS004G033082P03AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt14 : (((693 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt15 : (54571653685 : Int) * (1788031917362069087516405877870389331802194629443558665531139850161361986904789559693012607250685047966564605503227877069593 : Int) * (((693 * 2 ^ 440 : Nat) : Int) : Int) = (97575858572009372998989258323041291931227922240960787749346110486308637717291680919370718917223304416638977110700796857079581839900205 : Int) * 1099511627776 * ((693 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS004G033082P03AtanDown * q11EdgeS004G033082P03AtanH0) = N3.frac (97575858572009372998989258323041291931227922240960787749346110486308637717291680919370718917223304416638977110700796857079581839900205) (((693 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (54571653685 : Int) * (697598234682924393526623085159733878499811068099589488861278816045581168155737877883704273575746179681418488748581944453369140625 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (38069089274383905786573530830863260124253556946260748676803872555466276683152677617506330322530117133036153397543682907553167373653564453125 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS004G033082P03AtanDown * q11EdgeS004G033082P03AtanP6) = N3.frac (38069089274383905786573530830863260124253556946260748676803872555466276683152677617506330322530117133036153397543682907553167373653564453125) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (38069089274383905786573530830863260124253556946260748676803872555466276683152677617506330322530117133036153397543682907553167373653564453125 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (38069089274383905786573530830863260124253556946260748676803872555466276683152677617506330322530117133036153397543682907553167373653564453125 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS004G033082P03AtanDown * q11EdgeS004G033082P03AtanP6) / (13 : Rat)) = N3.frac (38069089274383905786573530830863260124253556946260748676803872555466276683152677617506330322530117133036153397543682907553167373653564453125) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((693 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt32 : ((97575858572009372998989258323041291931227922240960787749346110486308637717291680919370718917223304416638977110700796857079581839900205 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (38069089274383905786573530830863260124253556946260748676803872555466276683152677617506330322530117133036153397543682907553167373653564453125 : Int) * ((693 * 2 ^ 440 : Nat) : Int)) * (((9009 * 2 ^ 520 : Nat) : Int) : Int) = (1533505672383978398618044320971423176992325160502945967996031382628562597097814202651558568705770328765500510688119472870345955249906463446550467408482317143415 : Int) * ((693 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS004G033082P03AtanDown * q11EdgeS004G033082P03AtanH0) - ((q11EdgeS004G033082P03AtanDown * q11EdgeS004G033082P03AtanP6) / (13 : Rat))) = N3.frac (1533505672383978398618044320971423176992325160502945967996031382628562597097814202651558568705770328765500510688119472870345955249906463446550467408482317143415) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((693 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt37 : ((97575858572009372998989258323041291931227922240960787749346110486308637717291680919370718917223304416638977110700796857079581839900205 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (38069089274383905786573530830863260124253556946260748676803872555466276683152677617506330322530117133036153397543682907553167373653564453125 : Int) * ((693 * 2 ^ 440 : Nat) : Int)) * (((9009 * 2 ^ 520 : Nat) : Int) : Int) = (1533505672383978451381802055267516597183238892079424500211461310145960263147981564527818051555381506629274337714861819258454564245450973315240447292322649174665 : Int) * ((693 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS004G033082P03AtanDown * q11EdgeS004G033082P03AtanH0) + ((q11EdgeS004G033082P03AtanDown * q11EdgeS004G033082P03AtanP6) / (13 : Rat))) = N3.frac (1533505672383978451381802055267516597183238892079424500211461310145960263147981564527818051555381506629274337714861819258454564245450973315240447292322649174665) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((27285826843 : Int) * 1099511627776 - (54571653685 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS004G033082P03AtanUp - q11EdgeS004G033082P03AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt47 : ((1533505672383978451381802055267516597183238892079424500211461310145960263147981564527818051555381506629274337714861819258454564245450973315240447292322649174665 : Int) * 1099511627776 + (1 : Int) * ((9009 * 2 ^ 520 : Nat) : Int)) * (((9009 * 2 ^ 520 : Nat) : Int) : Int) = (1533505672412102284071598829280033406626445527327913620878730035244050408197246538522845320027045344311773336883040700080927316511116064128135155454647017370249 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS004G033082P03AtanDown * q11EdgeS004G033082P03AtanH0) + ((q11EdgeS004G033082P03AtanDown * q11EdgeS004G033082P03AtanP6) / (13 : Rat))) + (q11EdgeS004G033082P03AtanUp - q11EdgeS004G033082P03AtanDown)) = N3.frac (1533505672412102284071598829280033406626445527327913620878730035244050408197246538522845320027045344311773336883040700080927316511116064128135155454647017370249) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS004G033082P03AtanSeries.lo = N3.frac (1533505672383978398618044320971423176992325160502945967996031382628562597097814202651558568705770328765500510688119472870345955249906463446550467408482317143415) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_9c27cc5ab42e0926
  have hBridge52 : q11EdgeS004G033082P03AtanSeries.hi = N3.frac (1533505672412102284071598829280033406626445527327913620878730035244050408197246538522845320027045344311773336883040700080927316511116064128135155454647017370249) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_fdac6b48f88fae5d
  have hInt53 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt54 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt55 : (1533505672383978398618044320971423176992325160502945967996031382628562597097814202651558568705770328765500510688119472870345955249906463446550467408482317143415 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) = (1533505672383978398618044320971423176992325160502945967996031382628562597097814202651558568705770328765500510688119472870345955249906463446550467408482317143415 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS004G033082P03AtanDown * q11EdgeS004G033082P03AtanH0) - ((q11EdgeS004G033082P03AtanDown * q11EdgeS004G033082P03AtanP6) / (13 : Rat))) = q11EdgeS004G033082P03AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt58 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt59 : (1533505672412102284071598829280033406626445527327913620878730035244050408197246538522845320027045344311773336883040700080927316511116064128135155454647017370249 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) = (1533505672412102284071598829280033406626445527327913620878730035244050408197246538522845320027045344311773336883040700080927316511116064128135155454647017370249 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS004G033082P03AtanDown * q11EdgeS004G033082P03AtanH0) + ((q11EdgeS004G033082P03AtanDown * q11EdgeS004G033082P03AtanP6) / (13 : Rat))) + (q11EdgeS004G033082P03AtanUp - q11EdgeS004G033082P03AtanDown)) = q11EdgeS004G033082P03AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_961d8e6189a11a8a : q11EdgeS004G033082P03AtanShifted.lo = N3.frac (10219648609719682056720320580151540515559114711380082438783207557622694238244781738313612126816648520266772464776928856595545254490642901558703716766723258477418013585840325859) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G033082P03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_35077f72aea6de0b : q11EdgeS004G033082P03AtanShifted.hi = N3.frac (10219648609733092570352368705117527034941236912810608117718205509094491862029824356360939183029498021510868694376061751709240681668011316536069641621530837445889416569714326301) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G033082P03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G033082P03AtanShifted_exact : atanS q11EdgeS004G033082P03AtanReduced = q11EdgeS004G033082P03AtanShifted := by
  refine q11AtanS082_exact q11EdgeS004G033082P03AtanReduced q11EdgeS004G033082P03AtanRatio q11EdgeS004G033082P03AtanIndex q11EdgeS004G033082P03AtanSeries q11EdgeS004G033082P03AtanShifted
    q11EdgeS004G033082P03AtanIndex_exact q11EdgeS004G033082P03AtanRatio_exact q11EdgeS004G033082P03AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 3).lo = N3.frac (643501108793284386802) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 3).hi = N3.frac (643501108793284386803) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS004G033082P03AtanSeries.lo = N3.frac (1533505672383978398618044320971423176992325160502945967996031382628562597097814202651558568705770328765500510688119472870345955249906463446550467408482317143415) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_9c27cc5ab42e0926
  have hBridge9 : q11EdgeS004G033082P03AtanSeries.hi = N3.frac (1533505672412102284071598829280033406626445527327913620878730035244050408197246538522845320027045344311773336883040700080927316511116064128135155454647017370249) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_fdac6b48f88fae5d
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt12 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((643501108793284386802 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) + (1533505672383978398618044320971423176992325160502945967996031382628562597097814202651558568705770328765500510688119472870345955249906463446550467408482317143415 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (10219648609719682056720320580151540515559114711380082438783207557622694238244781738313612126816648520266772464776928856595545254490642901558703716766723258477418013585840325859 : Int) * 1000000000000000000000 * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 3).lo + q11EdgeS004G033082P03AtanSeries.lo) = N3.frac (10219648609719682056720320580151540515559114711380082438783207557622694238244781738313612126816648520266772464776928856595545254490642901558703716766723258477418013585840325859) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt17 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((643501108793284386803 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) + (1533505672412102284071598829280033406626445527327913620878730035244050408197246538522845320027045344311773336883040700080927316511116064128135155454647017370249 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (10219648609733092570352368705117527034941236912810608117718205509094491862029824356360939183029498021510868694376061751709240681668011316536069641621530837445889416569714326301 : Int) * 1000000000000000000000 * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 3).hi + q11EdgeS004G033082P03AtanSeries.hi) = N3.frac (10219648609733092570352368705117527034941236912810608117718205509094491862029824356360939183029498021510868694376061751709240681668011316536069641621530837445889416569714326301) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS004G033082P03AtanShifted.lo = N3.frac (10219648609719682056720320580151540515559114711380082438783207557622694238244781738313612126816648520266772464776928856595545254490642901558703716766723258477418013585840325859) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_961d8e6189a11a8a
  have hBridge21 : q11EdgeS004G033082P03AtanShifted.hi = N3.frac (10219648609733092570352368705117527034941236912810608117718205509094491862029824356360939183029498021510868694376061751709240681668011316536069641621530837445889416569714326301) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_35077f72aea6de0b
  have hInt22 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (10219648609719682056720320580151540515559114711380082438783207557622694238244781738313612126816648520266772464776928856595545254490642901558703716766723258477418013585840325859 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (10219648609719682056720320580151540515559114711380082438783207557622694238244781738313612126816648520266772464776928856595545254490642901558703716766723258477418013585840325859 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 3).lo + q11EdgeS004G033082P03AtanSeries.lo) = q11EdgeS004G033082P03AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt27 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt28 : (10219648609733092570352368705117527034941236912810608117718205509094491862029824356360939183029498021510868694376061751709240681668011316536069641621530837445889416569714326301 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (10219648609733092570352368705117527034941236912810608117718205509094491862029824356360939183029498021510868694376061751709240681668011316536069641621530837445889416569714326301 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 3).hi + q11EdgeS004G033082P03AtanSeries.hi) = q11EdgeS004G033082P03AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS004G033082P03AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_2524a5c705d9419d : q11EdgeS004G033082P03AtanPositive.lo = N3.frac (12941724368727404359620599922747871421988195901121318440169576817578125292154877296247666764670389329975808131621791342700988533791720778871034130357084106697595503162431685859) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G033082P03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_e1955c69f8506867 : q11EdgeS004G033082P03AtanPositive.hi = N3.frac (12941724368740814873326372987680198796637690167498643721010374089531927842661057344132938994312763113882262811875334414194114806312352165547705150872446389431110497908937407261) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G033082P03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G033082P03AtanPositive_exact : atanP q11EdgeS004G033082P03AtanMagnitude = q11EdgeS004G033082P03AtanPositive := by
  refine q11AtanP082_exact q11EdgeS004G033082P03AtanMagnitude q11EdgeS004G033082P03AtanReduced q11EdgeS004G033082P03AtanShifted q11EdgeS004G033082P03AtanPositive
    q11EdgeS004G033082P03AtanReduced_exact q11EdgeS004G033082P03AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G033082P03AtanMagnitude = N3.frac (120286769282479012239) (99904103196875000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (99904103196875000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 99904103196874999999 rfl
  have hInt7 : (1 : Int) * 99904103196875000000 < (120286769282479012239 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 20382666085604012238 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS004G033082P03AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS004G033082P03AtanShifted.lo = N3.frac (10219648609719682056720320580151540515559114711380082438783207557622694238244781738313612126816648520266772464776928856595545254490642901558703716766723258477418013585840325859) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_961d8e6189a11a8a
  have hBridge24 : q11EdgeS004G033082P03AtanShifted.hi = N3.frac (10219648609733092570352368705117527034941236912810608117718205509094491862029824356360939183029498021510868694376061751709240681668011316536069641621530837445889416569714326301) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_35077f72aea6de0b
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt32 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt33 : ((157079632679489661923 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) - (10219648609733092570352368705117527034941236912810608117718205509094491862029824356360939183029498021510868694376061751709240681668011316536069641621530837445889416569714326301 : Int) * 100000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (12941724368727404359620599922747871421988195901121318440169576817578125292154877296247666764670389329975808131621791342700988533791720778871034130357084106697595503162431685859 : Int) * 100000000000000000000 * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G033082P03AtanShifted.hi) = N3.frac (12941724368727404359620599922747871421988195901121318440169576817578125292154877296247666764670389329975808131621791342700988533791720778871034130357084106697595503162431685859) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt42 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt43 : ((314159265358979323847 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) - (10219648609719682056720320580151540515559114711380082438783207557622694238244781738313612126816648520266772464776928856595545254490642901558703716766723258477418013585840325859 : Int) * 200000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (12941724368740814873326372987680198796637690167498643721010374089531927842661057344132938994312763113882262811875334414194114806312352165547705150872446389431110497908937407261 : Int) * 200000000000000000000 * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G033082P03AtanShifted.lo) = N3.frac (12941724368740814873326372987680198796637690167498643721010374089531927842661057344132938994312763113882262811875334414194114806312352165547705150872446389431110497908937407261) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS004G033082P03AtanPositive.lo = N3.frac (12941724368727404359620599922747871421988195901121318440169576817578125292154877296247666764670389329975808131621791342700988533791720778871034130357084106697595503162431685859) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2524a5c705d9419d
  have hBridge46 : q11EdgeS004G033082P03AtanPositive.hi = N3.frac (12941724368740814873326372987680198796637690167498643721010374089531927842661057344132938994312763113882262811875334414194114806312352165547705150872446389431110497908937407261) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e1955c69f8506867
  have hInt47 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt48 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt49 : (12941724368727404359620599922747871421988195901121318440169576817578125292154877296247666764670389329975808131621791342700988533791720778871034130357084106697595503162431685859 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (12941724368727404359620599922747871421988195901121318440169576817578125292154877296247666764670389329975808131621791342700988533791720778871034130357084106697595503162431685859 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G033082P03AtanShifted.hi) = q11EdgeS004G033082P03AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt52 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt53 : (12941724368740814873326372987680198796637690167498643721010374089531927842661057344132938994312763113882262811875334414194114806312352165547705150872446389431110497908937407261 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (12941724368740814873326372987680198796637690167498643721010374089531927842661057344132938994312763113882262811875334414194114806312352165547705150872446389431110497908937407261 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G033082P03AtanShifted.lo) = q11EdgeS004G033082P03AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS004G033082P03AtanValue_exact : atanI q11EdgeS004G033082P03AtanArgument = q11EdgeS004G033082P03AtanValue := by
  refine q11AtanI082_exact q11EdgeS004G033082P03AtanArgument q11EdgeS004G033082P03AtanMagnitude q11EdgeS004G033082P03AtanPositive q11EdgeS004G033082P03AtanValue
    q11EdgeS004G033082P03AtanMagnitude_exact q11EdgeS004G033082P03AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G033082P03AtanArgument = N3.frac (120286769282479012239) (99904103196875000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (99904103196875000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 99904103196874999999 rfl
  have hInt7 : (0 : Int) * 99904103196875000000 ≤ (120286769282479012239 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 120286769282479012239 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS004G033082P03AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G033082P03AtanPositive.lo = N3.frac (12941724368727404359620599922747871421988195901121318440169576817578125292154877296247666764670389329975808131621791342700988533791720778871034130357084106697595503162431685859) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2524a5c705d9419d
  have hBridge10 : q11EdgeS004G033082P03AtanPositive.hi = N3.frac (12941724368740814873326372987680198796637690167498643721010374089531927842661057344132938994312763113882262811875334414194114806312352165547705150872446389431110497908937407261) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e1955c69f8506867
  have hInt11 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt12 : (965044965339 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) ≤ (12941724368727404359620599922747871421988195901121318440169576817578125292154877296247666764670389329975808131621791342700988533791720778871034130357084106697595503162431685859 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 341097433666708001956217997172357970232525640635492845329494172163674463907930908953193994019458133196241862583764808427814038592121766771108434988134379343018649228970819584 rfl
  have hInt13 : (12941724368727404359620599922747871421988195901121318440169576817578125292154877296247666764670389329975808131621791342700988533791720778871034130357084106697595503162431685859 : Int) * 1099511627776 < ((965044965339 : Int)+1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 14403890559601463051518194992187562410927338455765492498897991795425360221996925623518496136862577142689927206068829531433205093518818986237609917538209812656981350771029180415 rfl
  have hBridge14 : (rdn q11EdgeS004G033082P03AtanPositive.lo) = N3.frac (965044965339) 1099511627776 := root129_rdn_cert (965044965339 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt16 : ((965044965341 : Int)-1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) < (12941724368740814873326372987680198796637690167498643721010374089531927842661057344132938994312763113882262811875334414194114806312352165547705150872446389431110497908937407261 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 341125194345437500681619992802475868784527698535861896647602384525116976072370087456781350751880456056819722665181162837589414623813785455463985144000891177612876039151681535 rfl
  have hInt17 : (12941724368740814873326372987680198796637690167498643721010374089531927842661057344132938994312763113882262811875334414194114806312352165547705150872446389431110497908937407261 : Int) * 1099511627776 ≤ (965044965341 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 14403862798922733552792792996557444512375336397865123447579883583063917709832486445014908780130154819829349345987413177023429717487126967553254367382343300822387123960848318464 rfl
  have hBridge18 : (rup q11EdgeS004G033082P03AtanPositive.hi) = N3.frac (965044965341) 1099511627776 := root129_rup_cert (965044965341 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS004G033082P03AtanValue.lo = N3.frac (965044965339) (1099511627776) := rfl
  have hBridge20 : q11EdgeS004G033082P03AtanValue.hi = N3.frac (965044965341) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (965044965339 : Int) * 1099511627776 = (965044965339 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS004G033082P03AtanPositive.lo) = q11EdgeS004G033082P03AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (965044965341 : Int) * 1099511627776 = (965044965341 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS004G033082P03AtanPositive.hi) = q11EdgeS004G033082P03AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS004G033082P03 : EV := ⟨⟨((195418797079 : Rat) / 1099511627776), ((195418797083 : Rat) / 1099511627776)⟩, ⟨((928989222081 : Rat) / 2199023255552), ((928989222083 : Rat) / 2199023255552)⟩, ⟨((965044965339 : Rat) / 1099511627776), ((965044965341 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS004G033082P03AtU_exact : edge q11EdgeS004G033082P03U q11EdgeS004G033082Y = q11EdgeS004G033082P03 := by
  refine q11Edge082_exact q11EdgeS004G033082P03U q11EdgeS004G033082Y q11EdgeS004G033082P03LogArgument q11EdgeS004G033082P03AtanArgument q11EdgeS004G033082P03LogValue q11EdgeS004G033082P03AtanValue q11EdgeS004G033082P03
    q11EdgeS004G033082P03LogArgument_exact q11EdgeS004G033082P03AtanArgument_exact q11EdgeS004G033082P03LogValue_exact q11EdgeS004G033082P03AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G033082P03U = N3.frac (120286769282479012239) (102486591482870211250) := rfl
  have hBridge5 : q11EdgeS004G033082Y = N3.frac (79923282557500000) (81989273186296169) := rfl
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
  have hInt17 : 0 < (102486591482870211250 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 102486591482870211249 rfl
  have hInt18 : (0 : Int) * 102486591482870211250 ≤ (120286769282479012239 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 120286769282479012239 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS004G033082P03U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (81989273186296169 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 81989273186296168 rfl
  have hInt22 : (0 : Int) * 81989273186296169 ≤ (79923282557500000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 79923282557500000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS004G033082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS004G033082P03LogValue.lo = N3.frac (928989222081) (1099511627776) := rfl
  have hBridge25 : q11EdgeS004G033082P03LogValue.hi = N3.frac (928989222083) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (928989222081 : Int) * (2199023255552 : Int) = (928989222081 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G033082P03LogValue.lo) = N3.frac (928989222081) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (928989222083 : Int) * (2199023255552 : Int) = (928989222083 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G033082P03LogValue.hi) = N3.frac (928989222083) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS004G033082P03AtanValue.lo = N3.frac (965044965339) (1099511627776) := rfl
  have hBridge37 : q11EdgeS004G033082P03AtanValue.hi = N3.frac (965044965341) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((928989222081 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1270034033471 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G033082P03LogValue.lo) - (1 : Rat)) = N3.frac (-1270034033471) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (102486591482870211250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (225370398053089127184056975360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (120286769282479012239 : Int) * (-1270034033471 : Int) * (225370398053089127184056975360000 : Int) = (-152768290765022404483801144651569 : Int) * 102486591482870211250 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS004G033082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G033082P03LogValue.lo) - (1 : Rat))) = N3.frac (-152768290765022404483801144651569) (225370398053089127184056975360000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (81989273186296169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (2817129975663614089800712192 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (79923282557500000 : Int) * (965044965339 : Int) * (2817129975663614089800712192 : Int) = (2410298795171302836702890625 : Int) * 81989273186296169 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS004G033082Y * q11EdgeS004G033082P03AtanValue.lo) = N3.frac (2410298795171302836702890625) (2817129975663614089800712192) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (225370398053089127184056975360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2817129975663614089800712192 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (225370398053089127184056975360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-152768290765022404483801144651569 : Int) * 2817129975663614089800712192 + (2410298795171302836702890625 : Int) * 225370398053089127184056975360000) * (225370398053089127184056975360000 : Int) = (40055612848681822452430105348431 : Int) * 225370398053089127184056975360000 * 2817129975663614089800712192 := rfl
  have hBridge57 : ((q11EdgeS004G033082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G033082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS004G033082Y * q11EdgeS004G033082P03AtanValue.lo)) = N3.frac (40055612848681822452430105348431) (225370398053089127184056975360000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((928989222083 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1270034033469 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G033082P03LogValue.hi) - (1 : Rat)) = N3.frac (-1270034033469) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (102486591482870211250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (225370398053089127184056975360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (120286769282479012239 : Int) * (-1270034033469 : Int) * (225370398053089127184056975360000 : Int) = (-152768290764781830945236186627091 : Int) * 102486591482870211250 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS004G033082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G033082P03LogValue.hi) - (1 : Rat))) = N3.frac (-152768290764781830945236186627091) (225370398053089127184056975360000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (81989273186296169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (2817129975663614089800712192 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (79923282557500000 : Int) * (965044965341 : Int) * (2817129975663614089800712192 : Int) = (2410298795176298041862734375 : Int) * 81989273186296169 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS004G033082Y * q11EdgeS004G033082P03AtanValue.hi) = N3.frac (2410298795176298041862734375) (2817129975663614089800712192) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (225370398053089127184056975360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (2817129975663614089800712192 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (225370398053089127184056975360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-152768290764781830945236186627091 : Int) * 2817129975663614089800712192 + (2410298795176298041862734375 : Int) * 225370398053089127184056975360000) * (225370398053089127184056975360000 : Int) = (40055612849322012403782563372909 : Int) * 225370398053089127184056975360000 * 2817129975663614089800712192 := rfl
  have hBridge77 : ((q11EdgeS004G033082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G033082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS004G033082Y * q11EdgeS004G033082P03AtanValue.hi)) = N3.frac (40055612849322012403782563372909) (225370398053089127184056975360000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (225370398053089127184056975360000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (195418797079 : Int) * 225370398053089127184056975360000 ≤ (40055612848681822452430105348431 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 69330166291196706670189484179456 rfl
  have hInt80 : (40055612848681822452430105348431 : Int) * 1099511627776 < ((195418797079 : Int)+1) * 225370398053089127184056975360000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 156040231761892420513867491180543 rfl
  have hBridge81 : (rdn ((q11EdgeS004G033082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G033082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS004G033082Y * q11EdgeS004G033082P03AtanValue.lo))) = N3.frac (195418797079) 1099511627776 := root129_rdn_cert (195418797079 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (225370398053089127184056975360000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((195418797083 : Int)-1) * 225370398053089127184056975360000 < (40055612849322012403782563372909 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 97115267629308700310537590800383 rfl
  have hInt84 : (40055612849322012403782563372909 : Int) * 1099511627776 ≤ (195418797083 : Int) * 225370398053089127184056975360000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 128255130423780426873519384559616 rfl
  have hBridge85 : (rup ((q11EdgeS004G033082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G033082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS004G033082Y * q11EdgeS004G033082P03AtanValue.hi))) = N3.frac (195418797083) 1099511627776 := root129_rup_cert (195418797083 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS004G033082P03.g.lo = N3.frac (195418797079) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (195418797079 : Int) * 1099511627776 = (195418797079 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS004G033082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G033082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS004G033082Y * q11EdgeS004G033082P03AtanValue.lo))) = q11EdgeS004G033082P03.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS004G033082P03.g.hi = N3.frac (195418797083) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (195418797083 : Int) * 1099511627776 = (195418797083 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS004G033082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G033082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS004G033082Y * q11EdgeS004G033082P03AtanValue.hi))) = q11EdgeS004G033082P03.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS004G033082P03.l.lo = N3.frac (928989222081) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (928989222081 : Int) * 2199023255552 = (928989222081 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G033082P03LogValue.lo) = q11EdgeS004G033082P03.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS004G033082P03.l.hi = N3.frac (928989222083) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (928989222083 : Int) * 2199023255552 = (928989222083 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G033082P03LogValue.hi) = q11EdgeS004G033082P03.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS004G033082P03.a.lo = N3.frac (965044965339) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (965044965339 : Int) * 1099511627776 = (965044965339 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS004G033082P03AtanValue.lo = q11EdgeS004G033082P03.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS004G033082P03.a.hi = N3.frac (965044965341) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (965044965341 : Int) * 1099511627776 = (965044965341 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS004G033082P03AtanValue.hi = q11EdgeS004G033082P03.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS004G033082P03_exact : edge (q11EdgeS004G033082X - pinnedEdge 3) q11EdgeS004G033082Y = q11EdgeS004G033082P03 := by
  rw [q11EdgeS004G033082P03U_exact]
  exact q11EdgeS004G033082P03AtU_exact

end Li2Lean.P0.Q11Data
end
