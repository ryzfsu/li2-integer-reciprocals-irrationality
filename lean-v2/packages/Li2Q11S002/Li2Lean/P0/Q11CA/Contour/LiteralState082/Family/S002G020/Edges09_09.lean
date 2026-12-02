/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S002G020.Coordinates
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
def q11EdgeS002G020082F00U : Rat := ((3635608341703547570661 : Rat) / 1257456665819175445000)
def q11EdgeS002G020082F00LogArgument : Rat := ((13266527390792341552771441150984994787976921 : Rat) / 1581197266413077471910230259690948025000000)
def q11EdgeS002G020082F00AtanArgument : Rat := ((3635608341703547570661 : Rat) / 221086807675000000000)
theorem q11EdgeS002G020082F00U_exact : q11EdgeS002G020082X + frequencyEdge 0 = q11EdgeS002G020082F00U := by
  have hBridge1 : q11EdgeS002G020082X = N3.frac (3006880008793959848161) (1257456665819175445000) := rfl
  have hBridge2 : frequencyEdge 0 = N3.frac (1) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, Nat.cast_one, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1257456665819175445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1257456665819175445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((3006880008793959848161 : Int) * 2 + (1 : Int) * 1257456665819175445000) * (1257456665819175445000 : Int) = (3635608341703547570661 : Int) * 1257456665819175445000 * 2 := rfl
  have hBridge7 : (q11EdgeS002G020082X + frequencyEdge 0) = N3.frac (3635608341703547570661) (1257456665819175445000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS002G020082F00U = N3.frac (3635608341703547570661) (1257456665819175445000) := rfl
  have hInt9 : (1257456665819175445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1257456665819175445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (3635608341703547570661 : Int) * 1257456665819175445000 = (3635608341703547570661 : Int) * 1257456665819175445000 := rfl
  have hBridge12 : (q11EdgeS002G020082X + frequencyEdge 0) = q11EdgeS002G020082F00U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS002G020082F00LogArgument_exact : q11EdgeS002G020082F00U ^ 2 + q11EdgeS002G020082Y ^ 2 = q11EdgeS002G020082F00LogArgument := by
  have hBridge1 : q11EdgeS002G020082F00U = N3.frac (3635608341703547570661) (1257456665819175445000) := rfl
  have hInt2 : (1257456665819175445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1257456665819175445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1581197266413077471910230259690948025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (3635608341703547570661 : Int) * (3635608341703547570661 : Int) * (1581197266413077471910230259690948025000000 : Int) = (13217648014264419113865816150984994787976921 : Int) * 1257456665819175445000 * 1257456665819175445000 := rfl
  have hBridge6 : (q11EdgeS002G020082F00U * q11EdgeS002G020082F00U) = N3.frac (13217648014264419113865816150984994787976921) (1581197266413077471910230259690948025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G020082F00U ^ 2) = (q11EdgeS002G020082F00U * q11EdgeS002G020082F00U) := pow_two q11EdgeS002G020082F00U
  have hBridge8 : (q11EdgeS002G020082F00U ^ 2) = N3.frac (13217648014264419113865816150984994787976921) (1581197266413077471910230259690948025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G020082Y = N3.frac (44217361535000000) (251491333163835089) := rfl
  have hInt10 : (251491333163835089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (251491333163835089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (63247890656523098876409210387637921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (44217361535000000 : Int) * (44217361535000000 : Int) * (63247890656523098876409210387637921 : Int) = (1955175061116897556225000000000000 : Int) * 251491333163835089 * 251491333163835089 := rfl
  have hBridge14 : (q11EdgeS002G020082Y * q11EdgeS002G020082Y) = N3.frac (1955175061116897556225000000000000) (63247890656523098876409210387637921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS002G020082Y ^ 2) = (q11EdgeS002G020082Y * q11EdgeS002G020082Y) := pow_two q11EdgeS002G020082Y
  have hBridge16 : (q11EdgeS002G020082Y ^ 2) = N3.frac (1955175061116897556225000000000000) (63247890656523098876409210387637921) := hBridge15.trans hBridge14
  have hInt17 : (1581197266413077471910230259690948025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (63247890656523098876409210387637921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1581197266413077471910230259690948025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((13217648014264419113865816150984994787976921 : Int) * 63247890656523098876409210387637921 + (1955175061116897556225000000000000 : Int) * 1581197266413077471910230259690948025000000) * (1581197266413077471910230259690948025000000 : Int) = (13266527390792341552771441150984994787976921 : Int) * 1581197266413077471910230259690948025000000 * 63247890656523098876409210387637921 := rfl
  have hBridge21 : ((q11EdgeS002G020082F00U ^ 2) + (q11EdgeS002G020082Y ^ 2)) = N3.frac (13266527390792341552771441150984994787976921) (1581197266413077471910230259690948025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS002G020082F00LogArgument = N3.frac (13266527390792341552771441150984994787976921) (1581197266413077471910230259690948025000000) := rfl
  have hInt23 : (1581197266413077471910230259690948025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1581197266413077471910230259690948025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (13266527390792341552771441150984994787976921 : Int) * 1581197266413077471910230259690948025000000 = (13266527390792341552771441150984994787976921 : Int) * 1581197266413077471910230259690948025000000 := rfl
  have hBridge26 : ((q11EdgeS002G020082F00U ^ 2) + (q11EdgeS002G020082Y ^ 2)) = q11EdgeS002G020082F00LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS002G020082F00AtanArgument_exact : q11EdgeS002G020082F00U / q11EdgeS002G020082Y = q11EdgeS002G020082F00AtanArgument := by
  have hBridge1 : q11EdgeS002G020082F00U = N3.frac (3635608341703547570661) (1257456665819175445000) := rfl
  have hBridge2 : q11EdgeS002G020082Y = N3.frac (44217361535000000) (251491333163835089) := rfl
  have hInt3 : (1257456665819175445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (251491333163835089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (221086807675000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (44217361535000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (3635608341703547570661 : Int) * 251491333163835089 * (221086807675000000000 : Int) = (3635608341703547570661 : Int) * 1257456665819175445000 * (44217361535000000 : Int) := rfl
  have hBridge8 : (q11EdgeS002G020082F00U / q11EdgeS002G020082Y) = N3.frac (3635608341703547570661) (221086807675000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS002G020082F00AtanArgument = N3.frac (3635608341703547570661) (221086807675000000000) := rfl
  have hInt10 : (221086807675000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (221086807675000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3635608341703547570661 : Int) * 221086807675000000000 = (3635608341703547570661 : Int) * 221086807675000000000 := rfl
  have hBridge13 : (q11EdgeS002G020082F00U / q11EdgeS002G020082Y) = q11EdgeS002G020082F00AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS002G020082F00LogK : Int := 3
def q11EdgeS002G020082F00LogDown : Rat := ((1153137359599 : Rat) / 1099511627776)
def q11EdgeS002G020082F00LogUp : Rat := ((72071084975 : Rat) / 68719476736)
def q11EdgeS002G020082F00LogY : Rat := ((53625731823 : Rat) / 2252648987375)
theorem q11EdgeS002G020082F00LogK_exact : logRed q11EdgeS002G020082F00LogArgument = q11EdgeS002G020082F00LogK := by
  have hBridge1 : q11EdgeS002G020082F00LogArgument = N3.frac (13266527390792341552771441150984994787976921) (1581197266413077471910230259690948025000000) := rfl
  have hInt2 : (1581197266413077471910230259690948025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (103083060311719355770850216819815202581481 : Int) * 13266527390792341552771441150984994787976921 + (-864885281679243137364828744232609770574906 : Int) * 1581197266413077471910230259690948025000000 = 1 := rfl
  have hBridge4 : q11EdgeS002G020082F00LogArgument.num = (13266527390792341552771441150984994787976921 : Int) ∧ q11EdgeS002G020082F00LogArgument.den = (1581197266413077471910230259690948025000000 : Nat) := N3.canonical hInt2 (103083060311719355770850216819815202581481) (-864885281679243137364828744232609770574906) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 143 ≤ 13266527390792341552771441150984994787976921 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (13266527390792341552771441150984994787976921 : Nat) < 2 ^ (143 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 13266527390792341552771441150984994787976921 = 143 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 140 ≤ 1581197266413077471910230259690948025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (1581197266413077471910230259690948025000000 : Nat) < 2 ^ (140 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 1581197266413077471910230259690948025000000 = 140 := N3.log2 hInt8 hInt9
  have hBridge11 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt12 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt13 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge14 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (3 : Int) = (8 : Rat) := hBridge14
  have hBridge16 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge15.trans hBridge11
  have hInt17 : (1581197266413077471910230259690948025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (12649578131304619775281842077527584200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (13266527390792341552771441150984994787976921 : Int) * 1 * (12649578131304619775281842077527584200000000 : Int) = (13266527390792341552771441150984994787976921 : Int) * 1581197266413077471910230259690948025000000 * (8 : Int) := rfl
  have hBridge22 : (q11EdgeS002G020082F00LogArgument / pow2z (3 : Int)) = N3.frac (13266527390792341552771441150984994787976921) (12649578131304619775281842077527584200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (12649578131304619775281842077527584200000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12649578131304619775281842077527584199999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (13266527390792341552771441150984994787976921 : Int) * 3 ≤ (4 : Int) * 12649578131304619775281842077527584200000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10798730352841454442813044857155352436069237 rfl
  have hBridge42 : (q11EdgeS002G020082F00LogArgument / pow2z (3 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (12649578131304619775281842077527584200000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12649578131304619775281842077527584199999999 rfl
  have hInt45 : (2 : Int) * 12649578131304619775281842077527584200000000 ≤ (13266527390792341552771441150984994787976921 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 14500425909767785107750639297899815963930763 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS002G020082F00LogArgument / pow2z (3 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (143 : Int) - 140 = 3 := rfl
  have he : (Nat.log2 q11EdgeS002G020082F00LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS002G020082F00LogArgument.den : Int) = 3 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 13266527390792341552771441150984994787976921 : Int) - (Nat.log2 1581197266413077471910230259690948025000000 : Int)) = 3
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS002G020082F00LogArgument (3) he hBridge42 hBridge46
theorem q11EdgeS002G020082F00LogDown_exact : rdn (q11EdgeS002G020082F00LogArgument / pow2z q11EdgeS002G020082F00LogK) = q11EdgeS002G020082F00LogDown := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G020082F00LogK = pow2z (3 : Int) := by simp only [q11EdgeS002G020082F00LogK]
  have hBridge8 : pow2z q11EdgeS002G020082F00LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G020082F00LogArgument = N3.frac (13266527390792341552771441150984994787976921) (1581197266413077471910230259690948025000000) := rfl
  have hInt10 : (1581197266413077471910230259690948025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (12649578131304619775281842077527584200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (13266527390792341552771441150984994787976921 : Int) * 1 * (12649578131304619775281842077527584200000000 : Int) = (13266527390792341552771441150984994787976921 : Int) * 1581197266413077471910230259690948025000000 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS002G020082F00LogArgument / pow2z q11EdgeS002G020082F00LogK) = N3.frac (13266527390792341552771441150984994787976921) (12649578131304619775281842077527584200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (12649578131304619775281842077527584200000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1153137359599 : Int) * 12649578131304619775281842077527584200000000 ≤ (13266527390792341552771441150984994787976921 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 11115762263146564675847506602229666830557696 rfl
  have hInt18 : (13266527390792341552771441150984994787976921 : Int) * 1099511627776 < ((1153137359599 : Int)+1) * 12649578131304619775281842077527584200000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1533815868158055099434335475297917369442303 rfl
  have hBridge19 : (rdn (q11EdgeS002G020082F00LogArgument / pow2z q11EdgeS002G020082F00LogK)) = N3.frac (1153137359599) 1099511627776 := root129_rdn_cert (1153137359599 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G020082F00LogDown = N3.frac (1153137359599) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1153137359599 : Int) * 1099511627776 = (1153137359599 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS002G020082F00LogArgument / pow2z q11EdgeS002G020082F00LogK)) = q11EdgeS002G020082F00LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G020082F00LogUp_exact : rup (q11EdgeS002G020082F00LogArgument / pow2z q11EdgeS002G020082F00LogK) = q11EdgeS002G020082F00LogUp := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G020082F00LogK = pow2z (3 : Int) := by simp only [q11EdgeS002G020082F00LogK]
  have hBridge8 : pow2z q11EdgeS002G020082F00LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G020082F00LogArgument = N3.frac (13266527390792341552771441150984994787976921) (1581197266413077471910230259690948025000000) := rfl
  have hInt10 : (1581197266413077471910230259690948025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (12649578131304619775281842077527584200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (13266527390792341552771441150984994787976921 : Int) * 1 * (12649578131304619775281842077527584200000000 : Int) = (13266527390792341552771441150984994787976921 : Int) * 1581197266413077471910230259690948025000000 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS002G020082F00LogArgument / pow2z q11EdgeS002G020082F00LogK) = N3.frac (13266527390792341552771441150984994787976921) (12649578131304619775281842077527584200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (12649578131304619775281842077527584200000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1153137359600 : Int)-1) * 12649578131304619775281842077527584200000000 < (13266527390792341552771441150984994787976921 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11115762263146564675847506602229666830557695 rfl
  have hInt18 : (13266527390792341552771441150984994787976921 : Int) * 1099511627776 ≤ (1153137359600 : Int) * 12649578131304619775281842077527584200000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1533815868158055099434335475297917369442304 rfl
  have hBridge19 : (rup (q11EdgeS002G020082F00LogArgument / pow2z q11EdgeS002G020082F00LogK)) = N3.frac (1153137359600) 1099511627776 := root129_rup_cert (1153137359600 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G020082F00LogUp = N3.frac (72071084975) (68719476736) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1153137359600 : Int) * 68719476736 = (72071084975 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS002G020082F00LogArgument / pow2z q11EdgeS002G020082F00LogK)) = q11EdgeS002G020082F00LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G020082F00LogY_exact : logCoordinate q11EdgeS002G020082F00LogDown = q11EdgeS002G020082F00LogY := by
  have hBridge1 : q11EdgeS002G020082F00LogDown = N3.frac (1153137359599) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1153137359599 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (53625731823 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS002G020082F00LogDown - (1 : Rat)) = N3.frac (53625731823) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1153137359599 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2252648987375 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS002G020082F00LogDown + (1 : Rat)) = N3.frac (2252648987375) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2252648987375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2252648987375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (53625731823 : Int) * 1099511627776 * (2252648987375 : Int) = (53625731823 : Int) * 1099511627776 * (2252648987375 : Int) := rfl
  have hBridge19 : ((q11EdgeS002G020082F00LogDown - (1 : Rat)) / (q11EdgeS002G020082F00LogDown + (1 : Rat))) = N3.frac (53625731823) (2252648987375) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS002G020082F00LogDown = ((q11EdgeS002G020082F00LogDown - (1 : Rat)) / (q11EdgeS002G020082F00LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS002G020082F00LogDown = N3.frac (53625731823) (2252648987375) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS002G020082F00LogY = N3.frac (53625731823) (2252648987375) := rfl
  have hInt23 : (2252648987375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2252648987375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (53625731823 : Int) * 2252648987375 = (53625731823 : Int) * 2252648987375 := rfl
  have hBridge26 : logCoordinate q11EdgeS002G020082F00LogDown = q11EdgeS002G020082F00LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS002G020082F00LogH0 : Rat := ((259124231834589264435575555239568945128399595485156122458782143824796149739672781157948957313258293594737905824318535645936668 : Rat) / 259075275168573735400811665564577831934750654748160945855889214317827514120912185099368446785307732305561192333698272705078125)
def q11EdgeS002G020082F00LogH1 : Rat := ((51072442143058160822068407378031128785003821662288918303157607767525514732779265554909443803257998701 : Rat) / 153165225354598189971696225634223910465756269635169186905595546580021716699186494888722896575927734375)
def q11EdgeS002G020082F00LogH2 : Rat := ((2013064578864130546897521645426502641224347378904592486117922871421825127648 : Rat) / 10061248390564946471860835206539554727566575383922785764422959430694580078125)
def q11EdgeS002G020082F00LogH3 : Rat := ((283372860478930047474745029028615191373678233725687 : Rat) / 1982735681855086185558915506939101082205780517578125)
def q11EdgeS002G020082F00LogH4 : Rat := ((55844583535559712837426836 : Rat) / 502368318571839678029671875)
def q11EdgeS002G020082F00LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G020082F00LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G020082F00LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G020082F00LogP1 : Rat := ((2875719113552314903329 : Rat) / 5074427460321612909390625)
def q11EdgeS002G020082F00LogP2 : Rat := ((8269760420050111817100957006793322615282241 : Rat) / 25749814050066054357907993596611702366308837890625)
def q11EdgeS002G020082F00LogP3 : Rat := ((23781508104436526897178350256624584283782725509714553395965480289 : Rat) / 130665563513830473660530327357656554903462017973023191745752719879150390625)
def q11EdgeS002G020082F00LogP4 : Rat := ((68388937405027401843274057992015340735412709298061077117375124564579146561440089982081 : Rat) / 663052923612979177366650327420882729288988180238827648941972063116977128567906904280185699462890625)
def q11EdgeS002G020082F00LogP5 : Rat := ((196667374451170151121065380632372864490747296843711519610679173356336710478076360116561265271631128857247649 : Rat) / 3364613963228230329880670981358153661490268243482609686440119666465292391180677728563226581627373146825470030307769775390625)
def q11EdgeS002G020082F00LogP6 : Rat := ((565560127721380210701912378454496219638058620725635700873907012507193793333690298977938744588751500340959784664553214498447523521 : Rat) / 17073489488386865518841487867729942724561879369528035844330131305975499995741977065407851861191557712981092764427995366818518959917128086090087890625)
theorem q11EdgeS002G020082F00LogH6_exact : hsum (q11EdgeS002G020082F00LogY ^ 2) 6 0 = q11EdgeS002G020082F00LogH6 := by
  have hBridge1 : q11EdgeS002G020082F00LogY = N3.frac (53625731823) (2252648987375) := rfl
  have hInt2 : (2252648987375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2252648987375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5074427460321612909390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (53625731823 : Int) * (53625731823 : Int) * (5074427460321612909390625 : Int) = (2875719113552314903329 : Int) * 2252648987375 * 2252648987375 := rfl
  have hBridge6 : (q11EdgeS002G020082F00LogY * q11EdgeS002G020082F00LogY) = N3.frac (2875719113552314903329) (5074427460321612909390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G020082F00LogY ^ 2) = (q11EdgeS002G020082F00LogY * q11EdgeS002G020082F00LogY) := pow_two q11EdgeS002G020082F00LogY
  have hBridge8 : (q11EdgeS002G020082F00LogY ^ 2) = N3.frac (2875719113552314903329) (5074427460321612909390625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G020082F00LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS002G020082F00LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS002G020082F00LogH5_exact : hsum (q11EdgeS002G020082F00LogY ^ 2) 5 1 = q11EdgeS002G020082F00LogH5 := by
  have hBridge1 : q11EdgeS002G020082F00LogY = N3.frac (53625731823) (2252648987375) := rfl
  have hInt2 : (2252648987375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2252648987375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5074427460321612909390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (53625731823 : Int) * (53625731823 : Int) * (5074427460321612909390625 : Int) = (2875719113552314903329 : Int) * 2252648987375 * 2252648987375 := rfl
  have hBridge6 : (q11EdgeS002G020082F00LogY * q11EdgeS002G020082F00LogY) = N3.frac (2875719113552314903329) (5074427460321612909390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G020082F00LogY ^ 2) = (q11EdgeS002G020082F00LogY * q11EdgeS002G020082F00LogY) := pow_two q11EdgeS002G020082F00LogY
  have hBridge8 : (q11EdgeS002G020082F00LogY ^ 2) = N3.frac (2875719113552314903329) (5074427460321612909390625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G020082F00LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G020082F00LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (5074427460321612909390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2875719113552314903329 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 5074427460321612909390625 * 1 := rfl
  have hBridge23 : ((q11EdgeS002G020082F00LogY ^ 2) * q11EdgeS002G020082F00LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G020082F00LogY ^ 2) * q11EdgeS002G020082F00LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G020082F00LogY ^ 2) * q11EdgeS002G020082F00LogH6)) = q11EdgeS002G020082F00LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G020082F00LogY ^ 2) 5 0 q11EdgeS002G020082F00LogH6 q11EdgeS002G020082F00LogH5 q11EdgeS002G020082F00LogH6_exact hBridge32
theorem q11EdgeS002G020082F00LogH4_exact : hsum (q11EdgeS002G020082F00LogY ^ 2) 4 2 = q11EdgeS002G020082F00LogH4 := by
  have hBridge1 : q11EdgeS002G020082F00LogY = N3.frac (53625731823) (2252648987375) := rfl
  have hInt2 : (2252648987375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2252648987375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5074427460321612909390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (53625731823 : Int) * (53625731823 : Int) * (5074427460321612909390625 : Int) = (2875719113552314903329 : Int) * 2252648987375 * 2252648987375 := rfl
  have hBridge6 : (q11EdgeS002G020082F00LogY * q11EdgeS002G020082F00LogY) = N3.frac (2875719113552314903329) (5074427460321612909390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G020082F00LogY ^ 2) = (q11EdgeS002G020082F00LogY * q11EdgeS002G020082F00LogY) := pow_two q11EdgeS002G020082F00LogY
  have hBridge8 : (q11EdgeS002G020082F00LogY ^ 2) = N3.frac (2875719113552314903329) (5074427460321612909390625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G020082F00LogH4 = N3.frac (55844583535559712837426836) (502368318571839678029671875) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G020082F00LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (5074427460321612909390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (55818702063537742003296875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2875719113552314903329 : Int) * (1 : Int) * (55818702063537742003296875 : Int) = (2875719113552314903329 : Int) * 5074427460321612909390625 * 11 := rfl
  have hBridge23 : ((q11EdgeS002G020082F00LogY ^ 2) * q11EdgeS002G020082F00LogH5) = N3.frac (2875719113552314903329) (55818702063537742003296875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (55818702063537742003296875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (502368318571839678029671875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 55818702063537742003296875 + (2875719113552314903329 : Int) * 9) * (502368318571839678029671875 : Int) = (55844583535559712837426836 : Int) * 9 * 55818702063537742003296875 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G020082F00LogY ^ 2) * q11EdgeS002G020082F00LogH5)) = N3.frac (55844583535559712837426836) (502368318571839678029671875) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (502368318571839678029671875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (502368318571839678029671875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (55844583535559712837426836 : Int) * 502368318571839678029671875 = (55844583535559712837426836 : Int) * 502368318571839678029671875 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G020082F00LogY ^ 2) * q11EdgeS002G020082F00LogH5)) = q11EdgeS002G020082F00LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G020082F00LogY ^ 2) 4 1 q11EdgeS002G020082F00LogH5 q11EdgeS002G020082F00LogH4 q11EdgeS002G020082F00LogH5_exact hBridge32
theorem q11EdgeS002G020082F00LogH3_exact : hsum (q11EdgeS002G020082F00LogY ^ 2) 3 3 = q11EdgeS002G020082F00LogH3 := by
  have hBridge1 : q11EdgeS002G020082F00LogY = N3.frac (53625731823) (2252648987375) := rfl
  have hInt2 : (2252648987375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2252648987375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5074427460321612909390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (53625731823 : Int) * (53625731823 : Int) * (5074427460321612909390625 : Int) = (2875719113552314903329 : Int) * 2252648987375 * 2252648987375 := rfl
  have hBridge6 : (q11EdgeS002G020082F00LogY * q11EdgeS002G020082F00LogY) = N3.frac (2875719113552314903329) (5074427460321612909390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G020082F00LogY ^ 2) = (q11EdgeS002G020082F00LogY * q11EdgeS002G020082F00LogY) := pow_two q11EdgeS002G020082F00LogY
  have hBridge8 : (q11EdgeS002G020082F00LogY ^ 2) = N3.frac (2875719113552314903329) (5074427460321612909390625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G020082F00LogH3 = N3.frac (283372860478930047474745029028615191373678233725687) (1982735681855086185558915506939101082205780517578125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G020082F00LogH4 = N3.frac (55844583535559712837426836) (502368318571839678029671875) := rfl
  have hInt19 : (5074427460321612909390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (502368318571839678029671875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (283247954550726597936987929562728726029397216796875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2875719113552314903329 : Int) * (55844583535559712837426836 : Int) * (283247954550726597936987929562728726029397216796875 : Int) = (17843704029064219679585637983780763468716704116 : Int) * 5074427460321612909390625 * 502368318571839678029671875 := rfl
  have hBridge23 : ((q11EdgeS002G020082F00LogY ^ 2) * q11EdgeS002G020082F00LogH4) = N3.frac (17843704029064219679585637983780763468716704116) (283247954550726597936987929562728726029397216796875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (283247954550726597936987929562728726029397216796875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1982735681855086185558915506939101082205780517578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 283247954550726597936987929562728726029397216796875 + (17843704029064219679585637983780763468716704116 : Int) * 7) * (1982735681855086185558915506939101082205780517578125 : Int) = (283372860478930047474745029028615191373678233725687 : Int) * 7 * 283247954550726597936987929562728726029397216796875 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G020082F00LogY ^ 2) * q11EdgeS002G020082F00LogH4)) = N3.frac (283372860478930047474745029028615191373678233725687) (1982735681855086185558915506939101082205780517578125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1982735681855086185558915506939101082205780517578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1982735681855086185558915506939101082205780517578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (283372860478930047474745029028615191373678233725687 : Int) * 1982735681855086185558915506939101082205780517578125 = (283372860478930047474745029028615191373678233725687 : Int) * 1982735681855086185558915506939101082205780517578125 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G020082F00LogY ^ 2) * q11EdgeS002G020082F00LogH4)) = q11EdgeS002G020082F00LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G020082F00LogY ^ 2) 3 2 q11EdgeS002G020082F00LogH4 q11EdgeS002G020082F00LogH3 q11EdgeS002G020082F00LogH4_exact hBridge32
theorem q11EdgeS002G020082F00LogH2_exact : hsum (q11EdgeS002G020082F00LogY ^ 2) 2 4 = q11EdgeS002G020082F00LogH2 := by
  have hBridge1 : q11EdgeS002G020082F00LogY = N3.frac (53625731823) (2252648987375) := rfl
  have hInt2 : (2252648987375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2252648987375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5074427460321612909390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (53625731823 : Int) * (53625731823 : Int) * (5074427460321612909390625 : Int) = (2875719113552314903329 : Int) * 2252648987375 * 2252648987375 := rfl
  have hBridge6 : (q11EdgeS002G020082F00LogY * q11EdgeS002G020082F00LogY) = N3.frac (2875719113552314903329) (5074427460321612909390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G020082F00LogY ^ 2) = (q11EdgeS002G020082F00LogY * q11EdgeS002G020082F00LogY) := pow_two q11EdgeS002G020082F00LogY
  have hBridge8 : (q11EdgeS002G020082F00LogY ^ 2) = N3.frac (2875719113552314903329) (5074427460321612909390625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G020082F00LogH2 = N3.frac (2013064578864130546897521645426502641224347378904592486117922871421825127648) (10061248390564946471860835206539554727566575383922785764422959430694580078125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G020082F00LogH3 = N3.frac (283372860478930047474745029028615191373678233725687) (1982735681855086185558915506939101082205780517578125) := rfl
  have hInt19 : (5074427460321612909390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1982735681855086185558915506939101082205780517578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (10061248390564946471860835206539554727566575383922785764422959430694580078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2875719113552314903329 : Int) * (283372860478930047474745029028615191373678233725687 : Int) * (10061248390564946471860835206539554727566575383922785764422959430694580078125 : Int) = (814900751141252525354604118591695711032302120035333233330985282909112023 : Int) * 5074427460321612909390625 * 1982735681855086185558915506939101082205780517578125 := rfl
  have hBridge23 : ((q11EdgeS002G020082F00LogY ^ 2) * q11EdgeS002G020082F00LogH3) = N3.frac (814900751141252525354604118591695711032302120035333233330985282909112023) (10061248390564946471860835206539554727566575383922785764422959430694580078125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (10061248390564946471860835206539554727566575383922785764422959430694580078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (10061248390564946471860835206539554727566575383922785764422959430694580078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 10061248390564946471860835206539554727566575383922785764422959430694580078125 + (814900751141252525354604118591695711032302120035333233330985282909112023 : Int) * 5) * (10061248390564946471860835206539554727566575383922785764422959430694580078125 : Int) = (2013064578864130546897521645426502641224347378904592486117922871421825127648 : Int) * 5 * 10061248390564946471860835206539554727566575383922785764422959430694580078125 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G020082F00LogY ^ 2) * q11EdgeS002G020082F00LogH3)) = N3.frac (2013064578864130546897521645426502641224347378904592486117922871421825127648) (10061248390564946471860835206539554727566575383922785764422959430694580078125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (10061248390564946471860835206539554727566575383922785764422959430694580078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (10061248390564946471860835206539554727566575383922785764422959430694580078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2013064578864130546897521645426502641224347378904592486117922871421825127648 : Int) * 10061248390564946471860835206539554727566575383922785764422959430694580078125 = (2013064578864130546897521645426502641224347378904592486117922871421825127648 : Int) * 10061248390564946471860835206539554727566575383922785764422959430694580078125 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G020082F00LogY ^ 2) * q11EdgeS002G020082F00LogH3)) = q11EdgeS002G020082F00LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G020082F00LogY ^ 2) 2 3 q11EdgeS002G020082F00LogH3 q11EdgeS002G020082F00LogH2 q11EdgeS002G020082F00LogH3_exact hBridge32
theorem q11EdgeS002G020082F00LogH1_exact : hsum (q11EdgeS002G020082F00LogY ^ 2) 1 5 = q11EdgeS002G020082F00LogH1 := by
  have hBridge1 : q11EdgeS002G020082F00LogY = N3.frac (53625731823) (2252648987375) := rfl
  have hInt2 : (2252648987375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2252648987375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5074427460321612909390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (53625731823 : Int) * (53625731823 : Int) * (5074427460321612909390625 : Int) = (2875719113552314903329 : Int) * 2252648987375 * 2252648987375 := rfl
  have hBridge6 : (q11EdgeS002G020082F00LogY * q11EdgeS002G020082F00LogY) = N3.frac (2875719113552314903329) (5074427460321612909390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G020082F00LogY ^ 2) = (q11EdgeS002G020082F00LogY * q11EdgeS002G020082F00LogY) := pow_two q11EdgeS002G020082F00LogY
  have hBridge8 : (q11EdgeS002G020082F00LogY ^ 2) = N3.frac (2875719113552314903329) (5074427460321612909390625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G020082F00LogH1 = N3.frac (51072442143058160822068407378031128785003821662288918303157607767525514732779265554909443803257998701) (153165225354598189971696225634223910465756269635169186905595546580021716699186494888722896575927734375) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G020082F00LogH2 = N3.frac (2013064578864130546897521645426502641224347378904592486117922871421825127648) (10061248390564946471860835206539554727566575383922785764422959430694580078125) := rfl
  have hInt19 : (5074427460321612909390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (10061248390564946471860835206539554727566575383922785764422959430694580078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (51055075118199396657232075211407970155252089878389728968531848860007238899728831629574298858642578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2875719113552314903329 : Int) * (2013064578864130546897521645426502641224347378904592486117922871421825127648 : Int) * (51055075118199396657232075211407970155252089878389728968531848860007238899728831629574298858642578125 : Int) = (5789008286254721612110722207719543250577261299729778208586302506091944350144641778381648205140192 : Int) * 5074427460321612909390625 * 10061248390564946471860835206539554727566575383922785764422959430694580078125 := rfl
  have hBridge23 : ((q11EdgeS002G020082F00LogY ^ 2) * q11EdgeS002G020082F00LogH2) = N3.frac (5789008286254721612110722207719543250577261299729778208586302506091944350144641778381648205140192) (51055075118199396657232075211407970155252089878389728968531848860007238899728831629574298858642578125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (51055075118199396657232075211407970155252089878389728968531848860007238899728831629574298858642578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (153165225354598189971696225634223910465756269635169186905595546580021716699186494888722896575927734375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 51055075118199396657232075211407970155252089878389728968531848860007238899728831629574298858642578125 + (5789008286254721612110722207719543250577261299729778208586302506091944350144641778381648205140192 : Int) * 3) * (153165225354598189971696225634223910465756269635169186905595546580021716699186494888722896575927734375 : Int) = (51072442143058160822068407378031128785003821662288918303157607767525514732779265554909443803257998701 : Int) * 3 * 51055075118199396657232075211407970155252089878389728968531848860007238899728831629574298858642578125 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G020082F00LogY ^ 2) * q11EdgeS002G020082F00LogH2)) = N3.frac (51072442143058160822068407378031128785003821662288918303157607767525514732779265554909443803257998701) (153165225354598189971696225634223910465756269635169186905595546580021716699186494888722896575927734375) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (153165225354598189971696225634223910465756269635169186905595546580021716699186494888722896575927734375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (153165225354598189971696225634223910465756269635169186905595546580021716699186494888722896575927734375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (51072442143058160822068407378031128785003821662288918303157607767525514732779265554909443803257998701 : Int) * 153165225354598189971696225634223910465756269635169186905595546580021716699186494888722896575927734375 = (51072442143058160822068407378031128785003821662288918303157607767525514732779265554909443803257998701 : Int) * 153165225354598189971696225634223910465756269635169186905595546580021716699186494888722896575927734375 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G020082F00LogY ^ 2) * q11EdgeS002G020082F00LogH2)) = q11EdgeS002G020082F00LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G020082F00LogY ^ 2) 1 4 q11EdgeS002G020082F00LogH2 q11EdgeS002G020082F00LogH1 q11EdgeS002G020082F00LogH2_exact hBridge32
theorem q11EdgeS002G020082F00LogH0_exact : hsum (q11EdgeS002G020082F00LogY ^ 2) 0 6 = q11EdgeS002G020082F00LogH0 := by
  have hBridge1 : q11EdgeS002G020082F00LogY = N3.frac (53625731823) (2252648987375) := rfl
  have hInt2 : (2252648987375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2252648987375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5074427460321612909390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (53625731823 : Int) * (53625731823 : Int) * (5074427460321612909390625 : Int) = (2875719113552314903329 : Int) * 2252648987375 * 2252648987375 := rfl
  have hBridge6 : (q11EdgeS002G020082F00LogY * q11EdgeS002G020082F00LogY) = N3.frac (2875719113552314903329) (5074427460321612909390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G020082F00LogY ^ 2) = (q11EdgeS002G020082F00LogY * q11EdgeS002G020082F00LogY) := pow_two q11EdgeS002G020082F00LogY
  have hBridge8 : (q11EdgeS002G020082F00LogY ^ 2) = N3.frac (2875719113552314903329) (5074427460321612909390625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G020082F00LogH0 = N3.frac (259124231834589264435575555239568945128399595485156122458782143824796149739672781157948957313258293594737905824318535645936668) (259075275168573735400811665564577831934750654748160945855889214317827514120912185099368446785307732305561192333698272705078125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G020082F00LogH1 = N3.frac (51072442143058160822068407378031128785003821662288918303157607767525514732779265554909443803257998701) (153165225354598189971696225634223910465756269635169186905595546580021716699186494888722896575927734375) := rfl
  have hInt19 : (5074427460321612909390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (153165225354598189971696225634223910465756269635169186905595546580021716699186494888722896575927734375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (259075275168573735400811665564577831934750654748160945855889214317827514120912185099368446785307732305561192333698272705078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2875719113552314903329 : Int) * (51072442143058160822068407378031128785003821662288918303157607767525514732779265554909443803257998701 : Int) * (259075275168573735400811665564577831934750654748160945855889214317827514120912185099368446785307732305561192333698272705078125 : Int) = (48956666015529034763889674991113193648940736995176602892929506968635618760596058580510527950561289176713490620262940858543 : Int) * 5074427460321612909390625 * 153165225354598189971696225634223910465756269635169186905595546580021716699186494888722896575927734375 := rfl
  have hBridge23 : ((q11EdgeS002G020082F00LogY ^ 2) * q11EdgeS002G020082F00LogH1) = N3.frac (48956666015529034763889674991113193648940736995176602892929506968635618760596058580510527950561289176713490620262940858543) (259075275168573735400811665564577831934750654748160945855889214317827514120912185099368446785307732305561192333698272705078125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (259075275168573735400811665564577831934750654748160945855889214317827514120912185099368446785307732305561192333698272705078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (259075275168573735400811665564577831934750654748160945855889214317827514120912185099368446785307732305561192333698272705078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 259075275168573735400811665564577831934750654748160945855889214317827514120912185099368446785307732305561192333698272705078125 + (48956666015529034763889674991113193648940736995176602892929506968635618760596058580510527950561289176713490620262940858543 : Int) * 1) * (259075275168573735400811665564577831934750654748160945855889214317827514120912185099368446785307732305561192333698272705078125 : Int) = (259124231834589264435575555239568945128399595485156122458782143824796149739672781157948957313258293594737905824318535645936668 : Int) * 1 * 259075275168573735400811665564577831934750654748160945855889214317827514120912185099368446785307732305561192333698272705078125 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G020082F00LogY ^ 2) * q11EdgeS002G020082F00LogH1)) = N3.frac (259124231834589264435575555239568945128399595485156122458782143824796149739672781157948957313258293594737905824318535645936668) (259075275168573735400811665564577831934750654748160945855889214317827514120912185099368446785307732305561192333698272705078125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (259075275168573735400811665564577831934750654748160945855889214317827514120912185099368446785307732305561192333698272705078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (259075275168573735400811665564577831934750654748160945855889214317827514120912185099368446785307732305561192333698272705078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (259124231834589264435575555239568945128399595485156122458782143824796149739672781157948957313258293594737905824318535645936668 : Int) * 259075275168573735400811665564577831934750654748160945855889214317827514120912185099368446785307732305561192333698272705078125 = (259124231834589264435575555239568945128399595485156122458782143824796149739672781157948957313258293594737905824318535645936668 : Int) * 259075275168573735400811665564577831934750654748160945855889214317827514120912185099368446785307732305561192333698272705078125 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G020082F00LogY ^ 2) * q11EdgeS002G020082F00LogH1)) = q11EdgeS002G020082F00LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G020082F00LogY ^ 2) 0 5 q11EdgeS002G020082F00LogH1 q11EdgeS002G020082F00LogH0 q11EdgeS002G020082F00LogH1_exact hBridge32
theorem q11EdgeS002G020082F00LogP0_exact : (q11EdgeS002G020082F00LogY ^ 2) ^ (0 : Nat) = q11EdgeS002G020082F00LogP0 := by
  have hBridge1 : q11EdgeS002G020082F00LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G020082F00LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS002G020082F00LogP1_exact : (q11EdgeS002G020082F00LogY ^ 2) ^ (1 : Nat) = q11EdgeS002G020082F00LogP1 := by
  have hBridge1 : q11EdgeS002G020082F00LogP1 = N3.frac (2875719113552314903329) (5074427460321612909390625) := rfl
  have hBridge2 : q11EdgeS002G020082F00LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G020082F00LogY = N3.frac (53625731823) (2252648987375) := rfl
  have hInt4 : (2252648987375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2252648987375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5074427460321612909390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (53625731823 : Int) * (53625731823 : Int) * (5074427460321612909390625 : Int) = (2875719113552314903329 : Int) * 2252648987375 * 2252648987375 := rfl
  have hBridge8 : (q11EdgeS002G020082F00LogY * q11EdgeS002G020082F00LogY) = N3.frac (2875719113552314903329) (5074427460321612909390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G020082F00LogY ^ 2) = (q11EdgeS002G020082F00LogY * q11EdgeS002G020082F00LogY) := pow_two q11EdgeS002G020082F00LogY
  have hBridge10 : (q11EdgeS002G020082F00LogY ^ 2) = N3.frac (2875719113552314903329) (5074427460321612909390625) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5074427460321612909390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5074427460321612909390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (2875719113552314903329 : Int) * (5074427460321612909390625 : Int) = (2875719113552314903329 : Int) * 1 * 5074427460321612909390625 := rfl
  have hBridge15 : (q11EdgeS002G020082F00LogP0 * (q11EdgeS002G020082F00LogY ^ 2)) = N3.frac (2875719113552314903329) (5074427460321612909390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5074427460321612909390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5074427460321612909390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2875719113552314903329 : Int) * 5074427460321612909390625 = (2875719113552314903329 : Int) * 5074427460321612909390625 := rfl
  have hBridge19 : (q11EdgeS002G020082F00LogP0 * (q11EdgeS002G020082F00LogY ^ 2)) = q11EdgeS002G020082F00LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G020082F00LogY ^ 2) 0 q11EdgeS002G020082F00LogP0 q11EdgeS002G020082F00LogP1 q11EdgeS002G020082F00LogP0_exact hBridge19
theorem q11EdgeS002G020082F00LogP2_exact : (q11EdgeS002G020082F00LogY ^ 2) ^ (2 : Nat) = q11EdgeS002G020082F00LogP2 := by
  have hBridge1 : q11EdgeS002G020082F00LogP2 = N3.frac (8269760420050111817100957006793322615282241) (25749814050066054357907993596611702366308837890625) := rfl
  have hBridge2 : q11EdgeS002G020082F00LogP1 = N3.frac (2875719113552314903329) (5074427460321612909390625) := rfl
  have hBridge3 : q11EdgeS002G020082F00LogY = N3.frac (53625731823) (2252648987375) := rfl
  have hInt4 : (2252648987375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2252648987375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5074427460321612909390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (53625731823 : Int) * (53625731823 : Int) * (5074427460321612909390625 : Int) = (2875719113552314903329 : Int) * 2252648987375 * 2252648987375 := rfl
  have hBridge8 : (q11EdgeS002G020082F00LogY * q11EdgeS002G020082F00LogY) = N3.frac (2875719113552314903329) (5074427460321612909390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G020082F00LogY ^ 2) = (q11EdgeS002G020082F00LogY * q11EdgeS002G020082F00LogY) := pow_two q11EdgeS002G020082F00LogY
  have hBridge10 : (q11EdgeS002G020082F00LogY ^ 2) = N3.frac (2875719113552314903329) (5074427460321612909390625) := hBridge9.trans hBridge8
  have hInt11 : (5074427460321612909390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5074427460321612909390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (25749814050066054357907993596611702366308837890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2875719113552314903329 : Int) * (2875719113552314903329 : Int) * (25749814050066054357907993596611702366308837890625 : Int) = (8269760420050111817100957006793322615282241 : Int) * 5074427460321612909390625 * 5074427460321612909390625 := rfl
  have hBridge15 : (q11EdgeS002G020082F00LogP1 * (q11EdgeS002G020082F00LogY ^ 2)) = N3.frac (8269760420050111817100957006793322615282241) (25749814050066054357907993596611702366308837890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (25749814050066054357907993596611702366308837890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (25749814050066054357907993596611702366308837890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8269760420050111817100957006793322615282241 : Int) * 25749814050066054357907993596611702366308837890625 = (8269760420050111817100957006793322615282241 : Int) * 25749814050066054357907993596611702366308837890625 := rfl
  have hBridge19 : (q11EdgeS002G020082F00LogP1 * (q11EdgeS002G020082F00LogY ^ 2)) = q11EdgeS002G020082F00LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G020082F00LogY ^ 2) 1 q11EdgeS002G020082F00LogP1 q11EdgeS002G020082F00LogP2 q11EdgeS002G020082F00LogP1_exact hBridge19
theorem q11EdgeS002G020082F00LogP3_exact : (q11EdgeS002G020082F00LogY ^ 2) ^ (3 : Nat) = q11EdgeS002G020082F00LogP3 := by
  have hBridge1 : q11EdgeS002G020082F00LogP3 = N3.frac (23781508104436526897178350256624584283782725509714553395965480289) (130665563513830473660530327357656554903462017973023191745752719879150390625) := rfl
  have hBridge2 : q11EdgeS002G020082F00LogP2 = N3.frac (8269760420050111817100957006793322615282241) (25749814050066054357907993596611702366308837890625) := rfl
  have hBridge3 : q11EdgeS002G020082F00LogY = N3.frac (53625731823) (2252648987375) := rfl
  have hInt4 : (2252648987375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2252648987375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5074427460321612909390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (53625731823 : Int) * (53625731823 : Int) * (5074427460321612909390625 : Int) = (2875719113552314903329 : Int) * 2252648987375 * 2252648987375 := rfl
  have hBridge8 : (q11EdgeS002G020082F00LogY * q11EdgeS002G020082F00LogY) = N3.frac (2875719113552314903329) (5074427460321612909390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G020082F00LogY ^ 2) = (q11EdgeS002G020082F00LogY * q11EdgeS002G020082F00LogY) := pow_two q11EdgeS002G020082F00LogY
  have hBridge10 : (q11EdgeS002G020082F00LogY ^ 2) = N3.frac (2875719113552314903329) (5074427460321612909390625) := hBridge9.trans hBridge8
  have hInt11 : (25749814050066054357907993596611702366308837890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5074427460321612909390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (130665563513830473660530327357656554903462017973023191745752719879150390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (8269760420050111817100957006793322615282241 : Int) * (2875719113552314903329 : Int) * (130665563513830473660530327357656554903462017973023191745752719879150390625 : Int) = (23781508104436526897178350256624584283782725509714553395965480289 : Int) * 25749814050066054357907993596611702366308837890625 * 5074427460321612909390625 := rfl
  have hBridge15 : (q11EdgeS002G020082F00LogP2 * (q11EdgeS002G020082F00LogY ^ 2)) = N3.frac (23781508104436526897178350256624584283782725509714553395965480289) (130665563513830473660530327357656554903462017973023191745752719879150390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (130665563513830473660530327357656554903462017973023191745752719879150390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (130665563513830473660530327357656554903462017973023191745752719879150390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (23781508104436526897178350256624584283782725509714553395965480289 : Int) * 130665563513830473660530327357656554903462017973023191745752719879150390625 = (23781508104436526897178350256624584283782725509714553395965480289 : Int) * 130665563513830473660530327357656554903462017973023191745752719879150390625 := rfl
  have hBridge19 : (q11EdgeS002G020082F00LogP2 * (q11EdgeS002G020082F00LogY ^ 2)) = q11EdgeS002G020082F00LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G020082F00LogY ^ 2) 2 q11EdgeS002G020082F00LogP2 q11EdgeS002G020082F00LogP3 q11EdgeS002G020082F00LogP2_exact hBridge19
theorem q11EdgeS002G020082F00LogP4_exact : (q11EdgeS002G020082F00LogY ^ 2) ^ (4 : Nat) = q11EdgeS002G020082F00LogP4 := by
  have hBridge1 : q11EdgeS002G020082F00LogP4 = N3.frac (68388937405027401843274057992015340735412709298061077117375124564579146561440089982081) (663052923612979177366650327420882729288988180238827648941972063116977128567906904280185699462890625) := rfl
  have hBridge2 : q11EdgeS002G020082F00LogP3 = N3.frac (23781508104436526897178350256624584283782725509714553395965480289) (130665563513830473660530327357656554903462017973023191745752719879150390625) := rfl
  have hBridge3 : q11EdgeS002G020082F00LogY = N3.frac (53625731823) (2252648987375) := rfl
  have hInt4 : (2252648987375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2252648987375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5074427460321612909390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (53625731823 : Int) * (53625731823 : Int) * (5074427460321612909390625 : Int) = (2875719113552314903329 : Int) * 2252648987375 * 2252648987375 := rfl
  have hBridge8 : (q11EdgeS002G020082F00LogY * q11EdgeS002G020082F00LogY) = N3.frac (2875719113552314903329) (5074427460321612909390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G020082F00LogY ^ 2) = (q11EdgeS002G020082F00LogY * q11EdgeS002G020082F00LogY) := pow_two q11EdgeS002G020082F00LogY
  have hBridge10 : (q11EdgeS002G020082F00LogY ^ 2) = N3.frac (2875719113552314903329) (5074427460321612909390625) := hBridge9.trans hBridge8
  have hInt11 : (130665563513830473660530327357656554903462017973023191745752719879150390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5074427460321612909390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (663052923612979177366650327420882729288988180238827648941972063116977128567906904280185699462890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (23781508104436526897178350256624584283782725509714553395965480289 : Int) * (2875719113552314903329 : Int) * (663052923612979177366650327420882729288988180238827648941972063116977128567906904280185699462890625 : Int) = (68388937405027401843274057992015340735412709298061077117375124564579146561440089982081 : Int) * 130665563513830473660530327357656554903462017973023191745752719879150390625 * 5074427460321612909390625 := rfl
  have hBridge15 : (q11EdgeS002G020082F00LogP3 * (q11EdgeS002G020082F00LogY ^ 2)) = N3.frac (68388937405027401843274057992015340735412709298061077117375124564579146561440089982081) (663052923612979177366650327420882729288988180238827648941972063116977128567906904280185699462890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (663052923612979177366650327420882729288988180238827648941972063116977128567906904280185699462890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (663052923612979177366650327420882729288988180238827648941972063116977128567906904280185699462890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (68388937405027401843274057992015340735412709298061077117375124564579146561440089982081 : Int) * 663052923612979177366650327420882729288988180238827648941972063116977128567906904280185699462890625 = (68388937405027401843274057992015340735412709298061077117375124564579146561440089982081 : Int) * 663052923612979177366650327420882729288988180238827648941972063116977128567906904280185699462890625 := rfl
  have hBridge19 : (q11EdgeS002G020082F00LogP3 * (q11EdgeS002G020082F00LogY ^ 2)) = q11EdgeS002G020082F00LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G020082F00LogY ^ 2) 3 q11EdgeS002G020082F00LogP3 q11EdgeS002G020082F00LogP4 q11EdgeS002G020082F00LogP3_exact hBridge19
theorem q11EdgeS002G020082F00LogP5_exact : (q11EdgeS002G020082F00LogY ^ 2) ^ (5 : Nat) = q11EdgeS002G020082F00LogP5 := by
  have hBridge1 : q11EdgeS002G020082F00LogP5 = N3.frac (196667374451170151121065380632372864490747296843711519610679173356336710478076360116561265271631128857247649) (3364613963228230329880670981358153661490268243482609686440119666465292391180677728563226581627373146825470030307769775390625) := rfl
  have hBridge2 : q11EdgeS002G020082F00LogP4 = N3.frac (68388937405027401843274057992015340735412709298061077117375124564579146561440089982081) (663052923612979177366650327420882729288988180238827648941972063116977128567906904280185699462890625) := rfl
  have hBridge3 : q11EdgeS002G020082F00LogY = N3.frac (53625731823) (2252648987375) := rfl
  have hInt4 : (2252648987375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2252648987375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5074427460321612909390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (53625731823 : Int) * (53625731823 : Int) * (5074427460321612909390625 : Int) = (2875719113552314903329 : Int) * 2252648987375 * 2252648987375 := rfl
  have hBridge8 : (q11EdgeS002G020082F00LogY * q11EdgeS002G020082F00LogY) = N3.frac (2875719113552314903329) (5074427460321612909390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G020082F00LogY ^ 2) = (q11EdgeS002G020082F00LogY * q11EdgeS002G020082F00LogY) := pow_two q11EdgeS002G020082F00LogY
  have hBridge10 : (q11EdgeS002G020082F00LogY ^ 2) = N3.frac (2875719113552314903329) (5074427460321612909390625) := hBridge9.trans hBridge8
  have hInt11 : (663052923612979177366650327420882729288988180238827648941972063116977128567906904280185699462890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5074427460321612909390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3364613963228230329880670981358153661490268243482609686440119666465292391180677728563226581627373146825470030307769775390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (68388937405027401843274057992015340735412709298061077117375124564579146561440089982081 : Int) * (2875719113552314903329 : Int) * (3364613963228230329880670981358153661490268243482609686440119666465292391180677728563226581627373146825470030307769775390625 : Int) = (196667374451170151121065380632372864490747296843711519610679173356336710478076360116561265271631128857247649 : Int) * 663052923612979177366650327420882729288988180238827648941972063116977128567906904280185699462890625 * 5074427460321612909390625 := rfl
  have hBridge15 : (q11EdgeS002G020082F00LogP4 * (q11EdgeS002G020082F00LogY ^ 2)) = N3.frac (196667374451170151121065380632372864490747296843711519610679173356336710478076360116561265271631128857247649) (3364613963228230329880670981358153661490268243482609686440119666465292391180677728563226581627373146825470030307769775390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3364613963228230329880670981358153661490268243482609686440119666465292391180677728563226581627373146825470030307769775390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3364613963228230329880670981358153661490268243482609686440119666465292391180677728563226581627373146825470030307769775390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (196667374451170151121065380632372864490747296843711519610679173356336710478076360116561265271631128857247649 : Int) * 3364613963228230329880670981358153661490268243482609686440119666465292391180677728563226581627373146825470030307769775390625 = (196667374451170151121065380632372864490747296843711519610679173356336710478076360116561265271631128857247649 : Int) * 3364613963228230329880670981358153661490268243482609686440119666465292391180677728563226581627373146825470030307769775390625 := rfl
  have hBridge19 : (q11EdgeS002G020082F00LogP4 * (q11EdgeS002G020082F00LogY ^ 2)) = q11EdgeS002G020082F00LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G020082F00LogY ^ 2) 4 q11EdgeS002G020082F00LogP4 q11EdgeS002G020082F00LogP5 q11EdgeS002G020082F00LogP4_exact hBridge19
theorem q11EdgeS002G020082F00LogP6_exact : (q11EdgeS002G020082F00LogY ^ 2) ^ (6 : Nat) = q11EdgeS002G020082F00LogP6 := by
  have hBridge1 : q11EdgeS002G020082F00LogP6 = N3.frac (565560127721380210701912378454496219638058620725635700873907012507193793333690298977938744588751500340959784664553214498447523521) (17073489488386865518841487867729942724561879369528035844330131305975499995741977065407851861191557712981092764427995366818518959917128086090087890625) := rfl
  have hBridge2 : q11EdgeS002G020082F00LogP5 = N3.frac (196667374451170151121065380632372864490747296843711519610679173356336710478076360116561265271631128857247649) (3364613963228230329880670981358153661490268243482609686440119666465292391180677728563226581627373146825470030307769775390625) := rfl
  have hBridge3 : q11EdgeS002G020082F00LogY = N3.frac (53625731823) (2252648987375) := rfl
  have hInt4 : (2252648987375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2252648987375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5074427460321612909390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (53625731823 : Int) * (53625731823 : Int) * (5074427460321612909390625 : Int) = (2875719113552314903329 : Int) * 2252648987375 * 2252648987375 := rfl
  have hBridge8 : (q11EdgeS002G020082F00LogY * q11EdgeS002G020082F00LogY) = N3.frac (2875719113552314903329) (5074427460321612909390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G020082F00LogY ^ 2) = (q11EdgeS002G020082F00LogY * q11EdgeS002G020082F00LogY) := pow_two q11EdgeS002G020082F00LogY
  have hBridge10 : (q11EdgeS002G020082F00LogY ^ 2) = N3.frac (2875719113552314903329) (5074427460321612909390625) := hBridge9.trans hBridge8
  have hInt11 : (3364613963228230329880670981358153661490268243482609686440119666465292391180677728563226581627373146825470030307769775390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5074427460321612909390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (17073489488386865518841487867729942724561879369528035844330131305975499995741977065407851861191557712981092764427995366818518959917128086090087890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (196667374451170151121065380632372864490747296843711519610679173356336710478076360116561265271631128857247649 : Int) * (2875719113552314903329 : Int) * (17073489488386865518841487867729942724561879369528035844330131305975499995741977065407851861191557712981092764427995366818518959917128086090087890625 : Int) = (565560127721380210701912378454496219638058620725635700873907012507193793333690298977938744588751500340959784664553214498447523521 : Int) * 3364613963228230329880670981358153661490268243482609686440119666465292391180677728563226581627373146825470030307769775390625 * 5074427460321612909390625 := rfl
  have hBridge15 : (q11EdgeS002G020082F00LogP5 * (q11EdgeS002G020082F00LogY ^ 2)) = N3.frac (565560127721380210701912378454496219638058620725635700873907012507193793333690298977938744588751500340959784664553214498447523521) (17073489488386865518841487867729942724561879369528035844330131305975499995741977065407851861191557712981092764427995366818518959917128086090087890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (17073489488386865518841487867729942724561879369528035844330131305975499995741977065407851861191557712981092764427995366818518959917128086090087890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (17073489488386865518841487867729942724561879369528035844330131305975499995741977065407851861191557712981092764427995366818518959917128086090087890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (565560127721380210701912378454496219638058620725635700873907012507193793333690298977938744588751500340959784664553214498447523521 : Int) * 17073489488386865518841487867729942724561879369528035844330131305975499995741977065407851861191557712981092764427995366818518959917128086090087890625 = (565560127721380210701912378454496219638058620725635700873907012507193793333690298977938744588751500340959784664553214498447523521 : Int) * 17073489488386865518841487867729942724561879369528035844330131305975499995741977065407851861191557712981092764427995366818518959917128086090087890625 := rfl
  have hBridge19 : (q11EdgeS002G020082F00LogP5 * (q11EdgeS002G020082F00LogY ^ 2)) = q11EdgeS002G020082F00LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G020082F00LogY ^ 2) 5 q11EdgeS002G020082F00LogP5 q11EdgeS002G020082F00LogP6 q11EdgeS002G020082F00LogP5_exact hBridge19
def q11EdgeS002G020082F00LogPositive : QI := ⟨((2338729184023 : Rat) / 1099511627776), ((2338729184025 : Rat) / 1099511627776)⟩
theorem q11EdgeS002G020082F00LogPositive_exact : logPos q11EdgeS002G020082F00LogArgument q11EdgeS002G020082F00LogK = q11EdgeS002G020082F00LogPositive := by
  refine q11LogPos082_exact q11EdgeS002G020082F00LogArgument q11EdgeS002G020082F00LogK q11EdgeS002G020082F00LogDown q11EdgeS002G020082F00LogUp q11EdgeS002G020082F00LogY q11EdgeS002G020082F00LogH0 q11EdgeS002G020082F00LogP6 q11EdgeS002G020082F00LogPositive
    q11EdgeS002G020082F00LogDown_exact q11EdgeS002G020082F00LogUp_exact q11EdgeS002G020082F00LogY_exact q11EdgeS002G020082F00LogH0_exact q11EdgeS002G020082F00LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G020082F00LogDown = N3.frac (1153137359599) (1099511627776) := rfl
  have hBridge5 : q11EdgeS002G020082F00LogUp = N3.frac (72071084975) (68719476736) := rfl
  have hBridge6 : q11EdgeS002G020082F00LogY = N3.frac (53625731823) (2252648987375) := rfl
  have hBridge7 : q11EdgeS002G020082F00LogH0 = N3.frac (259124231834589264435575555239568945128399595485156122458782143824796149739672781157948957313258293594737905824318535645936668) (259075275168573735400811665564577831934750654748160945855889214317827514120912185099368446785307732305561192333698272705078125) := rfl
  have hBridge8 : q11EdgeS002G020082F00LogP6 = N3.frac (565560127721380210701912378454496219638058620725635700873907012507193793333690298977938744588751500340959784664553214498447523521) (17073489488386865518841487867729942724561879369528035844330131305975499995741977065407851861191557712981092764427995366818518959917128086090087890625) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1153137359599 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1153137359598 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS002G020082F00LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (2252648987375 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2252648987374 rfl
  have hInt15 : (0 : Int) * 2252648987375 ≤ (53625731823 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 53625731823 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS002G020082F00LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2252648987375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (259075275168573735400811665564577831934750654748160945855889214317827514120912185099368446785307732305561192333698272705078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (583605656262387107473659588187133410777188999491562990325791041313238501094386347075390895402950037205879993991603027097880840301513671875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (53625731823 : Int) * (259124231834589264435575555239568945128399595485156122458782143824796149739672781157948957313258293594737905824318535645936668 : Int) * (583605656262387107473659588187133410777188999491562990325791041313238501094386347075390895402950037205879993991603027097880840301513671875 : Int) = (13895726565202563189977006185931446769574559008668663800261198615929533823582643826148738189603263854642013581707535544277065837810185764 : Int) * 2252648987375 * 259075275168573735400811665564577831934750654748160945855889214317827514120912185099368446785307732305561192333698272705078125 := rfl
  have hBridge21 : (q11EdgeS002G020082F00LogY * q11EdgeS002G020082F00LogH0) = N3.frac (13895726565202563189977006185931446769574559008668663800261198615929533823582643826148738189603263854642013581707535544277065837810185764) (583605656262387107473659588187133410777188999491562990325791041313238501094386347075390895402950037205879993991603027097880840301513671875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (583605656262387107473659588187133410777188999491562990325791041313238501094386347075390895402950037205879993991603027097880840301513671875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (583605656262387107473659588187133410777188999491562990325791041313238501094386347075390895402950037205879993991603027097880840301513671875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (13895726565202563189977006185931446769574559008668663800261198615929533823582643826148738189603263854642013581707535544277065837810185764 : Int) * (583605656262387107473659588187133410777188999491562990325791041313238501094386347075390895402950037205879993991603027097880840301513671875 : Int) = (27791453130405126379954012371862893539149118017337327600522397231859067647165287652297476379206527709284027163415071088554131675620371528 : Int) * 1 * 583605656262387107473659588187133410777188999491562990325791041313238501094386347075390895402950037205879993991603027097880840301513671875 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS002G020082F00LogY * q11EdgeS002G020082F00LogH0)) = N3.frac (27791453130405126379954012371862893539149118017337327600522397231859067647165287652297476379206527709284027163415071088554131675620371528) (583605656262387107473659588187133410777188999491562990325791041313238501094386347075390895402950037205879993991603027097880840301513671875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2252648987375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (17073489488386865518841487867729942724561879369528035844330131305975499995741977065407851861191557712981092764427995366818518959917128086090087890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (38460578806972379433268581628380203418451066102294233376402973421606496351967481448171471636487171543045729508309663184164928410454556797049008309841156005859375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (53625731823 : Int) * (565560127721380210701912378454496219638058620725635700873907012507193793333690298977938744588751500340959784664553214498447523521 : Int) * (38460578806972379433268581628380203418451066102294233376402973421606496351967481448171471636487171543045729508309663184164928410454556797049008309841156005859375 : Int) = (30328575738968363242519987800244897482877837719386209756258784190949881219602561123927634110637680379673202474849158694806342346175630708783 : Int) * 2252648987375 * 17073489488386865518841487867729942724561879369528035844330131305975499995741977065407851861191557712981092764427995366818518959917128086090087890625 := rfl
  have hBridge31 : (q11EdgeS002G020082F00LogY * q11EdgeS002G020082F00LogP6) = N3.frac (30328575738968363242519987800244897482877837719386209756258784190949881219602561123927634110637680379673202474849158694806342346175630708783) (38460578806972379433268581628380203418451066102294233376402973421606496351967481448171471636487171543045729508309663184164928410454556797049008309841156005859375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2252648987375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2252648987375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (5074427460321612909390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (53625731823 : Int) * (53625731823 : Int) * (5074427460321612909390625 : Int) = (2875719113552314903329 : Int) * 2252648987375 * 2252648987375 := rfl
  have hBridge36 : (q11EdgeS002G020082F00LogY * q11EdgeS002G020082F00LogY) = N3.frac (2875719113552314903329) (5074427460321612909390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS002G020082F00LogY ^ 2) = (q11EdgeS002G020082F00LogY * q11EdgeS002G020082F00LogY) := pow_two q11EdgeS002G020082F00LogY
  have hBridge38 : (q11EdgeS002G020082F00LogY ^ 2) = N3.frac (2875719113552314903329) (5074427460321612909390625) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (5074427460321612909390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (5074427460321612909390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 5074427460321612909390625 - (2875719113552314903329 : Int) * 1) * (5074427460321612909390625 : Int) = (5071551741208060594487296 : Int) * 1 * 5074427460321612909390625 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS002G020082F00LogY ^ 2)) = N3.frac (5071551741208060594487296) (5074427460321612909390625) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (38460578806972379433268581628380203418451066102294233376402973421606496351967481448171471636487171543045729508309663184164928410454556797049008309841156005859375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (5074427460321612909390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (38438782885667301656001210122399313304179426191509996179486923340599982637438611658519123323424236877813958374348536423792384512000000000000000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (5071551741208060594487296 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (30328575738968363242519987800244897482877837719386209756258784190949881219602561123927634110637680379673202474849158694806342346175630708783 : Int) * 5074427460321612909390625 * (38438782885667301656001210122399313304179426191509996179486923340599982637438611658519123323424236877813958374348536423792384512000000000000000000000000000000000 : Int) = (30328575738968363242519987800244897482877837719386209756258784190949881219602561123927634110637680379673202474849158694806342346175630708783 : Int) * 38460578806972379433268581628380203418451066102294233376402973421606496351967481448171471636487171543045729508309663184164928410454556797049008309841156005859375 * (5071551741208060594487296 : Int) := rfl
  have hBridge49 : ((q11EdgeS002G020082F00LogY * q11EdgeS002G020082F00LogP6) / ((1 : Rat) - (q11EdgeS002G020082F00LogY ^ 2))) = N3.frac (30328575738968363242519987800244897482877837719386209756258784190949881219602561123927634110637680379673202474849158694806342346175630708783) (38438782885667301656001210122399313304179426191509996179486923340599982637438611658519123323424236877813958374348536423792384512000000000000000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (38438782885667301656001210122399313304179426191509996179486923340599982637438611658519123323424236877813958374348536423792384512000000000000000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (19219391442833650828000605061199656652089713095754998089743461670299991318719305829259561661712118438906979187174268211896192256000000000000000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (30328575738968363242519987800244897482877837719386209756258784190949881219602561123927634110637680379673202474849158694806342346175630708783 : Int) * (19219391442833650828000605061199656652089713095754998089743461670299991318719305829259561661712118438906979187174268211896192256000000000000000000000000000000000 : Int) = (30328575738968363242519987800244897482877837719386209756258784190949881219602561123927634110637680379673202474849158694806342346175630708783 : Int) * 1 * 38438782885667301656001210122399313304179426191509996179486923340599982637438611658519123323424236877813958374348536423792384512000000000000000000000000000000000 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS002G020082F00LogY * q11EdgeS002G020082F00LogP6) / ((1 : Rat) - (q11EdgeS002G020082F00LogY ^ 2)))) = N3.frac (30328575738968363242519987800244897482877837719386209756258784190949881219602561123927634110637680379673202474849158694806342346175630708783) (19219391442833650828000605061199656652089713095754998089743461670299991318719305829259561661712118438906979187174268211896192256000000000000000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge60 : (q11EdgeS002G020082F00LogK : Rat) = (3 : Rat) := by simp only [q11EdgeS002G020082F00LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS002G020082F00LogK : Rat) = N3.frac (3) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (3 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS002G020082F00LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((72071084975 : Int) * 1099511627776 - (1153137359599 : Int) * 68719476736) * (1099511627776 : Int) = (1 : Int) * 68719476736 * 1099511627776 := rfl
  have hBridge70 : (q11EdgeS002G020082F00LogUp - q11EdgeS002G020082F00LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1153137359599 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1153137359599 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 1099511627776 * (1153137359599 : Int) = (1 : Int) * 1099511627776 * (1153137359599 : Int) := rfl
  have hBridge76 : ((q11EdgeS002G020082F00LogUp - q11EdgeS002G020082F00LogDown) / q11EdgeS002G020082F00LogDown) = N3.frac (1) (1153137359599) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (583605656262387107473659588187133410777188999491562990325791041313238501094386347075390895402950037205879993991603027097880840301513671875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (19219391442833650828000605061199656652089713095754998089743461670299991318719305829259561661712118438906979187174268211896192256000000000000000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (1479893141098191113756046589712373562210907908373134852910246548613099331541386548852986247951833119795837397412418652316006803712000000000000000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((27791453130405126379954012371862893539149118017337327600522397231859067647165287652297476379206527709284027163415071088554131675620371528 : Int) * 19219391442833650828000605061199656652089713095754998089743461670299991318719305829259561661712118438906979187174268211896192256000000000000000000000000000000000 - (30328575738968363242519987800244897482877837719386209756258784190949881219602561123927634110637680379673202474849158694806342346175630708783 : Int) * 583605656262387107473659588187133410777188999491562990325791041313238501094386347075390895402950037205879993991603027097880840301513671875) * (1479893141098191113756046589712373562210907908373134852910246548613099331541386548852986247951833119795837397412418652316006803712000000000000000000000000000000000 : Int) = (70472896257104162491444056140273933586820247973638653041835022237128326979471375481410087833181690900735962312311855319640671275484640878823458747154212533477853 : Int) * 583605656262387107473659588187133410777188999491562990325791041313238501094386347075390895402950037205879993991603027097880840301513671875 * 19219391442833650828000605061199656652089713095754998089743461670299991318719305829259561661712118438906979187174268211896192256000000000000000000000000000000000 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS002G020082F00LogY * q11EdgeS002G020082F00LogH0)) - ((2 : Rat) * ((q11EdgeS002G020082F00LogY * q11EdgeS002G020082F00LogP6) / ((1 : Rat) - (q11EdgeS002G020082F00LogY ^ 2))))) = N3.frac (70472896257104162491444056140273933586820247973638653041835022237128326979471375481410087833181690900735962312311855319640671275484640878823458747154212533477853) (1479893141098191113756046589712373562210907908373134852910246548613099331541386548852986247951833119795837397412418652316006803712000000000000000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (3 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (2079441541679835928251 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS002G020082F00LogK : Rat) * L2.lo) = N3.frac (2079441541679835928251) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (1479893141098191113756046589712373562210907908373134852910246548613099331541386548852986247951833119795837397412418652316006803712000000000000000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1479893141098191113756046589712373562210907908373134852910246548613099331541386548852986247951833119795837397412418652316006803712000000000000000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((70472896257104162491444056140273933586820247973638653041835022237128326979471375481410087833181690900735962312311855319640671275484640878823458747154212533477853 : Int) * 1000000000000000000000 + (2079441541679835928251 : Int) * 1479893141098191113756046589712373562210907908373134852910246548613099331541386548852986247951833119795837397412418652316006803712000000000000000000000000000000000) * (1479893141098191113756046589712373562210907908373134852910246548613099331541386548852986247951833119795837397412418652316006803712000000000000000000000000000000000 : Int) = (3147824171103741651683600748076908229039444383736281068304653427974120824911617506621441720789024912513501801906469510904512698125129357458002531214866212533477853 : Int) * 1479893141098191113756046589712373562210907908373134852910246548613099331541386548852986247951833119795837397412418652316006803712000000000000000000000000000000000 * 1000000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS002G020082F00LogY * q11EdgeS002G020082F00LogH0)) - ((2 : Rat) * ((q11EdgeS002G020082F00LogY * q11EdgeS002G020082F00LogP6) / ((1 : Rat) - (q11EdgeS002G020082F00LogY ^ 2))))) + ((q11EdgeS002G020082F00LogK : Rat) * L2.lo)) = N3.frac (3147824171103741651683600748076908229039444383736281068304653427974120824911617506621441720789024912513501801906469510904512698125129357458002531214866212533477853) (1479893141098191113756046589712373562210907908373134852910246548613099331541386548852986247951833119795837397412418652316006803712000000000000000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (583605656262387107473659588187133410777188999491562990325791041313238501094386347075390895402950037205879993991603027097880840301513671875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (19219391442833650828000605061199656652089713095754998089743461670299991318719305829259561661712118438906979187174268211896192256000000000000000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (295978628219638222751209317942474712442181581674626970582049309722619866308277309770597249590366623959167479482483730463201360742400000000000000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((27791453130405126379954012371862893539149118017337327600522397231859067647165287652297476379206527709284027163415071088554131675620371528 : Int) * 19219391442833650828000605061199656652089713095754998089743461670299991318719305829259561661712118438906979187174268211896192256000000000000000000000000000000000 + (30328575738968363242519987800244897482877837719386209756258784190949881219602561123927634110637680379673202474849158694806342346175630708783 : Int) * 583605656262387107473659588187133410777188999491562990325791041313238501094386347075390895402950037205879993991603027097880840301513671875) * (295978628219638222751209317942474712442181581674626970582049309722619866308277309770597249590366623959167479482483730463201360742400000000000000000000000000000000 : Int) = (14094579251420832499222931360815012305233665218975273450839641849182760656387045649363273908200097062764163593070011619622068891322282263564727093693051932526087 : Int) * 583605656262387107473659588187133410777188999491562990325791041313238501094386347075390895402950037205879993991603027097880840301513671875 * 19219391442833650828000605061199656652089713095754998089743461670299991318719305829259561661712118438906979187174268211896192256000000000000000000000000000000000 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS002G020082F00LogY * q11EdgeS002G020082F00LogH0)) + ((2 : Rat) * ((q11EdgeS002G020082F00LogY * q11EdgeS002G020082F00LogP6) / ((1 : Rat) - (q11EdgeS002G020082F00LogY ^ 2))))) = N3.frac (14094579251420832499222931360815012305233665218975273450839641849182760656387045649363273908200097062764163593070011619622068891322282263564727093693051932526087) (295978628219638222751209317942474712442181581674626970582049309722619866308277309770597249590366623959167479482483730463201360742400000000000000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (295978628219638222751209317942474712442181581674626970582049309722619866308277309770597249590366623959167479482483730463201360742400000000000000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1153137359599 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (295978628219638222751209317942474712442181581674626970582049309722619866308277309770597249590366623959167479482483730463201360742400000000000000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((14094579251420832499222931360815012305233665218975273450839641849182760656387045649363273908200097062764163593070011619622068891322282263564727093693051932526087 : Int) * 1153137359599 + (1 : Int) * 295978628219638222751209317942474712442181581674626970582049309722619866308277309770597249590366623959167479482483730463201360742400000000000000000000000000000000) * (295978628219638222751209317942474712442181581674626970582049309722619866308277309770597249590366623959167479482483730463201360742400000000000000000000000000000000 : Int) = (14094579251677504981261466551495732188774203169928434226071869553131380115742708420977835144155574478922558693406266369634957108922282263564727093693051932526087 : Int) * 295978628219638222751209317942474712442181581674626970582049309722619866308277309770597249590366623959167479482483730463201360742400000000000000000000000000000000 * 1153137359599 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS002G020082F00LogY * q11EdgeS002G020082F00LogH0)) + ((2 : Rat) * ((q11EdgeS002G020082F00LogY * q11EdgeS002G020082F00LogP6) / ((1 : Rat) - (q11EdgeS002G020082F00LogY ^ 2))))) + ((q11EdgeS002G020082F00LogUp - q11EdgeS002G020082F00LogDown) / q11EdgeS002G020082F00LogDown)) = N3.frac (14094579251677504981261466551495732188774203169928434226071869553131380115742708420977835144155574478922558693406266369634957108922282263564727093693051932526087) (295978628219638222751209317942474712442181581674626970582049309722619866308277309770597249590366623959167479482483730463201360742400000000000000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (3 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (1039720770839917964127 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS002G020082F00LogK : Rat) * L2.hi) = N3.frac (1039720770839917964127) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (295978628219638222751209317942474712442181581674626970582049309722619866308277309770597249590366623959167479482483730463201360742400000000000000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (295978628219638222751209317942474712442181581674626970582049309722619866308277309770597249590366623959167479482483730463201360742400000000000000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((14094579251677504981261466551495732188774203169928434226071869553131380115742708420977835144155574478922558693406266369634957108922282263564727093693051932526087 : Int) * 500000000000000000000 + (1039720770839917964127 : Int) * 295978628219638222751209317942474712442181581674626970582049309722619866308277309770597249590366623959167479482483730463201360742400000000000000000000000000000000) * (295978628219638222751209317942474712442181581674626970582049309722619866308277309770597249590366623959167479482483730463201360742400000000000000000000000000000000 : Int) = (629564834221005002820580740823481505947552658276284341415962095445553760613918082578152021334249050730787518361008897358486864917298676770790145669462651932526087 : Int) * 295978628219638222751209317942474712442181581674626970582049309722619866308277309770597249590366623959167479482483730463201360742400000000000000000000000000000000 * 500000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS002G020082F00LogY * q11EdgeS002G020082F00LogH0)) + ((2 : Rat) * ((q11EdgeS002G020082F00LogY * q11EdgeS002G020082F00LogP6) / ((1 : Rat) - (q11EdgeS002G020082F00LogY ^ 2))))) + ((q11EdgeS002G020082F00LogUp - q11EdgeS002G020082F00LogDown) / q11EdgeS002G020082F00LogDown)) + ((q11EdgeS002G020082F00LogK : Rat) * L2.hi)) = N3.frac (629564834221005002820580740823481505947552658276284341415962095445553760613918082578152021334249050730787518361008897358486864917298676770790145669462651932526087) (295978628219638222751209317942474712442181581674626970582049309722619866308277309770597249590366623959167479482483730463201360742400000000000000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (1479893141098191113756046589712373562210907908373134852910246548613099331541386548852986247951833119795837397412418652316006803712000000000000000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (2338729184023 : Int) * 1479893141098191113756046589712373562210907908373134852910246548613099331541386548852986247951833119795837397412418652316006803712000000000000000000000000000000000 ≤ (3147824171103741651683600748076908229039444383736281068304653427974120824911617506621441720789024912513501801906469510904512698125129357458002531214866212533477853 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1106016410818258002541381132454446893000254158978693773698160216238745785467290389428253366351152989757545702055407632540595655837328653585800152748207046475644928 rfl
  have hInt114 : (3147824171103741651683600748076908229039444383736281068304653427974120824911617506621441720789024912513501801906469510904512698125129357458002531214866212533477853 : Int) * 1099511627776 < ((2338729184023 : Int)+1) * 1479893141098191113756046589712373562210907908373134852910246548613099331541386548852986247951833119795837397412418652316006803712000000000000000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 373876730279933111214665457257926669210653749394441079212086332374353546074096159424732881600680130038291695357011019775411147874671346414199847251792953524355071 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS002G020082F00LogY * q11EdgeS002G020082F00LogH0)) - ((2 : Rat) * ((q11EdgeS002G020082F00LogY * q11EdgeS002G020082F00LogP6) / ((1 : Rat) - (q11EdgeS002G020082F00LogY ^ 2))))) + ((q11EdgeS002G020082F00LogK : Rat) * L2.lo))) = N3.frac (2338729184023) 1099511627776 := root129_rdn_cert (2338729184023 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (295978628219638222751209317942474712442181581674626970582049309722619866308277309770597249590366623959167479482483730463201360742400000000000000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((2338729184025 : Int)-1) * 295978628219638222751209317942474712442181581674626970582049309722619866308277309770597249590366623959167479482483730463201360742400000000000000000000000000000000 < (629564834221005002820580740823481505947552658276284341415962095445553760613918082578152021334249050730787518361008897358486864917298676770790145669462651932526087 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 207439034478881105632658486668077796491228193345381803141481607637946139721927549588050444563579087070443597190329485654476857604752314731037681569470036953792511 rfl
  have hInt118 : (629564834221005002820580740823481505947552658276284341415962095445553760613918082578152021334249050730787518361008897358486864917298676770790145669462651932526087 : Int) * 1099511627776 ≤ (2338729184025 : Int) * 295978628219638222751209317942474712442181581674626970582049309722619866308277309770597249590366623959167479482483730463201360742400000000000000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 88539593740757117118550831274396915950953388329245167440567702084673726586349760182546805026787536888723882292154244808724503137647685268962318430529963046207488 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS002G020082F00LogY * q11EdgeS002G020082F00LogH0)) + ((2 : Rat) * ((q11EdgeS002G020082F00LogY * q11EdgeS002G020082F00LogP6) / ((1 : Rat) - (q11EdgeS002G020082F00LogY ^ 2))))) + ((q11EdgeS002G020082F00LogUp - q11EdgeS002G020082F00LogDown) / q11EdgeS002G020082F00LogDown)) + ((q11EdgeS002G020082F00LogK : Rat) * L2.hi))) = N3.frac (2338729184025) 1099511627776 := root129_rup_cert (2338729184025 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS002G020082F00LogPositive.lo = N3.frac (2338729184023) (1099511627776) := rfl
  have hBridge121 : q11EdgeS002G020082F00LogPositive.hi = N3.frac (2338729184025) (1099511627776) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (2338729184023 : Int) * 1099511627776 = (2338729184023 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS002G020082F00LogY * q11EdgeS002G020082F00LogH0)) - ((2 : Rat) * ((q11EdgeS002G020082F00LogY * q11EdgeS002G020082F00LogP6) / ((1 : Rat) - (q11EdgeS002G020082F00LogY ^ 2))))) + ((q11EdgeS002G020082F00LogK : Rat) * L2.lo))) = q11EdgeS002G020082F00LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (2338729184025 : Int) * 1099511627776 = (2338729184025 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS002G020082F00LogY * q11EdgeS002G020082F00LogH0)) + ((2 : Rat) * ((q11EdgeS002G020082F00LogY * q11EdgeS002G020082F00LogP6) / ((1 : Rat) - (q11EdgeS002G020082F00LogY ^ 2))))) + ((q11EdgeS002G020082F00LogUp - q11EdgeS002G020082F00LogDown) / q11EdgeS002G020082F00LogDown)) + ((q11EdgeS002G020082F00LogK : Rat) * L2.hi))) = q11EdgeS002G020082F00LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS002G020082F00LogValue : QI := ⟨((2338729184023 : Rat) / 1099511627776), ((2338729184025 : Rat) / 1099511627776)⟩
theorem q11EdgeS002G020082F00LogValue_exact : logI q11EdgeS002G020082F00LogArgument = q11EdgeS002G020082F00LogValue := by
  refine q11LogI082_exact q11EdgeS002G020082F00LogArgument q11EdgeS002G020082F00LogK q11EdgeS002G020082F00LogPositive q11EdgeS002G020082F00LogValue q11EdgeS002G020082F00LogK_exact q11EdgeS002G020082F00LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G020082F00LogArgument = N3.frac (13266527390792341552771441150984994787976921) (1581197266413077471910230259690948025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1581197266413077471910230259690948025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1581197266413077471910230259690948024999999 rfl
  have hInt7 : (0 : Int) * 1581197266413077471910230259690948025000000 < (13266527390792341552771441150984994787976921 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 13266527390792341552771441150984994787976920 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS002G020082F00LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G020082F00LogPositive.lo = N3.frac (2338729184023) (1099511627776) := rfl
  have hBridge10 : q11EdgeS002G020082F00LogPositive.hi = N3.frac (2338729184025) (1099511627776) := rfl
  have hBridge11 : q11EdgeS002G020082F00LogValue.lo = N3.frac (2338729184023) (1099511627776) := rfl
  have hBridge12 : q11EdgeS002G020082F00LogValue.hi = N3.frac (2338729184025) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (2338729184023 : Int) * 1099511627776 = (2338729184023 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS002G020082F00LogPositive.lo = q11EdgeS002G020082F00LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2338729184025 : Int) * 1099511627776 = (2338729184025 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS002G020082F00LogPositive.hi = q11EdgeS002G020082F00LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS002G020082F00AtanMagnitude : Rat := ((3635608341703547570661 : Rat) / 221086807675000000000)
def q11EdgeS002G020082F00AtanReduced : Rat := ((221086807675000000000 : Rat) / 3635608341703547570661)
def q11EdgeS002G020082F00AtanRatio : Rat := ((221086807675000000000 : Rat) / 3635608341703547570661)
def q11EdgeS002G020082F00AtanDown : Rat := ((8357869335 : Rat) / 137438953472)
def q11EdgeS002G020082F00AtanUp : Rat := ((66862954681 : Rat) / 1099511627776)
def q11EdgeS002G020082F00AtanIndex : Nat := 0
theorem q11EdgeS002G020082F00AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS002G020082F00AtanArgument = q11EdgeS002G020082F00AtanMagnitude := by
  have hBridge1 : q11EdgeS002G020082F00AtanArgument = N3.frac (3635608341703547570661) (221086807675000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (221086807675000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 221086807674999999999 rfl
  have hInt5 : (0 : Int) * 221086807675000000000 ≤ (3635608341703547570661 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3635608341703547570661 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS002G020082F00AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS002G020082F00AtanMagnitude = N3.frac (3635608341703547570661) (221086807675000000000) := rfl
  have hInt8 : (221086807675000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (221086807675000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (3635608341703547570661 : Int) * 221086807675000000000 = (3635608341703547570661 : Int) * 221086807675000000000 := rfl
  have hBridge11 : q11EdgeS002G020082F00AtanArgument = q11EdgeS002G020082F00AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS002G020082F00AtanReduced_exact : q11AtanPArg082 q11EdgeS002G020082F00AtanMagnitude = q11EdgeS002G020082F00AtanReduced := by
  have hBridge1 : q11EdgeS002G020082F00AtanMagnitude = N3.frac (3635608341703547570661) (221086807675000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (221086807675000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 221086807674999999999 rfl
  have hInt5 : (1 : Int) * 221086807675000000000 < (3635608341703547570661 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3414521534028547570660 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS002G020082F00AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (221086807675000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (3635608341703547570661 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (3635608341703547570661 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 221086807675000000000 * (3635608341703547570661 : Int) = (221086807675000000000 : Int) * 1 * (3635608341703547570661 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS002G020082F00AtanMagnitude) = N3.frac (221086807675000000000) (3635608341703547570661) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS002G020082F00AtanReduced = N3.frac (221086807675000000000) (3635608341703547570661) := rfl
  have hInt14 : (3635608341703547570661 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3635608341703547570661 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (221086807675000000000 : Int) * 3635608341703547570661 = (221086807675000000000 : Int) * 3635608341703547570661 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS002G020082F00AtanMagnitude) = q11EdgeS002G020082F00AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS002G020082F00AtanIndex_exact : atIdx q11EdgeS002G020082F00AtanReduced = q11EdgeS002G020082F00AtanIndex := by
  have hBridge1 : q11EdgeS002G020082F00AtanReduced = N3.frac (221086807675000000000) (3635608341703547570661) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (3635608341703547570661 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3635608341703547570660 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (221086807675000000000 : Int) * 8 < (1 : Int) * 3635608341703547570661 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1866913880303547570660 rfl
  have hBridge13 : q11EdgeS002G020082F00AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS002G020082F00AtanIndex]
theorem q11EdgeS002G020082F00AtanRatio_exact : (q11EdgeS002G020082F00AtanReduced - (q11EdgeS002G020082F00AtanIndex : Rat) / 4) / (1 + q11EdgeS002G020082F00AtanReduced * ((q11EdgeS002G020082F00AtanIndex : Rat) / 4)) = q11EdgeS002G020082F00AtanRatio := by
  have hBridge1 : q11EdgeS002G020082F00AtanReduced = N3.frac (221086807675000000000) (3635608341703547570661) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS002G020082F00AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS002G020082F00AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS002G020082F00AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS002G020082F00AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (3635608341703547570661 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3635608341703547570661 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((221086807675000000000 : Int) * 1 - (0 : Int) * 3635608341703547570661) * (3635608341703547570661 : Int) = (221086807675000000000 : Int) * 3635608341703547570661 * 1 := rfl
  have hBridge16 : (q11EdgeS002G020082F00AtanReduced - ((q11EdgeS002G020082F00AtanIndex : Rat) / (4 : Rat))) = N3.frac (221086807675000000000) (3635608341703547570661) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (3635608341703547570661 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (221086807675000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3635608341703547570661 * 1 := rfl
  have hBridge22 : (q11EdgeS002G020082F00AtanReduced * ((q11EdgeS002G020082F00AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS002G020082F00AtanReduced * ((q11EdgeS002G020082F00AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (3635608341703547570661 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3635608341703547570661 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (221086807675000000000 : Int) * 1 * (3635608341703547570661 : Int) = (221086807675000000000 : Int) * 3635608341703547570661 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS002G020082F00AtanReduced - ((q11EdgeS002G020082F00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G020082F00AtanReduced * ((q11EdgeS002G020082F00AtanIndex : Rat) / (4 : Rat))))) = N3.frac (221086807675000000000) (3635608341703547570661) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS002G020082F00AtanRatio = N3.frac (221086807675000000000) (3635608341703547570661) := rfl
  have hInt35 : (3635608341703547570661 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (3635608341703547570661 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (221086807675000000000 : Int) * 3635608341703547570661 = (221086807675000000000 : Int) * 3635608341703547570661 := rfl
  have hBridge38 : ((q11EdgeS002G020082F00AtanReduced - ((q11EdgeS002G020082F00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G020082F00AtanReduced * ((q11EdgeS002G020082F00AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS002G020082F00AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS002G020082F00AtanDown_exact : rdn q11EdgeS002G020082F00AtanRatio = q11EdgeS002G020082F00AtanDown := by
  have hBridge1 : q11EdgeS002G020082F00AtanRatio = N3.frac (221086807675000000000) (3635608341703547570661) := rfl
  have hInt2 : 0 < (3635608341703547570661 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (66862954680 : Int) * 3635608341703547570661 ≤ (221086807675000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 984444768469459356520 rfl
  have hInt4 : (221086807675000000000 : Int) * 1099511627776 < ((66862954680 : Int)+1) * 3635608341703547570661 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2651163573234088214140 rfl
  have hBridge5 : (rdn q11EdgeS002G020082F00AtanRatio) = N3.frac (66862954680) 1099511627776 := root129_rdn_cert (66862954680 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G020082F00AtanDown = N3.frac (8357869335) (137438953472) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (66862954680 : Int) * 137438953472 = (8357869335 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS002G020082F00AtanRatio) = q11EdgeS002G020082F00AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS002G020082F00AtanUp_exact : rup q11EdgeS002G020082F00AtanRatio = q11EdgeS002G020082F00AtanUp := by
  have hBridge1 : q11EdgeS002G020082F00AtanRatio = N3.frac (221086807675000000000) (3635608341703547570661) := rfl
  have hInt2 : 0 < (3635608341703547570661 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((66862954681 : Int)-1) * 3635608341703547570661 < (221086807675000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 984444768469459356519 rfl
  have hInt4 : (221086807675000000000 : Int) * 1099511627776 ≤ (66862954681 : Int) * 3635608341703547570661 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2651163573234088214141 rfl
  have hBridge5 : (rup q11EdgeS002G020082F00AtanRatio) = N3.frac (66862954681) 1099511627776 := root129_rup_cert (66862954681 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G020082F00AtanUp = N3.frac (66862954681) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (66862954681 : Int) * 1099511627776 = (66862954681 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS002G020082F00AtanRatio) = q11EdgeS002G020082F00AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS002G020082F00AtanH0 : Rat := ((184950125704169611412881620949597390063625385246998789847659405394412905423111891894327207896883684138514293500873 : Rat) / (77 * 2 ^ 370))
def q11EdgeS002G020082F00AtanH1 : Rat := ((9781541279341860320977845750137059777751076610674374576633350471258760744381228548184511317 : Rat) / (231 * 2 ^ 296))
def q11EdgeS002G020082F00AtanH2 : Rat := ((517612044044500743783199140734430830003169144175121788248933513747533 : Rat) / (385 * 2 ^ 222))
def q11EdgeS002G020082F00AtanH3 : Rat := ((3913676219030374117315117657360338927768764391 : Rat) / (77 * 2 ^ 148))
def q11EdgeS002G020082F00AtanH4 : Rat := ((207155439427875989322599 : Rat) / (99 * 2 ^ 74))
def q11EdgeS002G020082F00AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G020082F00AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G020082F00AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G020082F00AtanP1 : Rat := ((69853979820933342225 : Rat) / (1 * 2 ^ 74))
def q11EdgeS002G020082F00AtanP2 : Rat := ((4879578496823362570301478926708967950625 : Rat) / (1 * 2 ^ 148))
def q11EdgeS002G020082F00AtanP3 : Rat := ((340857977851759419741670112915830407498230666461990027640625 : Rat) / (1 * 2 ^ 222))
def q11EdgeS002G020082F00AtanP4 : Rat := ((23810286306660946601586695537705937952328644050998057481648327612513412437890625 : Rat) / (1 * 2 ^ 296))
def q11EdgeS002G020082F00AtanP5 : Rat := ((1663243259196139241088680570293125753759697255070519718752053837821860238677140928324311010244140625 : Rat) / (1 * 2 ^ 370))
def q11EdgeS002G020082F00AtanP6 : Rat := ((116184161065190515133173183698369618433643836078224355061991955776968194019725830091268441495678790451885451504150390625 : Rat) / (1 * 2 ^ 444))
theorem q11EdgeS002G020082F00AtanH6_exact : hsum (-q11EdgeS002G020082F00AtanDown ^ 2) 6 0 = q11EdgeS002G020082F00AtanH6 := by
  have hBridge1 : q11EdgeS002G020082F00AtanDown = N3.frac (8357869335) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (8357869335 : Int) * (8357869335 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (69853979820933342225 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS002G020082F00AtanDown * q11EdgeS002G020082F00AtanDown) = N3.frac (69853979820933342225) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G020082F00AtanDown ^ 2) = (q11EdgeS002G020082F00AtanDown * q11EdgeS002G020082F00AtanDown) := pow_two q11EdgeS002G020082F00AtanDown
  have hBridge8 : (q11EdgeS002G020082F00AtanDown ^ 2) = N3.frac (69853979820933342225) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G020082F00AtanDown ^ 2)) = N3.frac (-69853979820933342225) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (69853979820933342225) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G020082F00AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS002G020082F00AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS002G020082F00AtanH5_exact : hsum (-q11EdgeS002G020082F00AtanDown ^ 2) 5 1 = q11EdgeS002G020082F00AtanH5 := by
  have hBridge1 : q11EdgeS002G020082F00AtanDown = N3.frac (8357869335) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (8357869335 : Int) * (8357869335 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (69853979820933342225 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS002G020082F00AtanDown * q11EdgeS002G020082F00AtanDown) = N3.frac (69853979820933342225) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G020082F00AtanDown ^ 2) = (q11EdgeS002G020082F00AtanDown * q11EdgeS002G020082F00AtanDown) := pow_two q11EdgeS002G020082F00AtanDown
  have hBridge8 : (q11EdgeS002G020082F00AtanDown ^ 2) = N3.frac (69853979820933342225) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G020082F00AtanDown ^ 2)) = N3.frac (-69853979820933342225) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (69853979820933342225) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G020082F00AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G020082F00AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-69853979820933342225 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS002G020082F00AtanDown ^ 2)) * q11EdgeS002G020082F00AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G020082F00AtanDown ^ 2)) * q11EdgeS002G020082F00AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G020082F00AtanDown ^ 2)) * q11EdgeS002G020082F00AtanH6)) = q11EdgeS002G020082F00AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G020082F00AtanDown ^ 2) 5 0 q11EdgeS002G020082F00AtanH6 q11EdgeS002G020082F00AtanH5 q11EdgeS002G020082F00AtanH6_exact hBridge33
private theorem root158SharedFracBridge_fdb13ea238cbf056 : q11EdgeS002G020082F00AtanH4 = N3.frac (207155439427875989322599) (((99 * 2 ^ 74 : Nat) : Int)) := by simp only [q11EdgeS002G020082F00AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G020082F00AtanH4_exact : hsum (-q11EdgeS002G020082F00AtanDown ^ 2) 4 2 = q11EdgeS002G020082F00AtanH4 := by
  have hBridge1 : q11EdgeS002G020082F00AtanDown = N3.frac (8357869335) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (8357869335 : Int) * (8357869335 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (69853979820933342225 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS002G020082F00AtanDown * q11EdgeS002G020082F00AtanDown) = N3.frac (69853979820933342225) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G020082F00AtanDown ^ 2) = (q11EdgeS002G020082F00AtanDown * q11EdgeS002G020082F00AtanDown) := pow_two q11EdgeS002G020082F00AtanDown
  have hBridge8 : (q11EdgeS002G020082F00AtanDown ^ 2) = N3.frac (69853979820933342225) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G020082F00AtanDown ^ 2)) = N3.frac (-69853979820933342225) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (69853979820933342225) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G020082F00AtanH4 = N3.frac (207155439427875989322599) (((99 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_fdb13ea238cbf056
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G020082F00AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-69853979820933342225 : Int) * (1 : Int) * (((11 * 2 ^ 74 : Nat) : Int) : Int) = (-69853979820933342225 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS002G020082F00AtanDown ^ 2)) * q11EdgeS002G020082F00AtanH5) = N3.frac (-69853979820933342225) (((11 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 74 : Nat) : Int) + (-69853979820933342225 : Int) * 9) * (((99 * 2 ^ 74 : Nat) : Int) : Int) = (207155439427875989322599 : Int) * 9 * ((11 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G020082F00AtanDown ^ 2)) * q11EdgeS002G020082F00AtanH5)) = N3.frac (207155439427875989322599) (((99 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (207155439427875989322599 : Int) * ((99 * 2 ^ 74 : Nat) : Int) = (207155439427875989322599 : Int) * ((99 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G020082F00AtanDown ^ 2)) * q11EdgeS002G020082F00AtanH5)) = q11EdgeS002G020082F00AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G020082F00AtanDown ^ 2) 4 1 q11EdgeS002G020082F00AtanH5 q11EdgeS002G020082F00AtanH4 q11EdgeS002G020082F00AtanH5_exact hBridge33
private theorem root158SharedFracBridge_4c90a81cb633de1c : q11EdgeS002G020082F00AtanH3 = N3.frac (3913676219030374117315117657360338927768764391) (((77 * 2 ^ 148 : Nat) : Int)) := by simp only [q11EdgeS002G020082F00AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G020082F00AtanH3_exact : hsum (-q11EdgeS002G020082F00AtanDown ^ 2) 3 3 = q11EdgeS002G020082F00AtanH3 := by
  have hBridge1 : q11EdgeS002G020082F00AtanDown = N3.frac (8357869335) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (8357869335 : Int) * (8357869335 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (69853979820933342225 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS002G020082F00AtanDown * q11EdgeS002G020082F00AtanDown) = N3.frac (69853979820933342225) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G020082F00AtanDown ^ 2) = (q11EdgeS002G020082F00AtanDown * q11EdgeS002G020082F00AtanDown) := pow_two q11EdgeS002G020082F00AtanDown
  have hBridge8 : (q11EdgeS002G020082F00AtanDown ^ 2) = N3.frac (69853979820933342225) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G020082F00AtanDown ^ 2)) = N3.frac (-69853979820933342225) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (69853979820933342225) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G020082F00AtanH3 = N3.frac (3913676219030374117315117657360338927768764391) (((77 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_4c90a81cb633de1c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G020082F00AtanH4 = N3.frac (207155439427875989322599) (((99 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_fdb13ea238cbf056
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-69853979820933342225 : Int) * (207155439427875989322599 : Int) * (((11 * 2 ^ 148 : Nat) : Int) : Int) = (-1607847987287936513595536946538956754826975 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((99 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G020082F00AtanDown ^ 2)) * q11EdgeS002G020082F00AtanH4) = N3.frac (-1607847987287936513595536946538956754826975) (((11 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 148 : Nat) : Int) + (-1607847987287936513595536946538956754826975 : Int) * 7) * (((77 * 2 ^ 148 : Nat) : Int) : Int) = (3913676219030374117315117657360338927768764391 : Int) * 7 * ((11 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G020082F00AtanDown ^ 2)) * q11EdgeS002G020082F00AtanH4)) = N3.frac (3913676219030374117315117657360338927768764391) (((77 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (3913676219030374117315117657360338927768764391 : Int) * ((77 * 2 ^ 148 : Nat) : Int) = (3913676219030374117315117657360338927768764391 : Int) * ((77 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G020082F00AtanDown ^ 2)) * q11EdgeS002G020082F00AtanH4)) = q11EdgeS002G020082F00AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G020082F00AtanDown ^ 2) 3 2 q11EdgeS002G020082F00AtanH4 q11EdgeS002G020082F00AtanH3 q11EdgeS002G020082F00AtanH4_exact hBridge33
private theorem root158SharedFracBridge_c2f405cb60fc4a80 : q11EdgeS002G020082F00AtanH2 = N3.frac (517612044044500743783199140734430830003169144175121788248933513747533) (((385 * 2 ^ 222 : Nat) : Int)) := by simp only [q11EdgeS002G020082F00AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G020082F00AtanH2_exact : hsum (-q11EdgeS002G020082F00AtanDown ^ 2) 2 4 = q11EdgeS002G020082F00AtanH2 := by
  have hBridge1 : q11EdgeS002G020082F00AtanDown = N3.frac (8357869335) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (8357869335 : Int) * (8357869335 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (69853979820933342225 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS002G020082F00AtanDown * q11EdgeS002G020082F00AtanDown) = N3.frac (69853979820933342225) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G020082F00AtanDown ^ 2) = (q11EdgeS002G020082F00AtanDown * q11EdgeS002G020082F00AtanDown) := pow_two q11EdgeS002G020082F00AtanDown
  have hBridge8 : (q11EdgeS002G020082F00AtanDown ^ 2) = N3.frac (69853979820933342225) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G020082F00AtanDown ^ 2)) = N3.frac (-69853979820933342225) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (69853979820933342225) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G020082F00AtanH2 = N3.frac (517612044044500743783199140734430830003169144175121788248933513747533) (((385 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_c2f405cb60fc4a80
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G020082F00AtanH3 = N3.frac (3913676219030374117315117657360338927768764391) (((77 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_4c90a81cb633de1c
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-69853979820933342225 : Int) * (3913676219030374117315117657360338927768764391 : Int) * (((77 * 2 ^ 222 : Nat) : Int) : Int) = (-273385859629814452828179938139412092869177191756846402462196709975 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((77 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G020082F00AtanDown ^ 2)) * q11EdgeS002G020082F00AtanH3) = N3.frac (-273385859629814452828179938139412092869177191756846402462196709975) (((77 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 222 : Nat) : Int) + (-273385859629814452828179938139412092869177191756846402462196709975 : Int) * 5) * (((385 * 2 ^ 222 : Nat) : Int) : Int) = (517612044044500743783199140734430830003169144175121788248933513747533 : Int) * 5 * ((77 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G020082F00AtanDown ^ 2)) * q11EdgeS002G020082F00AtanH3)) = N3.frac (517612044044500743783199140734430830003169144175121788248933513747533) (((385 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (517612044044500743783199140734430830003169144175121788248933513747533 : Int) * ((385 * 2 ^ 222 : Nat) : Int) = (517612044044500743783199140734430830003169144175121788248933513747533 : Int) * ((385 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G020082F00AtanDown ^ 2)) * q11EdgeS002G020082F00AtanH3)) = q11EdgeS002G020082F00AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G020082F00AtanDown ^ 2) 2 3 q11EdgeS002G020082F00AtanH3 q11EdgeS002G020082F00AtanH2 q11EdgeS002G020082F00AtanH3_exact hBridge33
private theorem root158SharedFracBridge_65792afe4b9eb831 : q11EdgeS002G020082F00AtanH1 = N3.frac (9781541279341860320977845750137059777751076610674374576633350471258760744381228548184511317) (((231 * 2 ^ 296 : Nat) : Int)) := by simp only [q11EdgeS002G020082F00AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G020082F00AtanH1_exact : hsum (-q11EdgeS002G020082F00AtanDown ^ 2) 1 5 = q11EdgeS002G020082F00AtanH1 := by
  have hBridge1 : q11EdgeS002G020082F00AtanDown = N3.frac (8357869335) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (8357869335 : Int) * (8357869335 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (69853979820933342225 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS002G020082F00AtanDown * q11EdgeS002G020082F00AtanDown) = N3.frac (69853979820933342225) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G020082F00AtanDown ^ 2) = (q11EdgeS002G020082F00AtanDown * q11EdgeS002G020082F00AtanDown) := pow_two q11EdgeS002G020082F00AtanDown
  have hBridge8 : (q11EdgeS002G020082F00AtanDown ^ 2) = N3.frac (69853979820933342225) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G020082F00AtanDown ^ 2)) = N3.frac (-69853979820933342225) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (69853979820933342225) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G020082F00AtanH1 = N3.frac (9781541279341860320977845750137059777751076610674374576633350471258760744381228548184511317) (((231 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_65792afe4b9eb831
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G020082F00AtanH2 = N3.frac (517612044044500743783199140734430830003169144175121788248933513747533) (((385 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_c2f405cb60fc4a80
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((77 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-69853979820933342225 : Int) * (517612044044500743783199140734430830003169144175121788248933513747533 : Int) * (((77 * 2 ^ 296 : Nat) : Int) : Int) = (-7231452255951323063016375111024207436371677947647876517691813753066420243276450107696185 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((385 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G020082F00AtanDown ^ 2)) * q11EdgeS002G020082F00AtanH2) = N3.frac (-7231452255951323063016375111024207436371677947647876517691813753066420243276450107696185) (((77 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((231 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 296 : Nat) : Int) + (-7231452255951323063016375111024207436371677947647876517691813753066420243276450107696185 : Int) * 3) * (((231 * 2 ^ 296 : Nat) : Int) : Int) = (9781541279341860320977845750137059777751076610674374576633350471258760744381228548184511317 : Int) * 3 * ((77 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G020082F00AtanDown ^ 2)) * q11EdgeS002G020082F00AtanH2)) = N3.frac (9781541279341860320977845750137059777751076610674374576633350471258760744381228548184511317) (((231 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((231 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt31 : (((231 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt32 : (9781541279341860320977845750137059777751076610674374576633350471258760744381228548184511317 : Int) * ((231 * 2 ^ 296 : Nat) : Int) = (9781541279341860320977845750137059777751076610674374576633350471258760744381228548184511317 : Int) * ((231 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G020082F00AtanDown ^ 2)) * q11EdgeS002G020082F00AtanH2)) = q11EdgeS002G020082F00AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G020082F00AtanDown ^ 2) 1 4 q11EdgeS002G020082F00AtanH2 q11EdgeS002G020082F00AtanH1 q11EdgeS002G020082F00AtanH2_exact hBridge33
private theorem root158SharedFracBridge_374afcd8bd22fced : q11EdgeS002G020082F00AtanH0 = N3.frac (184950125704169611412881620949597390063625385246998789847659405394412905423111891894327207896883684138514293500873) (((77 * 2 ^ 370 : Nat) : Int)) := by simp only [q11EdgeS002G020082F00AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G020082F00AtanH0_exact : hsum (-q11EdgeS002G020082F00AtanDown ^ 2) 0 6 = q11EdgeS002G020082F00AtanH0 := by
  have hBridge1 : q11EdgeS002G020082F00AtanDown = N3.frac (8357869335) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (8357869335 : Int) * (8357869335 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (69853979820933342225 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS002G020082F00AtanDown * q11EdgeS002G020082F00AtanDown) = N3.frac (69853979820933342225) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G020082F00AtanDown ^ 2) = (q11EdgeS002G020082F00AtanDown * q11EdgeS002G020082F00AtanDown) := pow_two q11EdgeS002G020082F00AtanDown
  have hBridge8 : (q11EdgeS002G020082F00AtanDown ^ 2) = N3.frac (69853979820933342225) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G020082F00AtanDown ^ 2)) = N3.frac (-69853979820933342225) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (69853979820933342225) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G020082F00AtanH0 = N3.frac (184950125704169611412881620949597390063625385246998789847659405394412905423111891894327207896883684138514293500873) (((77 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_374afcd8bd22fced
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G020082F00AtanH1 = N3.frac (9781541279341860320977845750137059777751076610674374576633350471258760744381228548184511317) (((231 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_65792afe4b9eb831
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((231 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt22 : (((77 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-69853979820933342225 : Int) * (9781541279341860320977845750137059777751076610674374576633350471258760744381228548184511317 : Int) * (((77 * 2 ^ 370 : Nat) : Int) : Int) = (-227759862381590939748145146048255870892432369324415317869073128958711789124754655898530727758558558147715486775 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((231 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G020082F00AtanDown ^ 2)) * q11EdgeS002G020082F00AtanH1) = N3.frac (-227759862381590939748145146048255870892432369324415317869073128958711789124754655898530727758558558147715486775) (((77 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((77 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 370 : Nat) : Int) + (-227759862381590939748145146048255870892432369324415317869073128958711789124754655898530727758558558147715486775 : Int) * 1) * (((77 * 2 ^ 370 : Nat) : Int) : Int) = (184950125704169611412881620949597390063625385246998789847659405394412905423111891894327207896883684138514293500873 : Int) * 1 * ((77 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G020082F00AtanDown ^ 2)) * q11EdgeS002G020082F00AtanH1)) = N3.frac (184950125704169611412881620949597390063625385246998789847659405394412905423111891894327207896883684138514293500873) (((77 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (184950125704169611412881620949597390063625385246998789847659405394412905423111891894327207896883684138514293500873 : Int) * ((77 * 2 ^ 370 : Nat) : Int) = (184950125704169611412881620949597390063625385246998789847659405394412905423111891894327207896883684138514293500873 : Int) * ((77 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G020082F00AtanDown ^ 2)) * q11EdgeS002G020082F00AtanH1)) = q11EdgeS002G020082F00AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G020082F00AtanDown ^ 2) 0 5 q11EdgeS002G020082F00AtanH1 q11EdgeS002G020082F00AtanH0 q11EdgeS002G020082F00AtanH1_exact hBridge33
theorem q11EdgeS002G020082F00AtanP0_exact : (q11EdgeS002G020082F00AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS002G020082F00AtanP0 := by
  have hBridge1 : q11EdgeS002G020082F00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G020082F00AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_b40810cd166b04a9 : q11EdgeS002G020082F00AtanP1 = N3.frac (69853979820933342225) (((1 * 2 ^ 74 : Nat) : Int)) := by simp only [q11EdgeS002G020082F00AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G020082F00AtanP1_exact : (q11EdgeS002G020082F00AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS002G020082F00AtanP1 := by
  have hBridge1 : q11EdgeS002G020082F00AtanP1 = N3.frac (69853979820933342225) (((1 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_b40810cd166b04a9
  have hBridge2 : q11EdgeS002G020082F00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G020082F00AtanDown = N3.frac (8357869335) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (8357869335 : Int) * (8357869335 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (69853979820933342225 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS002G020082F00AtanDown * q11EdgeS002G020082F00AtanDown) = N3.frac (69853979820933342225) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G020082F00AtanDown ^ 2) = (q11EdgeS002G020082F00AtanDown * q11EdgeS002G020082F00AtanDown) := pow_two q11EdgeS002G020082F00AtanDown
  have hBridge10 : (q11EdgeS002G020082F00AtanDown ^ 2) = N3.frac (69853979820933342225) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (69853979820933342225 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (69853979820933342225 : Int) * 1 * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G020082F00AtanP0 * (q11EdgeS002G020082F00AtanDown ^ 2)) = N3.frac (69853979820933342225) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (69853979820933342225 : Int) * ((1 * 2 ^ 74 : Nat) : Int) = (69853979820933342225 : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G020082F00AtanP0 * (q11EdgeS002G020082F00AtanDown ^ 2)) = q11EdgeS002G020082F00AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G020082F00AtanDown ^ 2) 0 q11EdgeS002G020082F00AtanP0 q11EdgeS002G020082F00AtanP1 q11EdgeS002G020082F00AtanP0_exact hBridge19
private theorem root158SharedFracBridge_04db52e479f9bc2c : q11EdgeS002G020082F00AtanP2 = N3.frac (4879578496823362570301478926708967950625) (((1 * 2 ^ 148 : Nat) : Int)) := by simp only [q11EdgeS002G020082F00AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G020082F00AtanP2_exact : (q11EdgeS002G020082F00AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS002G020082F00AtanP2 := by
  have hBridge1 : q11EdgeS002G020082F00AtanP2 = N3.frac (4879578496823362570301478926708967950625) (((1 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_04db52e479f9bc2c
  have hBridge2 : q11EdgeS002G020082F00AtanP1 = N3.frac (69853979820933342225) (((1 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_b40810cd166b04a9
  have hBridge3 : q11EdgeS002G020082F00AtanDown = N3.frac (8357869335) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (8357869335 : Int) * (8357869335 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (69853979820933342225 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS002G020082F00AtanDown * q11EdgeS002G020082F00AtanDown) = N3.frac (69853979820933342225) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G020082F00AtanDown ^ 2) = (q11EdgeS002G020082F00AtanDown * q11EdgeS002G020082F00AtanDown) := pow_two q11EdgeS002G020082F00AtanDown
  have hBridge10 : (q11EdgeS002G020082F00AtanDown ^ 2) = N3.frac (69853979820933342225) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (69853979820933342225 : Int) * (69853979820933342225 : Int) * (((1 * 2 ^ 148 : Nat) : Int) : Int) = (4879578496823362570301478926708967950625 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G020082F00AtanP1 * (q11EdgeS002G020082F00AtanDown ^ 2)) = N3.frac (4879578496823362570301478926708967950625) (((1 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4879578496823362570301478926708967950625 : Int) * ((1 * 2 ^ 148 : Nat) : Int) = (4879578496823362570301478926708967950625 : Int) * ((1 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G020082F00AtanP1 * (q11EdgeS002G020082F00AtanDown ^ 2)) = q11EdgeS002G020082F00AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G020082F00AtanDown ^ 2) 1 q11EdgeS002G020082F00AtanP1 q11EdgeS002G020082F00AtanP2 q11EdgeS002G020082F00AtanP1_exact hBridge19
private theorem root158SharedFracBridge_84d660d1664a25bf : q11EdgeS002G020082F00AtanP3 = N3.frac (340857977851759419741670112915830407498230666461990027640625) (((1 * 2 ^ 222 : Nat) : Int)) := by simp only [q11EdgeS002G020082F00AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G020082F00AtanP3_exact : (q11EdgeS002G020082F00AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS002G020082F00AtanP3 := by
  have hBridge1 : q11EdgeS002G020082F00AtanP3 = N3.frac (340857977851759419741670112915830407498230666461990027640625) (((1 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_84d660d1664a25bf
  have hBridge2 : q11EdgeS002G020082F00AtanP2 = N3.frac (4879578496823362570301478926708967950625) (((1 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_04db52e479f9bc2c
  have hBridge3 : q11EdgeS002G020082F00AtanDown = N3.frac (8357869335) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (8357869335 : Int) * (8357869335 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (69853979820933342225 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS002G020082F00AtanDown * q11EdgeS002G020082F00AtanDown) = N3.frac (69853979820933342225) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G020082F00AtanDown ^ 2) = (q11EdgeS002G020082F00AtanDown * q11EdgeS002G020082F00AtanDown) := pow_two q11EdgeS002G020082F00AtanDown
  have hBridge10 : (q11EdgeS002G020082F00AtanDown ^ 2) = N3.frac (69853979820933342225) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (4879578496823362570301478926708967950625 : Int) * (69853979820933342225 : Int) * (((1 * 2 ^ 222 : Nat) : Int) : Int) = (340857977851759419741670112915830407498230666461990027640625 : Int) * ((1 * 2 ^ 148 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G020082F00AtanP2 * (q11EdgeS002G020082F00AtanDown ^ 2)) = N3.frac (340857977851759419741670112915830407498230666461990027640625) (((1 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (340857977851759419741670112915830407498230666461990027640625 : Int) * ((1 * 2 ^ 222 : Nat) : Int) = (340857977851759419741670112915830407498230666461990027640625 : Int) * ((1 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G020082F00AtanP2 * (q11EdgeS002G020082F00AtanDown ^ 2)) = q11EdgeS002G020082F00AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G020082F00AtanDown ^ 2) 2 q11EdgeS002G020082F00AtanP2 q11EdgeS002G020082F00AtanP3 q11EdgeS002G020082F00AtanP2_exact hBridge19
private theorem root158SharedFracBridge_cd7c5d36067ee322 : q11EdgeS002G020082F00AtanP4 = N3.frac (23810286306660946601586695537705937952328644050998057481648327612513412437890625) (((1 * 2 ^ 296 : Nat) : Int)) := by simp only [q11EdgeS002G020082F00AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G020082F00AtanP4_exact : (q11EdgeS002G020082F00AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS002G020082F00AtanP4 := by
  have hBridge1 : q11EdgeS002G020082F00AtanP4 = N3.frac (23810286306660946601586695537705937952328644050998057481648327612513412437890625) (((1 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_cd7c5d36067ee322
  have hBridge2 : q11EdgeS002G020082F00AtanP3 = N3.frac (340857977851759419741670112915830407498230666461990027640625) (((1 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_84d660d1664a25bf
  have hBridge3 : q11EdgeS002G020082F00AtanDown = N3.frac (8357869335) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (8357869335 : Int) * (8357869335 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (69853979820933342225 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS002G020082F00AtanDown * q11EdgeS002G020082F00AtanDown) = N3.frac (69853979820933342225) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G020082F00AtanDown ^ 2) = (q11EdgeS002G020082F00AtanDown * q11EdgeS002G020082F00AtanDown) := pow_two q11EdgeS002G020082F00AtanDown
  have hBridge10 : (q11EdgeS002G020082F00AtanDown ^ 2) = N3.frac (69853979820933342225) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (340857977851759419741670112915830407498230666461990027640625 : Int) * (69853979820933342225 : Int) * (((1 * 2 ^ 296 : Nat) : Int) : Int) = (23810286306660946601586695537705937952328644050998057481648327612513412437890625 : Int) * ((1 * 2 ^ 222 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G020082F00AtanP3 * (q11EdgeS002G020082F00AtanDown ^ 2)) = N3.frac (23810286306660946601586695537705937952328644050998057481648327612513412437890625) (((1 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (23810286306660946601586695537705937952328644050998057481648327612513412437890625 : Int) * ((1 * 2 ^ 296 : Nat) : Int) = (23810286306660946601586695537705937952328644050998057481648327612513412437890625 : Int) * ((1 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G020082F00AtanP3 * (q11EdgeS002G020082F00AtanDown ^ 2)) = q11EdgeS002G020082F00AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G020082F00AtanDown ^ 2) 3 q11EdgeS002G020082F00AtanP3 q11EdgeS002G020082F00AtanP4 q11EdgeS002G020082F00AtanP3_exact hBridge19
private theorem root158SharedFracBridge_17f99be2c18f313c : q11EdgeS002G020082F00AtanP5 = N3.frac (1663243259196139241088680570293125753759697255070519718752053837821860238677140928324311010244140625) (((1 * 2 ^ 370 : Nat) : Int)) := by simp only [q11EdgeS002G020082F00AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G020082F00AtanP5_exact : (q11EdgeS002G020082F00AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS002G020082F00AtanP5 := by
  have hBridge1 : q11EdgeS002G020082F00AtanP5 = N3.frac (1663243259196139241088680570293125753759697255070519718752053837821860238677140928324311010244140625) (((1 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_17f99be2c18f313c
  have hBridge2 : q11EdgeS002G020082F00AtanP4 = N3.frac (23810286306660946601586695537705937952328644050998057481648327612513412437890625) (((1 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_cd7c5d36067ee322
  have hBridge3 : q11EdgeS002G020082F00AtanDown = N3.frac (8357869335) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (8357869335 : Int) * (8357869335 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (69853979820933342225 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS002G020082F00AtanDown * q11EdgeS002G020082F00AtanDown) = N3.frac (69853979820933342225) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G020082F00AtanDown ^ 2) = (q11EdgeS002G020082F00AtanDown * q11EdgeS002G020082F00AtanDown) := pow_two q11EdgeS002G020082F00AtanDown
  have hBridge10 : (q11EdgeS002G020082F00AtanDown ^ 2) = N3.frac (69853979820933342225) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (23810286306660946601586695537705937952328644050998057481648327612513412437890625 : Int) * (69853979820933342225 : Int) * (((1 * 2 ^ 370 : Nat) : Int) : Int) = (1663243259196139241088680570293125753759697255070519718752053837821860238677140928324311010244140625 : Int) * ((1 * 2 ^ 296 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G020082F00AtanP4 * (q11EdgeS002G020082F00AtanDown ^ 2)) = N3.frac (1663243259196139241088680570293125753759697255070519718752053837821860238677140928324311010244140625) (((1 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1663243259196139241088680570293125753759697255070519718752053837821860238677140928324311010244140625 : Int) * ((1 * 2 ^ 370 : Nat) : Int) = (1663243259196139241088680570293125753759697255070519718752053837821860238677140928324311010244140625 : Int) * ((1 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G020082F00AtanP4 * (q11EdgeS002G020082F00AtanDown ^ 2)) = q11EdgeS002G020082F00AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G020082F00AtanDown ^ 2) 4 q11EdgeS002G020082F00AtanP4 q11EdgeS002G020082F00AtanP5 q11EdgeS002G020082F00AtanP4_exact hBridge19
private theorem root158SharedFracBridge_3a52a6f14eeef0bf : q11EdgeS002G020082F00AtanP6 = N3.frac (116184161065190515133173183698369618433643836078224355061991955776968194019725830091268441495678790451885451504150390625) (((1 * 2 ^ 444 : Nat) : Int)) := by simp only [q11EdgeS002G020082F00AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G020082F00AtanP6_exact : (q11EdgeS002G020082F00AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS002G020082F00AtanP6 := by
  have hBridge1 : q11EdgeS002G020082F00AtanP6 = N3.frac (116184161065190515133173183698369618433643836078224355061991955776968194019725830091268441495678790451885451504150390625) (((1 * 2 ^ 444 : Nat) : Int)) := root158SharedFracBridge_3a52a6f14eeef0bf
  have hBridge2 : q11EdgeS002G020082F00AtanP5 = N3.frac (1663243259196139241088680570293125753759697255070519718752053837821860238677140928324311010244140625) (((1 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_17f99be2c18f313c
  have hBridge3 : q11EdgeS002G020082F00AtanDown = N3.frac (8357869335) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (8357869335 : Int) * (8357869335 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (69853979820933342225 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS002G020082F00AtanDown * q11EdgeS002G020082F00AtanDown) = N3.frac (69853979820933342225) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G020082F00AtanDown ^ 2) = (q11EdgeS002G020082F00AtanDown * q11EdgeS002G020082F00AtanDown) := pow_two q11EdgeS002G020082F00AtanDown
  have hBridge10 : (q11EdgeS002G020082F00AtanDown ^ 2) = N3.frac (69853979820933342225) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1663243259196139241088680570293125753759697255070519718752053837821860238677140928324311010244140625 : Int) * (69853979820933342225 : Int) * (((1 * 2 ^ 444 : Nat) : Int) : Int) = (116184161065190515133173183698369618433643836078224355061991955776968194019725830091268441495678790451885451504150390625 : Int) * ((1 * 2 ^ 370 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G020082F00AtanP5 * (q11EdgeS002G020082F00AtanDown ^ 2)) = N3.frac (116184161065190515133173183698369618433643836078224355061991955776968194019725830091268441495678790451885451504150390625) (((1 * 2 ^ 444 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (116184161065190515133173183698369618433643836078224355061991955776968194019725830091268441495678790451885451504150390625 : Int) * ((1 * 2 ^ 444 : Nat) : Int) = (116184161065190515133173183698369618433643836078224355061991955776968194019725830091268441495678790451885451504150390625 : Int) * ((1 * 2 ^ 444 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G020082F00AtanP5 * (q11EdgeS002G020082F00AtanDown ^ 2)) = q11EdgeS002G020082F00AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G020082F00AtanDown ^ 2) 5 q11EdgeS002G020082F00AtanP5 q11EdgeS002G020082F00AtanP6 q11EdgeS002G020082F00AtanP5_exact hBridge19
def q11EdgeS002G020082F00AtanSeries : QI := ⟨((379588668588051393384949065551300917829123694565797890385082475649636877311631439307096032136722443078874040345863345178441775976951010957508618485 : Rat) / (1001 * 2 ^ 481)), ((379588668593735648888055748648888250788343219672360155277775197641463725742198328059699821774706962324003817695858595902138820558470810847490987787 : Rat) / (1001 * 2 ^ 481))⟩
def q11EdgeS002G020082F00AtanShifted : QI := ⟨((379588668588051393384949065551300917829123694565797890385082475649636877311631439307096032136722443078874040345863345178441775976951010957508618485 : Rat) / (1001 * 2 ^ 481)), ((379588668593735648888055748648888250788343219672360155277775197641463725742198328059699821774706962324003817695858595902138820558470810847490987787 : Rat) / (1001 * 2 ^ 481))⟩
def q11EdgeS002G020082F00AtanPositive : QI := ⟨((900028315138397204302195324283621569920695757461516361742685792058097623517259655718010471779097550465485413948581873027461337780607983313847769526210847678702821 : Rat) / (95462799072265625 * 2 ^ 481)), ((900028315138939297153295805897376835652063756860395590297720066102125258104611173387540745287509947192335355339731470706123343411296181421106166012354882611403547 : Rat) / (95462799072265625 * 2 ^ 481))⟩
def q11EdgeS002G020082F00AtanValue : QI := ⟨((1660328109705 : Rat) / 1099511627776), ((1660328109707 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_013ce150a60baf10 : q11EdgeS002G020082F00AtanSeries.lo = N3.frac (379588668588051393384949065551300917829123694565797890385082475649636877311631439307096032136722443078874040345863345178441775976951010957508618485) (((1001 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS002G020082F00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_c8f5bcb2281dc71f : q11EdgeS002G020082F00AtanSeries.hi = N3.frac (379588668593735648888055748648888250788343219672360155277775197641463725742198328059699821774706962324003817695858595902138820558470810847490987787) (((1001 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS002G020082F00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G020082F00AtanSeries_exact : atser q11EdgeS002G020082F00AtanRatio = q11EdgeS002G020082F00AtanSeries := by
  refine q11Atser082_exact q11EdgeS002G020082F00AtanRatio q11EdgeS002G020082F00AtanDown q11EdgeS002G020082F00AtanUp q11EdgeS002G020082F00AtanH0 q11EdgeS002G020082F00AtanP6 q11EdgeS002G020082F00AtanSeries
    q11EdgeS002G020082F00AtanDown_exact q11EdgeS002G020082F00AtanUp_exact q11EdgeS002G020082F00AtanH0_exact q11EdgeS002G020082F00AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G020082F00AtanDown = N3.frac (8357869335) (137438953472) := rfl
  have hBridge5 : q11EdgeS002G020082F00AtanUp = N3.frac (66862954681) (1099511627776) := rfl
  have hBridge6 : q11EdgeS002G020082F00AtanH0 = N3.frac (184950125704169611412881620949597390063625385246998789847659405394412905423111891894327207896883684138514293500873) (((77 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_374afcd8bd22fced
  have hBridge7 : q11EdgeS002G020082F00AtanP6 = N3.frac (116184161065190515133173183698369618433643836078224355061991955776968194019725830091268441495678790451885451504150390625) (((1 * 2 ^ 444 : Nat) : Int)) := root158SharedFracBridge_3a52a6f14eeef0bf
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (137438953472 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 137438953471 rfl
  have hInt10 : (0 : Int) * 137438953472 ≤ (8357869335 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8357869335 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS002G020082F00AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((77 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt14 : (((77 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt15 : (8357869335 : Int) * (184950125704169611412881620949597390063625385246998789847659405394412905423111891894327207896883684138514293500873 : Int) * (((77 * 2 ^ 407 : Nat) : Int) : Int) = (1545788984127274476866589323719733607008808306283452586449861865870297202564082081537432431337533985723114506110136242429455 : Int) * 137438953472 * ((77 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS002G020082F00AtanDown * q11EdgeS002G020082F00AtanH0) = N3.frac (1545788984127274476866589323719733607008808306283452586449861865870297202564082081537432431337533985723114506110136242429455) (((77 * 2 ^ 407 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (8357869335 : Int) * (116184161065190515133173183698369618433643836078224355061991955776968194019725830091268441495678790451885451504150390625 : Int) * (((1 * 2 ^ 481 : Nat) : Int) : Int) = (971052036979456742364401593276925323402202549869957998422774591204998568067796900427232758429975297727704208059168175032958984375 : Int) * 137438953472 * ((1 * 2 ^ 444 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS002G020082F00AtanDown * q11EdgeS002G020082F00AtanP6) = N3.frac (971052036979456742364401593276925323402202549869957998422774591204998568067796900427232758429975297727704208059168175032958984375) (((1 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (971052036979456742364401593276925323402202549869957998422774591204998568067796900427232758429975297727704208059168175032958984375 : Int) * 1 * (((13 * 2 ^ 481 : Nat) : Int) : Int) = (971052036979456742364401593276925323402202549869957998422774591204998568067796900427232758429975297727704208059168175032958984375 : Int) * ((1 * 2 ^ 481 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS002G020082F00AtanDown * q11EdgeS002G020082F00AtanP6) / (13 : Rat)) = N3.frac (971052036979456742364401593276925323402202549869957998422774591204998568067796900427232758429975297727704208059168175032958984375) (((13 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((77 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt30 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((1001 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt32 : ((1545788984127274476866589323719733607008808306283452586449861865870297202564082081537432431337533985723114506110136242429455 : Int) * ((13 * 2 ^ 481 : Nat) : Int) - (971052036979456742364401593276925323402202549869957998422774591204998568067796900427232758429975297727704208059168175032958984375 : Int) * ((77 * 2 ^ 407 : Nat) : Int)) * (((1001 * 2 ^ 481 : Nat) : Int) : Int) = (379588668588051393384949065551300917829123694565797890385082475649636877311631439307096032136722443078874040345863345178441775976951010957508618485 : Int) * ((77 * 2 ^ 407 : Nat) : Int) * ((13 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS002G020082F00AtanDown * q11EdgeS002G020082F00AtanH0) - ((q11EdgeS002G020082F00AtanDown * q11EdgeS002G020082F00AtanP6) / (13 : Rat))) = N3.frac (379588668588051393384949065551300917829123694565797890385082475649636877311631439307096032136722443078874040345863345178441775976951010957508618485) (((1001 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((77 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt35 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((1001 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt37 : ((1545788984127274476866589323719733607008808306283452586449861865870297202564082081537432431337533985723114506110136242429455 : Int) * ((13 * 2 ^ 481 : Nat) : Int) + (971052036979456742364401593276925323402202549869957998422774591204998568067796900427232758429975297727704208059168175032958984375 : Int) * ((77 * 2 ^ 407 : Nat) : Int)) * (((1001 * 2 ^ 481 : Nat) : Int) : Int) = (379588668588051542926962760387639241946969059212297694324275155623168634418918484876875514577445108872718838562059195244889817088849966033192212235 : Int) * ((77 * 2 ^ 407 : Nat) : Int) * ((13 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS002G020082F00AtanDown * q11EdgeS002G020082F00AtanH0) + ((q11EdgeS002G020082F00AtanDown * q11EdgeS002G020082F00AtanP6) / (13 : Rat))) = N3.frac (379588668588051542926962760387639241946969059212297694324275155623168634418918484876875514577445108872718838562059195244889817088849966033192212235) (((1001 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((66862954681 : Int) * 137438953472 - (8357869335 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 137438953472 := rfl
  have hBridge43 : (q11EdgeS002G020082F00AtanUp - q11EdgeS002G020082F00AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((1001 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((1001 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt47 : ((379588668588051542926962760387639241946969059212297694324275155623168634418918484876875514577445108872718838562059195244889817088849966033192212235 : Int) * 1099511627776 + (1 : Int) * ((1001 * 2 ^ 481 : Nat) : Int)) * (((1001 * 2 ^ 481 : Nat) : Int) : Int) = (379588668593735648888055748648888250788343219672360155277775197641463725742198328059699821774706962324003817695858595902138820558470810847490987787 : Int) * ((1001 * 2 ^ 481 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS002G020082F00AtanDown * q11EdgeS002G020082F00AtanH0) + ((q11EdgeS002G020082F00AtanDown * q11EdgeS002G020082F00AtanP6) / (13 : Rat))) + (q11EdgeS002G020082F00AtanUp - q11EdgeS002G020082F00AtanDown)) = N3.frac (379588668593735648888055748648888250788343219672360155277775197641463725742198328059699821774706962324003817695858595902138820558470810847490987787) (((1001 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS002G020082F00AtanSeries.lo = N3.frac (379588668588051393384949065551300917829123694565797890385082475649636877311631439307096032136722443078874040345863345178441775976951010957508618485) (((1001 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_013ce150a60baf10
  have hBridge52 : q11EdgeS002G020082F00AtanSeries.hi = N3.frac (379588668593735648888055748648888250788343219672360155277775197641463725742198328059699821774706962324003817695858595902138820558470810847490987787) (((1001 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_c8f5bcb2281dc71f
  have hInt53 : (((1001 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt54 : (((1001 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt55 : (379588668588051393384949065551300917829123694565797890385082475649636877311631439307096032136722443078874040345863345178441775976951010957508618485 : Int) * ((1001 * 2 ^ 481 : Nat) : Int) = (379588668588051393384949065551300917829123694565797890385082475649636877311631439307096032136722443078874040345863345178441775976951010957508618485 : Int) * ((1001 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS002G020082F00AtanDown * q11EdgeS002G020082F00AtanH0) - ((q11EdgeS002G020082F00AtanDown * q11EdgeS002G020082F00AtanP6) / (13 : Rat))) = q11EdgeS002G020082F00AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((1001 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt58 : (((1001 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt59 : (379588668593735648888055748648888250788343219672360155277775197641463725742198328059699821774706962324003817695858595902138820558470810847490987787 : Int) * ((1001 * 2 ^ 481 : Nat) : Int) = (379588668593735648888055748648888250788343219672360155277775197641463725742198328059699821774706962324003817695858595902138820558470810847490987787 : Int) * ((1001 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS002G020082F00AtanDown * q11EdgeS002G020082F00AtanH0) + ((q11EdgeS002G020082F00AtanDown * q11EdgeS002G020082F00AtanP6) / (13 : Rat))) + (q11EdgeS002G020082F00AtanUp - q11EdgeS002G020082F00AtanDown)) = q11EdgeS002G020082F00AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_a85fbc3eac3fc26f : q11EdgeS002G020082F00AtanShifted.lo = N3.frac (379588668588051393384949065551300917829123694565797890385082475649636877311631439307096032136722443078874040345863345178441775976951010957508618485) (((1001 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS002G020082F00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_14d4b07141d81239 : q11EdgeS002G020082F00AtanShifted.hi = N3.frac (379588668593735648888055748648888250788343219672360155277775197641463725742198328059699821774706962324003817695858595902138820558470810847490987787) (((1001 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS002G020082F00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G020082F00AtanShifted_exact : atanS q11EdgeS002G020082F00AtanReduced = q11EdgeS002G020082F00AtanShifted := by
  refine q11AtanS082_exact q11EdgeS002G020082F00AtanReduced q11EdgeS002G020082F00AtanRatio q11EdgeS002G020082F00AtanIndex q11EdgeS002G020082F00AtanSeries q11EdgeS002G020082F00AtanShifted
    q11EdgeS002G020082F00AtanIndex_exact q11EdgeS002G020082F00AtanRatio_exact q11EdgeS002G020082F00AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G020082F00AtanSeries.lo = N3.frac (379588668588051393384949065551300917829123694565797890385082475649636877311631439307096032136722443078874040345863345178441775976951010957508618485) (((1001 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_013ce150a60baf10
  have hBridge5 : q11EdgeS002G020082F00AtanSeries.hi = N3.frac (379588668593735648888055748648888250788343219672360155277775197641463725742198328059699821774706962324003817695858595902138820558470810847490987787) (((1001 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_c8f5bcb2281dc71f
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((1001 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt8 : (((1001 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt9 : ((0 : Int) * ((1001 * 2 ^ 481 : Nat) : Int) + (379588668588051393384949065551300917829123694565797890385082475649636877311631439307096032136722443078874040345863345178441775976951010957508618485 : Int) * 1) * (((1001 * 2 ^ 481 : Nat) : Int) : Int) = (379588668588051393384949065551300917829123694565797890385082475649636877311631439307096032136722443078874040345863345178441775976951010957508618485 : Int) * 1 * ((1001 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS002G020082F00AtanSeries.lo) = N3.frac (379588668588051393384949065551300917829123694565797890385082475649636877311631439307096032136722443078874040345863345178441775976951010957508618485) (((1001 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1001 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt13 : (((1001 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt14 : ((0 : Int) * ((1001 * 2 ^ 481 : Nat) : Int) + (379588668593735648888055748648888250788343219672360155277775197641463725742198328059699821774706962324003817695858595902138820558470810847490987787 : Int) * 1) * (((1001 * 2 ^ 481 : Nat) : Int) : Int) = (379588668593735648888055748648888250788343219672360155277775197641463725742198328059699821774706962324003817695858595902138820558470810847490987787 : Int) * 1 * ((1001 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS002G020082F00AtanSeries.hi) = N3.frac (379588668593735648888055748648888250788343219672360155277775197641463725742198328059699821774706962324003817695858595902138820558470810847490987787) (((1001 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS002G020082F00AtanShifted.lo = N3.frac (379588668588051393384949065551300917829123694565797890385082475649636877311631439307096032136722443078874040345863345178441775976951010957508618485) (((1001 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_a85fbc3eac3fc26f
  have hBridge17 : q11EdgeS002G020082F00AtanShifted.hi = N3.frac (379588668593735648888055748648888250788343219672360155277775197641463725742198328059699821774706962324003817695858595902138820558470810847490987787) (((1001 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_14d4b07141d81239
  have hInt18 : (((1001 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt19 : (((1001 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt20 : (379588668588051393384949065551300917829123694565797890385082475649636877311631439307096032136722443078874040345863345178441775976951010957508618485 : Int) * ((1001 * 2 ^ 481 : Nat) : Int) = (379588668588051393384949065551300917829123694565797890385082475649636877311631439307096032136722443078874040345863345178441775976951010957508618485 : Int) * ((1001 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS002G020082F00AtanSeries.lo) = q11EdgeS002G020082F00AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((1001 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt23 : (((1001 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt24 : (379588668593735648888055748648888250788343219672360155277775197641463725742198328059699821774706962324003817695858595902138820558470810847490987787 : Int) * ((1001 * 2 ^ 481 : Nat) : Int) = (379588668593735648888055748648888250788343219672360155277775197641463725742198328059699821774706962324003817695858595902138820558470810847490987787 : Int) * ((1001 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS002G020082F00AtanSeries.hi) = q11EdgeS002G020082F00AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS002G020082F00AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_01af319dd8f0020c : q11EdgeS002G020082F00AtanPositive.lo = N3.frac (900028315138397204302195324283621569920695757461516361742685792058097623517259655718010471779097550465485413948581873027461337780607983313847769526210847678702821) (((95462799072265625 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS002G020082F00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_463f3d4a2c95de8f : q11EdgeS002G020082F00AtanPositive.hi = N3.frac (900028315138939297153295805897376835652063756860395590297720066102125258104611173387540745287509947192335355339731470706123343411296181421106166012354882611403547) (((95462799072265625 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS002G020082F00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G020082F00AtanPositive_exact : atanP q11EdgeS002G020082F00AtanMagnitude = q11EdgeS002G020082F00AtanPositive := by
  refine q11AtanP082_exact q11EdgeS002G020082F00AtanMagnitude q11EdgeS002G020082F00AtanReduced q11EdgeS002G020082F00AtanShifted q11EdgeS002G020082F00AtanPositive
    q11EdgeS002G020082F00AtanReduced_exact q11EdgeS002G020082F00AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G020082F00AtanMagnitude = N3.frac (3635608341703547570661) (221086807675000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (221086807675000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 221086807674999999999 rfl
  have hInt7 : (1 : Int) * 221086807675000000000 < (3635608341703547570661 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3414521534028547570660 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS002G020082F00AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS002G020082F00AtanShifted.lo = N3.frac (379588668588051393384949065551300917829123694565797890385082475649636877311631439307096032136722443078874040345863345178441775976951010957508618485) (((1001 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_a85fbc3eac3fc26f
  have hBridge24 : q11EdgeS002G020082F00AtanShifted.hi = N3.frac (379588668593735648888055748648888250788343219672360155277775197641463725742198328059699821774706962324003817695858595902138820558470810847490987787) (((1001 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_14d4b07141d81239
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((1001 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt32 : (((95462799072265625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt33 : ((157079632679489661923 : Int) * ((1001 * 2 ^ 481 : Nat) : Int) - (379588668593735648888055748648888250788343219672360155277775197641463725742198328059699821774706962324003817695858595902138820558470810847490987787 : Int) * 100000000000000000000) * (((95462799072265625 * 2 ^ 481 : Nat) : Int) : Int) = (900028315138397204302195324283621569920695757461516361742685792058097623517259655718010471779097550465485413948581873027461337780607983313847769526210847678702821 : Int) * 100000000000000000000 * ((1001 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G020082F00AtanShifted.hi) = N3.frac (900028315138397204302195324283621569920695757461516361742685792058097623517259655718010471779097550465485413948581873027461337780607983313847769526210847678702821) (((95462799072265625 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((1001 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt42 : (((95462799072265625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt43 : ((314159265358979323847 : Int) * ((1001 * 2 ^ 481 : Nat) : Int) - (379588668588051393384949065551300917829123694565797890385082475649636877311631439307096032136722443078874040345863345178441775976951010957508618485 : Int) * 200000000000000000000) * (((95462799072265625 * 2 ^ 481 : Nat) : Int) : Int) = (900028315138939297153295805897376835652063756860395590297720066102125258104611173387540745287509947192335355339731470706123343411296181421106166012354882611403547 : Int) * 200000000000000000000 * ((1001 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G020082F00AtanShifted.lo) = N3.frac (900028315138939297153295805897376835652063756860395590297720066102125258104611173387540745287509947192335355339731470706123343411296181421106166012354882611403547) (((95462799072265625 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS002G020082F00AtanPositive.lo = N3.frac (900028315138397204302195324283621569920695757461516361742685792058097623517259655718010471779097550465485413948581873027461337780607983313847769526210847678702821) (((95462799072265625 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_01af319dd8f0020c
  have hBridge46 : q11EdgeS002G020082F00AtanPositive.hi = N3.frac (900028315138939297153295805897376835652063756860395590297720066102125258104611173387540745287509947192335355339731470706123343411296181421106166012354882611403547) (((95462799072265625 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_463f3d4a2c95de8f
  have hInt47 : (((95462799072265625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt48 : (((95462799072265625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt49 : (900028315138397204302195324283621569920695757461516361742685792058097623517259655718010471779097550465485413948581873027461337780607983313847769526210847678702821 : Int) * ((95462799072265625 * 2 ^ 481 : Nat) : Int) = (900028315138397204302195324283621569920695757461516361742685792058097623517259655718010471779097550465485413948581873027461337780607983313847769526210847678702821 : Int) * ((95462799072265625 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G020082F00AtanShifted.hi) = q11EdgeS002G020082F00AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((95462799072265625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt52 : (((95462799072265625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt53 : (900028315138939297153295805897376835652063756860395590297720066102125258104611173387540745287509947192335355339731470706123343411296181421106166012354882611403547 : Int) * ((95462799072265625 * 2 ^ 481 : Nat) : Int) = (900028315138939297153295805897376835652063756860395590297720066102125258104611173387540745287509947192335355339731470706123343411296181421106166012354882611403547 : Int) * ((95462799072265625 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G020082F00AtanShifted.lo) = q11EdgeS002G020082F00AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS002G020082F00AtanValue_exact : atanI q11EdgeS002G020082F00AtanArgument = q11EdgeS002G020082F00AtanValue := by
  refine q11AtanI082_exact q11EdgeS002G020082F00AtanArgument q11EdgeS002G020082F00AtanMagnitude q11EdgeS002G020082F00AtanPositive q11EdgeS002G020082F00AtanValue
    q11EdgeS002G020082F00AtanMagnitude_exact q11EdgeS002G020082F00AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G020082F00AtanArgument = N3.frac (3635608341703547570661) (221086807675000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (221086807675000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 221086807674999999999 rfl
  have hInt7 : (0 : Int) * 221086807675000000000 ≤ (3635608341703547570661 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3635608341703547570661 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS002G020082F00AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G020082F00AtanPositive.lo = N3.frac (900028315138397204302195324283621569920695757461516361742685792058097623517259655718010471779097550465485413948581873027461337780607983313847769526210847678702821) (((95462799072265625 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_01af319dd8f0020c
  have hBridge10 : q11EdgeS002G020082F00AtanPositive.hi = N3.frac (900028315138939297153295805897376835652063756860395590297720066102125258104611173387540745287509947192335355339731470706123343411296181421106166012354882611403547) (((95462799072265625 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_463f3d4a2c95de8f
  have hInt11 : 0 < ((95462799072265625 * 2 ^ 481) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt12 : (1660328109705 : Int) * ((95462799072265625 * 2 ^ 481 : Nat) : Int) ≤ (900028315138397204302195324283621569920695757461516361742685792058097623517259655718010471779097550465485413948581873027461337780607983313847769526210847678702821 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 121256642291023652494841660023851408904488215696949092763423925057923641317606491230853900527590834523007846278164240825078226855862534370561428599329765873156096 rfl
  have hInt13 : (900028315138397204302195324283621569920695757461516361742685792058097623517259655718010471779097550465485413948581873027461337780607983313847769526210847678702821 : Int) * 1099511627776 < ((1660328109705 : Int)+1) * ((95462799072265625 * 2 ^ 481 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 474765066934880473407902409461423758952557289980776913174155442882024843209711583136750623925868993497276188079388865391036470343952752950833771400670234126843903 rfl
  have hBridge14 : (rdn q11EdgeS002G020082F00AtanPositive.lo) = N3.frac (1660328109705) 1099511627776 := root129_rdn_cert (1660328109705 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((95462799072265625 * 2 ^ 481) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt16 : ((1660328109707 : Int)-1) * ((95462799072265625 * 2 ^ 481 : Nat) : Int) < (900028315138939297153295805897376835652063756860395590297720066102125258104611173387540745287509947192335355339731470706123343411296181421106166012354882611403547 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 121272326184342858669709126926436403385732808600098140445135353383760410319545479408254130710404510375815875513783927331821729680089008172992707045711621990121471 rfl
  have hInt17 : (900028315138939297153295805897376835652063756860395590297720066102125258104611173387540745287509947192335355339731470706123343411296181421106166012354882611403547 : Int) * 1099511627776 ≤ (1660328109707 : Int) * ((95462799072265625 * 2 ^ 481 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 474749383041561267233034942558838764471312697077627865492444014556188074207772594959350393743055317644468158843769178884292967519726279148402492954288378009878528 rfl
  have hBridge18 : (rup q11EdgeS002G020082F00AtanPositive.hi) = N3.frac (1660328109707) 1099511627776 := root129_rup_cert (1660328109707 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS002G020082F00AtanValue.lo = N3.frac (1660328109705) (1099511627776) := rfl
  have hBridge20 : q11EdgeS002G020082F00AtanValue.hi = N3.frac (1660328109707) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1660328109705 : Int) * 1099511627776 = (1660328109705 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS002G020082F00AtanPositive.lo) = q11EdgeS002G020082F00AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1660328109707 : Int) * 1099511627776 = (1660328109707 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS002G020082F00AtanPositive.hi) = q11EdgeS002G020082F00AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS002G020082F00 : EV := ⟨⟨((30867597559 : Rat) / 68719476736), ((123470390237 : Rat) / 274877906944)⟩, ⟨((2338729184023 : Rat) / 2199023255552), ((2338729184025 : Rat) / 2199023255552)⟩, ⟨((1660328109705 : Rat) / 1099511627776), ((1660328109707 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS002G020082F00AtU_exact : edge q11EdgeS002G020082F00U q11EdgeS002G020082Y = q11EdgeS002G020082F00 := by
  refine q11Edge082_exact q11EdgeS002G020082F00U q11EdgeS002G020082Y q11EdgeS002G020082F00LogArgument q11EdgeS002G020082F00AtanArgument q11EdgeS002G020082F00LogValue q11EdgeS002G020082F00AtanValue q11EdgeS002G020082F00
    q11EdgeS002G020082F00LogArgument_exact q11EdgeS002G020082F00AtanArgument_exact q11EdgeS002G020082F00LogValue_exact q11EdgeS002G020082F00AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G020082F00U = N3.frac (3635608341703547570661) (1257456665819175445000) := rfl
  have hBridge5 : q11EdgeS002G020082Y = N3.frac (44217361535000000) (251491333163835089) := rfl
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
  have hInt17 : 0 < (1257456665819175445000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1257456665819175444999 rfl
  have hInt18 : (0 : Int) * 1257456665819175445000 ≤ (3635608341703547570661 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3635608341703547570661 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS002G020082F00U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (251491333163835089 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 251491333163835088 rfl
  have hInt22 : (0 : Int) * 251491333163835089 ≤ (44217361535000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 44217361535000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS002G020082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS002G020082F00LogValue.lo = N3.frac (2338729184023) (1099511627776) := rfl
  have hBridge25 : q11EdgeS002G020082F00LogValue.hi = N3.frac (2338729184025) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (2338729184023 : Int) * (2199023255552 : Int) = (2338729184023 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G020082F00LogValue.lo) = N3.frac (2338729184023) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (2338729184025 : Int) * (2199023255552 : Int) = (2338729184025 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G020082F00LogValue.hi) = N3.frac (2338729184025) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS002G020082F00AtanValue.lo = N3.frac (1660328109705) (1099511627776) := rfl
  have hBridge37 : q11EdgeS002G020082F00AtanValue.hi = N3.frac (1660328109707) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((2338729184023 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (139705928471 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G020082F00LogValue.lo) - (1 : Rat)) = N3.frac (139705928471) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (1257456665819175445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (2765176450985246508012158320640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3635608341703547570661 : Int) * (139705928471 : Int) * (2765176450985246508012158320640000 : Int) = (507916038934606743193711484189331 : Int) * 1257456665819175445000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS002G020082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G020082F00LogValue.lo) - (1 : Rat))) = N3.frac (507916038934606743193711484189331) (2765176450985246508012158320640000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (251491333163835089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (4320588204664447668768997376 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (44217361535000000 : Int) * (1660328109705 : Int) * (4320588204664447668768997376 : Int) = (1147114504586705112455859375 : Int) * 251491333163835089 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS002G020082Y * q11EdgeS002G020082F00AtanValue.lo) = N3.frac (1147114504586705112455859375) (4320588204664447668768997376) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (2765176450985246508012158320640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (4320588204664447668768997376 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (2765176450985246508012158320640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((507916038934606743193711484189331 : Int) * 4320588204664447668768997376 + (1147114504586705112455859375 : Int) * 2765176450985246508012158320640000) * (2765176450985246508012158320640000 : Int) = (1242069321870098015165461484189331 : Int) * 2765176450985246508012158320640000 * 4320588204664447668768997376 := rfl
  have hBridge57 : ((q11EdgeS002G020082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G020082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS002G020082Y * q11EdgeS002G020082F00AtanValue.lo)) = N3.frac (1242069321870098015165461484189331) (2765176450985246508012158320640000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((2338729184025 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (139705928473 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G020082F00LogValue.hi) - (1 : Rat)) = N3.frac (139705928473) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (1257456665819175445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (2765176450985246508012158320640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (3635608341703547570661 : Int) * (139705928473 : Int) * (2765176450985246508012158320640000 : Int) = (507916038941877959877118579330653 : Int) * 1257456665819175445000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS002G020082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G020082F00LogValue.hi) - (1 : Rat))) = N3.frac (507916038941877959877118579330653) (2765176450985246508012158320640000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (251491333163835089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (4320588204664447668768997376 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (44217361535000000 : Int) * (1660328109707 : Int) * (4320588204664447668768997376 : Int) = (1147114504588086905003828125 : Int) * 251491333163835089 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS002G020082Y * q11EdgeS002G020082F00AtanValue.hi) = N3.frac (1147114504588086905003828125) (4320588204664447668768997376) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (2765176450985246508012158320640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (4320588204664447668768997376 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (2765176450985246508012158320640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((507916038941877959877118579330653 : Int) * 4320588204664447668768997376 + (1147114504588086905003828125 : Int) * 2765176450985246508012158320640000) * (2765176450985246508012158320640000 : Int) = (1242069321878253579079568579330653 : Int) * 2765176450985246508012158320640000 * 4320588204664447668768997376 := rfl
  have hBridge77 : ((q11EdgeS002G020082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G020082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS002G020082Y * q11EdgeS002G020082F00AtanValue.hi)) = N3.frac (1242069321878253579079568579330653) (2765176450985246508012158320640000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (2765176450985246508012158320640000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (493881560944 : Int) * 2765176450985246508012158320640000 ≤ (1242069321870098015165461484189331 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1840292983573336527103362498297856 rfl
  have hInt80 : (1242069321870098015165461484189331 : Int) * 1099511627776 < ((493881560944 : Int)+1) * 2765176450985246508012158320640000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 924883467411909980908795822342143 rfl
  have hBridge81 : (rdn ((q11EdgeS002G020082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G020082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS002G020082Y * q11EdgeS002G020082F00AtanValue.lo))) = N3.frac (493881560944) 1099511627776 := root129_rdn_cert (493881560944 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (2765176450985246508012158320640000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((493881560948 : Int)-1) * 2765176450985246508012158320640000 < (1242069321878253579079568579330653 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2511900985248695031492740516937727 rfl
  have hInt84 : (1242069321878253579079568579330653 : Int) * 1099511627776 ≤ (493881560948 : Int) * 2765176450985246508012158320640000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 253275465736551476519417803702272 rfl
  have hBridge85 : (rup ((q11EdgeS002G020082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G020082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS002G020082Y * q11EdgeS002G020082F00AtanValue.hi))) = N3.frac (493881560948) 1099511627776 := root129_rup_cert (493881560948 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS002G020082F00.g.lo = N3.frac (30867597559) (68719476736) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (493881560944 : Int) * 68719476736 = (30867597559 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS002G020082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G020082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS002G020082Y * q11EdgeS002G020082F00AtanValue.lo))) = q11EdgeS002G020082F00.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS002G020082F00.g.hi = N3.frac (123470390237) (274877906944) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (493881560948 : Int) * 274877906944 = (123470390237 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS002G020082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G020082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS002G020082Y * q11EdgeS002G020082F00AtanValue.hi))) = q11EdgeS002G020082F00.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS002G020082F00.l.lo = N3.frac (2338729184023) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (2338729184023 : Int) * 2199023255552 = (2338729184023 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G020082F00LogValue.lo) = q11EdgeS002G020082F00.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS002G020082F00.l.hi = N3.frac (2338729184025) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (2338729184025 : Int) * 2199023255552 = (2338729184025 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G020082F00LogValue.hi) = q11EdgeS002G020082F00.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS002G020082F00.a.lo = N3.frac (1660328109705) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1660328109705 : Int) * 1099511627776 = (1660328109705 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS002G020082F00AtanValue.lo = q11EdgeS002G020082F00.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS002G020082F00.a.hi = N3.frac (1660328109707) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1660328109707 : Int) * 1099511627776 = (1660328109707 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS002G020082F00AtanValue.hi = q11EdgeS002G020082F00.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS002G020082F00_exact : edge (q11EdgeS002G020082X + frequencyEdge 0) q11EdgeS002G020082Y = q11EdgeS002G020082F00 := by
  rw [q11EdgeS002G020082F00U_exact]
  exact q11EdgeS002G020082F00AtU_exact

end Li2Lean.P0.Q11Data
end
