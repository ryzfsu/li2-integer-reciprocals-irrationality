/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S000G017.Coordinates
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
def q11EdgeS000G017082P08U : Rat := ((1445184638845749231239 : Rat) / 1250225225792208805000)
def q11EdgeS000G017082P08LogArgument : Rat := ((2090035023576871380764741775105359493475121 : Rat) / 1563063115207179488583807040719528025000000)
def q11EdgeS000G017082P08AtanArgument : Rat := ((1445184638845749231239 : Rat) / 38423732525000000000)
theorem q11EdgeS000G017082P08U_exact : q11EdgeS000G017082X - pinnedEdge 8 = q11EdgeS000G017082P08U := by
  have hBridge1 : q11EdgeS000G017082X = N3.frac (3007966171086010237489) (1250225225792208805000) := rfl
  have hBridge2 : pinnedEdge 8 = N3.frac (40) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1250225225792208805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1250225225792208805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((3007966171086010237489 : Int) * 32 - (40 : Int) * 1250225225792208805000) * (1250225225792208805000 : Int) = (1445184638845749231239 : Int) * 1250225225792208805000 * 32 := rfl
  have hBridge7 : (q11EdgeS000G017082X - pinnedEdge 8) = N3.frac (1445184638845749231239) (1250225225792208805000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS000G017082P08U = N3.frac (1445184638845749231239) (1250225225792208805000) := rfl
  have hInt9 : (1250225225792208805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1250225225792208805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1445184638845749231239 : Int) * 1250225225792208805000 = (1445184638845749231239 : Int) * 1250225225792208805000 := rfl
  have hBridge12 : (q11EdgeS000G017082X - pinnedEdge 8) = q11EdgeS000G017082P08U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS000G017082P08LogArgument_exact : q11EdgeS000G017082P08U ^ 2 + q11EdgeS000G017082Y ^ 2 = q11EdgeS000G017082P08LogArgument := by
  have hBridge1 : q11EdgeS000G017082P08U = N3.frac (1445184638845749231239) (1250225225792208805000) := rfl
  have hInt2 : (1250225225792208805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1250225225792208805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1563063115207179488583807040719528025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1445184638845749231239 : Int) * (1445184638845749231239 : Int) * (1563063115207179488583807040719528025000000 : Int) = (2088558640355718637889116775105359493475121 : Int) * 1250225225792208805000 * 1250225225792208805000 := rfl
  have hBridge6 : (q11EdgeS000G017082P08U * q11EdgeS000G017082P08U) = N3.frac (2088558640355718637889116775105359493475121) (1563063115207179488583807040719528025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G017082P08U ^ 2) = (q11EdgeS000G017082P08U * q11EdgeS000G017082P08U) := pow_two q11EdgeS000G017082P08U
  have hBridge8 : (q11EdgeS000G017082P08U ^ 2) = N3.frac (2088558640355718637889116775105359493475121) (1563063115207179488583807040719528025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G017082Y = N3.frac (7684746505000000) (250045045158441761) := rfl
  have hInt10 : (250045045158441761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (250045045158441761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (62522524608287179543352281628781121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (7684746505000000 : Int) * (7684746505000000 : Int) * (62522524608287179543352281628781121 : Int) = (59055328846109715025000000000000 : Int) * 250045045158441761 * 250045045158441761 := rfl
  have hBridge14 : (q11EdgeS000G017082Y * q11EdgeS000G017082Y) = N3.frac (59055328846109715025000000000000) (62522524608287179543352281628781121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS000G017082Y ^ 2) = (q11EdgeS000G017082Y * q11EdgeS000G017082Y) := pow_two q11EdgeS000G017082Y
  have hBridge16 : (q11EdgeS000G017082Y ^ 2) = N3.frac (59055328846109715025000000000000) (62522524608287179543352281628781121) := hBridge15.trans hBridge14
  have hInt17 : (1563063115207179488583807040719528025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (62522524608287179543352281628781121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1563063115207179488583807040719528025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((2088558640355718637889116775105359493475121 : Int) * 62522524608287179543352281628781121 + (59055328846109715025000000000000 : Int) * 1563063115207179488583807040719528025000000) * (1563063115207179488583807040719528025000000 : Int) = (2090035023576871380764741775105359493475121 : Int) * 1563063115207179488583807040719528025000000 * 62522524608287179543352281628781121 := rfl
  have hBridge21 : ((q11EdgeS000G017082P08U ^ 2) + (q11EdgeS000G017082Y ^ 2)) = N3.frac (2090035023576871380764741775105359493475121) (1563063115207179488583807040719528025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS000G017082P08LogArgument = N3.frac (2090035023576871380764741775105359493475121) (1563063115207179488583807040719528025000000) := rfl
  have hInt23 : (1563063115207179488583807040719528025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1563063115207179488583807040719528025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2090035023576871380764741775105359493475121 : Int) * 1563063115207179488583807040719528025000000 = (2090035023576871380764741775105359493475121 : Int) * 1563063115207179488583807040719528025000000 := rfl
  have hBridge26 : ((q11EdgeS000G017082P08U ^ 2) + (q11EdgeS000G017082Y ^ 2)) = q11EdgeS000G017082P08LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS000G017082P08AtanArgument_exact : q11EdgeS000G017082P08U / q11EdgeS000G017082Y = q11EdgeS000G017082P08AtanArgument := by
  have hBridge1 : q11EdgeS000G017082P08U = N3.frac (1445184638845749231239) (1250225225792208805000) := rfl
  have hBridge2 : q11EdgeS000G017082Y = N3.frac (7684746505000000) (250045045158441761) := rfl
  have hInt3 : (1250225225792208805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (250045045158441761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (38423732525000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (7684746505000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1445184638845749231239 : Int) * 250045045158441761 * (38423732525000000000 : Int) = (1445184638845749231239 : Int) * 1250225225792208805000 * (7684746505000000 : Int) := rfl
  have hBridge8 : (q11EdgeS000G017082P08U / q11EdgeS000G017082Y) = N3.frac (1445184638845749231239) (38423732525000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS000G017082P08AtanArgument = N3.frac (1445184638845749231239) (38423732525000000000) := rfl
  have hInt10 : (38423732525000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (38423732525000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1445184638845749231239 : Int) * 38423732525000000000 = (1445184638845749231239 : Int) * 38423732525000000000 := rfl
  have hBridge13 : (q11EdgeS000G017082P08U / q11EdgeS000G017082Y) = q11EdgeS000G017082P08AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS000G017082P08LogK : Int := 1
def q11EdgeS000G017082P08LogDown : Rat := ((367550386885 : Rat) / 549755813888)
def q11EdgeS000G017082P08LogUp : Rat := ((735100773771 : Rat) / 1099511627776)
def q11EdgeS000G017082P08LogY : Rat := ((-182205427003 : Rat) / 917306200773)
theorem q11EdgeS000G017082P08LogK_exact : logRed q11EdgeS000G017082P08LogArgument = q11EdgeS000G017082P08LogK := by
  have hBridge1 : q11EdgeS000G017082P08LogArgument = N3.frac (2090035023576871380764741775105359493475121) (1563063115207179488583807040719528025000000) := rfl
  have hInt2 : (1563063115207179488583807040719528025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-30990417807033602876683763170724603028719 : Int) * 2090035023576871380764741775105359493475121 + (41438543320367043942554266569984768235643 : Int) * 1563063115207179488583807040719528025000000 = 1 := rfl
  have hBridge4 : q11EdgeS000G017082P08LogArgument.num = (2090035023576871380764741775105359493475121 : Int) ∧ q11EdgeS000G017082P08LogArgument.den = (1563063115207179488583807040719528025000000 : Nat) := N3.canonical hInt2 (-30990417807033602876683763170724603028719) (41438543320367043942554266569984768235643) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 140 ≤ 2090035023576871380764741775105359493475121 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (2090035023576871380764741775105359493475121 : Nat) < 2 ^ (140 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 2090035023576871380764741775105359493475121 = 140 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 140 ≤ 1563063115207179488583807040719528025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (1563063115207179488583807040719528025000000 : Nat) < 2 ^ (140 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 1563063115207179488583807040719528025000000 = 140 := N3.log2 hInt8 hInt9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : 0 ≤ (0 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 0 rfl
  have hInt13 : ((2 : Int) ^ 0) = 1 := rfl
  have hBridge14 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (0 : Int) = (1 : Rat) := hBridge14
  have hBridge16 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge15.trans hBridge11
  have hInt17 : (1563063115207179488583807040719528025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1563063115207179488583807040719528025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2090035023576871380764741775105359493475121 : Int) * 1 * (1563063115207179488583807040719528025000000 : Int) = (2090035023576871380764741775105359493475121 : Int) * 1563063115207179488583807040719528025000000 * (1 : Int) := rfl
  have hBridge22 : (q11EdgeS000G017082P08LogArgument / pow2z (0 : Int)) = N3.frac (2090035023576871380764741775105359493475121) (1563063115207179488583807040719528025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (1563063115207179488583807040719528025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1563063115207179488583807040719528024999999 rfl
  have hInt41 : (4 : Int) * 1563063115207179488583807040719528025000000 < (2090035023576871380764741775105359493475121 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 17852609901896187958997162437966380425362 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS000G017082P08LogArgument / pow2z (0 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (140 : Int) - 140 = 0 := rfl
  have he : (Nat.log2 q11EdgeS000G017082P08LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS000G017082P08LogArgument.den : Int) = 0 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 2090035023576871380764741775105359493475121 : Int) - (Nat.log2 1563063115207179488583807040719528025000000 : Int)) = 0
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS000G017082P08LogArgument (0) he hBridge42
theorem q11EdgeS000G017082P08LogDown_exact : rdn (q11EdgeS000G017082P08LogArgument / pow2z q11EdgeS000G017082P08LogK) = q11EdgeS000G017082P08LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G017082P08LogK = pow2z (1 : Int) := by simp only [q11EdgeS000G017082P08LogK]
  have hBridge8 : pow2z q11EdgeS000G017082P08LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G017082P08LogArgument = N3.frac (2090035023576871380764741775105359493475121) (1563063115207179488583807040719528025000000) := rfl
  have hInt10 : (1563063115207179488583807040719528025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3126126230414358977167614081439056050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2090035023576871380764741775105359493475121 : Int) * 1 * (3126126230414358977167614081439056050000000 : Int) = (2090035023576871380764741775105359493475121 : Int) * 1563063115207179488583807040719528025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS000G017082P08LogArgument / pow2z q11EdgeS000G017082P08LogK) = N3.frac (2090035023576871380764741775105359493475121) (3126126230414358977167614081439056050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (3126126230414358977167614081439056050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (735100773770 : Int) * 3126126230414358977167614081439056050000000 ≤ (2090035023576871380764741775105359493475121 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1567797895571050603803633119085333168560896 rfl
  have hInt18 : (2090035023576871380764741775105359493475121 : Int) * 1099511627776 < ((735100773770 : Int)+1) * 3126126230414358977167614081439056050000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1558328334843308373363980962353722881439103 rfl
  have hBridge19 : (rdn (q11EdgeS000G017082P08LogArgument / pow2z q11EdgeS000G017082P08LogK)) = N3.frac (735100773770) 1099511627776 := root129_rdn_cert (735100773770 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G017082P08LogDown = N3.frac (367550386885) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (735100773770 : Int) * 549755813888 = (367550386885 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS000G017082P08LogArgument / pow2z q11EdgeS000G017082P08LogK)) = q11EdgeS000G017082P08LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G017082P08LogUp_exact : rup (q11EdgeS000G017082P08LogArgument / pow2z q11EdgeS000G017082P08LogK) = q11EdgeS000G017082P08LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G017082P08LogK = pow2z (1 : Int) := by simp only [q11EdgeS000G017082P08LogK]
  have hBridge8 : pow2z q11EdgeS000G017082P08LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G017082P08LogArgument = N3.frac (2090035023576871380764741775105359493475121) (1563063115207179488583807040719528025000000) := rfl
  have hInt10 : (1563063115207179488583807040719528025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3126126230414358977167614081439056050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2090035023576871380764741775105359493475121 : Int) * 1 * (3126126230414358977167614081439056050000000 : Int) = (2090035023576871380764741775105359493475121 : Int) * 1563063115207179488583807040719528025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS000G017082P08LogArgument / pow2z q11EdgeS000G017082P08LogK) = N3.frac (2090035023576871380764741775105359493475121) (3126126230414358977167614081439056050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (3126126230414358977167614081439056050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((735100773771 : Int)-1) * 3126126230414358977167614081439056050000000 < (2090035023576871380764741775105359493475121 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1567797895571050603803633119085333168560895 rfl
  have hInt18 : (2090035023576871380764741775105359493475121 : Int) * 1099511627776 ≤ (735100773771 : Int) * 3126126230414358977167614081439056050000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1558328334843308373363980962353722881439104 rfl
  have hBridge19 : (rup (q11EdgeS000G017082P08LogArgument / pow2z q11EdgeS000G017082P08LogK)) = N3.frac (735100773771) 1099511627776 := root129_rup_cert (735100773771 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G017082P08LogUp = N3.frac (735100773771) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (735100773771 : Int) * 1099511627776 = (735100773771 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS000G017082P08LogArgument / pow2z q11EdgeS000G017082P08LogK)) = q11EdgeS000G017082P08LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G017082P08LogY_exact : logCoordinate q11EdgeS000G017082P08LogDown = q11EdgeS000G017082P08LogY := by
  have hBridge1 : q11EdgeS000G017082P08LogDown = N3.frac (367550386885) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((367550386885 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-182205427003 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS000G017082P08LogDown - (1 : Rat)) = N3.frac (-182205427003) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((367550386885 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (917306200773 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS000G017082P08LogDown + (1 : Rat)) = N3.frac (917306200773) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (917306200773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (917306200773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-182205427003 : Int) * 549755813888 * (917306200773 : Int) = (-182205427003 : Int) * 549755813888 * (917306200773 : Int) := rfl
  have hBridge19 : ((q11EdgeS000G017082P08LogDown - (1 : Rat)) / (q11EdgeS000G017082P08LogDown + (1 : Rat))) = N3.frac (-182205427003) (917306200773) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS000G017082P08LogDown = ((q11EdgeS000G017082P08LogDown - (1 : Rat)) / (q11EdgeS000G017082P08LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS000G017082P08LogDown = N3.frac (-182205427003) (917306200773) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS000G017082P08LogY = N3.frac (-182205427003) (917306200773) := rfl
  have hInt23 : (917306200773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (917306200773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-182205427003 : Int) * 917306200773 = (-182205427003 : Int) * 917306200773 := rfl
  have hBridge26 : logCoordinate q11EdgeS000G017082P08LogDown = q11EdgeS000G017082P08LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS000G017082P08LogH0 : Rat := ((164594641127547462560388261114568092998724112600795392316875847313720433537357948429764018101152976357993131986167114702508 : Rat) / 162406729956253855549355911736771477502379231116639985869348705995475970165764625239465574657741339138339963814739534479865)
def q11EdgeS000G017082P08LogH1 : Rat := ((65903285945931944159581182717355757853210754577427754170801642219529067419614890408256902167427627 : Rat) / 193008023551521122545003369525271743260616727284060545152739519962940325619354683845526093660153185)
def q11EdgeS000G017082P08LogH2 : Rat := ((47208852824913047939436791075734565180810023730176320990458151244375185248 : Rat) / 229375329244661342550460863377441170125126308530892943950150043860058752265)
def q11EdgeS000G017082P08LogH3 : Rat := ((8035147461407178892430764654267072046637965780551 : Rat) / 54519020191979104267988267352843777057740452949757)
def q11EdgeS000G017082P08LogH4 : Rat := ((1061638520489628810870100 : Rat) / 9255957325742549243772819)
def q11EdgeS000G017082P08LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G017082P08LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G017082P08LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G017082P08LogP1 : Rat := ((33198817629345561562009 : Rat) / 841450665976595385797529)
def q11EdgeS000G017082P08LogP2 : Rat := ((1102161491986545652194577744506460099952116081 : Rat) / 708039223272455899584263212374594507243382505841)
def q11EdgeS000G017082P08LogP3 : Rat := ((36590458370548738675647690814516671394867253876687879448055247566729 : Rat) / 595780075960159331299898346434912130195133268911410244026363750285866889)
def q11EdgeS000G017082P08LogP4 : Rat := ((1214759954418008335897958781865339005465957270575785861425555966977709939192029069698798561 : Rat) / 501319541692262655961047713052653878599004486452105312085037714189455391219103074923444399117281)
def q11EdgeS000G017082P08LogP5 : Rat := ((40328594190155585924192776153578063463020635043177253420118317324712651318716920564869865359773883830889801469049 : Rat) / 421835662224035988439885485030575266239946054848415547712594041546690831599388636985624869240886595164519386531790998649)
def q11EdgeS000G017082P08LogP6 : Rat := ((1338861643766860256234892641204558894313874770746806919470543991315601009199469829956373916965012447264279379818620827664813475307759441 : Rat) / 354953898911093222749512510145003815543974477312353018142098920770069279503382523707463545599512449599157340689415573439157378471467378226538321)
theorem q11EdgeS000G017082P08LogH6_exact : hsum (q11EdgeS000G017082P08LogY ^ 2) 6 0 = q11EdgeS000G017082P08LogH6 := by
  have hBridge1 : q11EdgeS000G017082P08LogY = N3.frac (-182205427003) (917306200773) := rfl
  have hInt2 : (917306200773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (917306200773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (841450665976595385797529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-182205427003 : Int) * (-182205427003 : Int) * (841450665976595385797529 : Int) = (33198817629345561562009 : Int) * 917306200773 * 917306200773 := rfl
  have hBridge6 : (q11EdgeS000G017082P08LogY * q11EdgeS000G017082P08LogY) = N3.frac (33198817629345561562009) (841450665976595385797529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G017082P08LogY ^ 2) = (q11EdgeS000G017082P08LogY * q11EdgeS000G017082P08LogY) := pow_two q11EdgeS000G017082P08LogY
  have hBridge8 : (q11EdgeS000G017082P08LogY ^ 2) = N3.frac (33198817629345561562009) (841450665976595385797529) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G017082P08LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS000G017082P08LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS000G017082P08LogH5_exact : hsum (q11EdgeS000G017082P08LogY ^ 2) 5 1 = q11EdgeS000G017082P08LogH5 := by
  have hBridge1 : q11EdgeS000G017082P08LogY = N3.frac (-182205427003) (917306200773) := rfl
  have hInt2 : (917306200773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (917306200773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (841450665976595385797529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-182205427003 : Int) * (-182205427003 : Int) * (841450665976595385797529 : Int) = (33198817629345561562009 : Int) * 917306200773 * 917306200773 := rfl
  have hBridge6 : (q11EdgeS000G017082P08LogY * q11EdgeS000G017082P08LogY) = N3.frac (33198817629345561562009) (841450665976595385797529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G017082P08LogY ^ 2) = (q11EdgeS000G017082P08LogY * q11EdgeS000G017082P08LogY) := pow_two q11EdgeS000G017082P08LogY
  have hBridge8 : (q11EdgeS000G017082P08LogY ^ 2) = N3.frac (33198817629345561562009) (841450665976595385797529) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G017082P08LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G017082P08LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (841450665976595385797529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (33198817629345561562009 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 841450665976595385797529 * 1 := rfl
  have hBridge23 : ((q11EdgeS000G017082P08LogY ^ 2) * q11EdgeS000G017082P08LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G017082P08LogY ^ 2) * q11EdgeS000G017082P08LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G017082P08LogY ^ 2) * q11EdgeS000G017082P08LogH6)) = q11EdgeS000G017082P08LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G017082P08LogY ^ 2) 5 0 q11EdgeS000G017082P08LogH6 q11EdgeS000G017082P08LogH5 q11EdgeS000G017082P08LogH6_exact hBridge32
theorem q11EdgeS000G017082P08LogH4_exact : hsum (q11EdgeS000G017082P08LogY ^ 2) 4 2 = q11EdgeS000G017082P08LogH4 := by
  have hBridge1 : q11EdgeS000G017082P08LogY = N3.frac (-182205427003) (917306200773) := rfl
  have hInt2 : (917306200773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (917306200773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (841450665976595385797529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-182205427003 : Int) * (-182205427003 : Int) * (841450665976595385797529 : Int) = (33198817629345561562009 : Int) * 917306200773 * 917306200773 := rfl
  have hBridge6 : (q11EdgeS000G017082P08LogY * q11EdgeS000G017082P08LogY) = N3.frac (33198817629345561562009) (841450665976595385797529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G017082P08LogY ^ 2) = (q11EdgeS000G017082P08LogY * q11EdgeS000G017082P08LogY) := pow_two q11EdgeS000G017082P08LogY
  have hBridge8 : (q11EdgeS000G017082P08LogY ^ 2) = N3.frac (33198817629345561562009) (841450665976595385797529) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G017082P08LogH4 = N3.frac (1061638520489628810870100) (9255957325742549243772819) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G017082P08LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (841450665976595385797529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (9255957325742549243772819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (33198817629345561562009 : Int) * (1 : Int) * (9255957325742549243772819 : Int) = (33198817629345561562009 : Int) * 841450665976595385797529 * 11 := rfl
  have hBridge23 : ((q11EdgeS000G017082P08LogY ^ 2) * q11EdgeS000G017082P08LogH5) = N3.frac (33198817629345561562009) (9255957325742549243772819) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (9255957325742549243772819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (9255957325742549243772819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 9255957325742549243772819 + (33198817629345561562009 : Int) * 9) * (9255957325742549243772819 : Int) = (1061638520489628810870100 : Int) * 9 * 9255957325742549243772819 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G017082P08LogY ^ 2) * q11EdgeS000G017082P08LogH5)) = N3.frac (1061638520489628810870100) (9255957325742549243772819) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (9255957325742549243772819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (9255957325742549243772819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1061638520489628810870100 : Int) * 9255957325742549243772819 = (1061638520489628810870100 : Int) * 9255957325742549243772819 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G017082P08LogY ^ 2) * q11EdgeS000G017082P08LogH5)) = q11EdgeS000G017082P08LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G017082P08LogY ^ 2) 4 1 q11EdgeS000G017082P08LogH5 q11EdgeS000G017082P08LogH4 q11EdgeS000G017082P08LogH5_exact hBridge32
theorem q11EdgeS000G017082P08LogH3_exact : hsum (q11EdgeS000G017082P08LogY ^ 2) 3 3 = q11EdgeS000G017082P08LogH3 := by
  have hBridge1 : q11EdgeS000G017082P08LogY = N3.frac (-182205427003) (917306200773) := rfl
  have hInt2 : (917306200773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (917306200773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (841450665976595385797529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-182205427003 : Int) * (-182205427003 : Int) * (841450665976595385797529 : Int) = (33198817629345561562009 : Int) * 917306200773 * 917306200773 := rfl
  have hBridge6 : (q11EdgeS000G017082P08LogY * q11EdgeS000G017082P08LogY) = N3.frac (33198817629345561562009) (841450665976595385797529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G017082P08LogY ^ 2) = (q11EdgeS000G017082P08LogY * q11EdgeS000G017082P08LogY) := pow_two q11EdgeS000G017082P08LogY
  have hBridge8 : (q11EdgeS000G017082P08LogY ^ 2) = N3.frac (33198817629345561562009) (841450665976595385797529) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G017082P08LogH3 = N3.frac (8035147461407178892430764654267072046637965780551) (54519020191979104267988267352843777057740452949757) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G017082P08LogH4 = N3.frac (1061638520489628810870100) (9255957325742549243772819) := rfl
  have hInt19 : (841450665976595385797529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (9255957325742549243772819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (7788431455997014895426895336120539579677207564251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (33198817629345561562009 : Int) * (1061638520489628810870100 : Int) * (7788431455997014895426895336120539579677207564251 : Int) = (35245143630023428143409902592361780994394030900 : Int) * 841450665976595385797529 * 9255957325742549243772819 := rfl
  have hBridge23 : ((q11EdgeS000G017082P08LogY ^ 2) * q11EdgeS000G017082P08LogH4) = N3.frac (35245143630023428143409902592361780994394030900) (7788431455997014895426895336120539579677207564251) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (7788431455997014895426895336120539579677207564251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (54519020191979104267988267352843777057740452949757 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 7788431455997014895426895336120539579677207564251 + (35245143630023428143409902592361780994394030900 : Int) * 7) * (54519020191979104267988267352843777057740452949757 : Int) = (8035147461407178892430764654267072046637965780551 : Int) * 7 * 7788431455997014895426895336120539579677207564251 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G017082P08LogY ^ 2) * q11EdgeS000G017082P08LogH4)) = N3.frac (8035147461407178892430764654267072046637965780551) (54519020191979104267988267352843777057740452949757) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (54519020191979104267988267352843777057740452949757 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (54519020191979104267988267352843777057740452949757 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8035147461407178892430764654267072046637965780551 : Int) * 54519020191979104267988267352843777057740452949757 = (8035147461407178892430764654267072046637965780551 : Int) * 54519020191979104267988267352843777057740452949757 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G017082P08LogY ^ 2) * q11EdgeS000G017082P08LogH4)) = q11EdgeS000G017082P08LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G017082P08LogY ^ 2) 3 2 q11EdgeS000G017082P08LogH4 q11EdgeS000G017082P08LogH3 q11EdgeS000G017082P08LogH4_exact hBridge32
theorem q11EdgeS000G017082P08LogH2_exact : hsum (q11EdgeS000G017082P08LogY ^ 2) 2 4 = q11EdgeS000G017082P08LogH2 := by
  have hBridge1 : q11EdgeS000G017082P08LogY = N3.frac (-182205427003) (917306200773) := rfl
  have hInt2 : (917306200773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (917306200773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (841450665976595385797529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-182205427003 : Int) * (-182205427003 : Int) * (841450665976595385797529 : Int) = (33198817629345561562009 : Int) * 917306200773 * 917306200773 := rfl
  have hBridge6 : (q11EdgeS000G017082P08LogY * q11EdgeS000G017082P08LogY) = N3.frac (33198817629345561562009) (841450665976595385797529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G017082P08LogY ^ 2) = (q11EdgeS000G017082P08LogY * q11EdgeS000G017082P08LogY) := pow_two q11EdgeS000G017082P08LogY
  have hBridge8 : (q11EdgeS000G017082P08LogY ^ 2) = N3.frac (33198817629345561562009) (841450665976595385797529) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G017082P08LogH2 = N3.frac (47208852824913047939436791075734565180810023730176320990458151244375185248) (229375329244661342550460863377441170125126308530892943950150043860058752265) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G017082P08LogH3 = N3.frac (8035147461407178892430764654267072046637965780551) (54519020191979104267988267352843777057740452949757) := rfl
  have hInt19 : (841450665976595385797529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (54519020191979104267988267352843777057740452949757 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (45875065848932268510092172675488234025025261706178588790030008772011750453 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (33198817629345561562009 : Int) * (8035147461407178892430764654267072046637965780551 : Int) * (45875065848932268510092172675488234025025261706178588790030008772011750453 : Int) = (266757395196155885868923680049266231156952404799546440085628494472686959 : Int) * 841450665976595385797529 * 54519020191979104267988267352843777057740452949757 := rfl
  have hBridge23 : ((q11EdgeS000G017082P08LogY ^ 2) * q11EdgeS000G017082P08LogH3) = N3.frac (266757395196155885868923680049266231156952404799546440085628494472686959) (45875065848932268510092172675488234025025261706178588790030008772011750453) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (45875065848932268510092172675488234025025261706178588790030008772011750453 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (229375329244661342550460863377441170125126308530892943950150043860058752265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 45875065848932268510092172675488234025025261706178588790030008772011750453 + (266757395196155885868923680049266231156952404799546440085628494472686959 : Int) * 5) * (229375329244661342550460863377441170125126308530892943950150043860058752265 : Int) = (47208852824913047939436791075734565180810023730176320990458151244375185248 : Int) * 5 * 45875065848932268510092172675488234025025261706178588790030008772011750453 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G017082P08LogY ^ 2) * q11EdgeS000G017082P08LogH3)) = N3.frac (47208852824913047939436791075734565180810023730176320990458151244375185248) (229375329244661342550460863377441170125126308530892943950150043860058752265) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (229375329244661342550460863377441170125126308530892943950150043860058752265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (229375329244661342550460863377441170125126308530892943950150043860058752265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (47208852824913047939436791075734565180810023730176320990458151244375185248 : Int) * 229375329244661342550460863377441170125126308530892943950150043860058752265 = (47208852824913047939436791075734565180810023730176320990458151244375185248 : Int) * 229375329244661342550460863377441170125126308530892943950150043860058752265 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G017082P08LogY ^ 2) * q11EdgeS000G017082P08LogH3)) = q11EdgeS000G017082P08LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G017082P08LogY ^ 2) 2 3 q11EdgeS000G017082P08LogH3 q11EdgeS000G017082P08LogH2 q11EdgeS000G017082P08LogH3_exact hBridge32
theorem q11EdgeS000G017082P08LogH1_exact : hsum (q11EdgeS000G017082P08LogY ^ 2) 1 5 = q11EdgeS000G017082P08LogH1 := by
  have hBridge1 : q11EdgeS000G017082P08LogY = N3.frac (-182205427003) (917306200773) := rfl
  have hInt2 : (917306200773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (917306200773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (841450665976595385797529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-182205427003 : Int) * (-182205427003 : Int) * (841450665976595385797529 : Int) = (33198817629345561562009 : Int) * 917306200773 * 917306200773 := rfl
  have hBridge6 : (q11EdgeS000G017082P08LogY * q11EdgeS000G017082P08LogY) = N3.frac (33198817629345561562009) (841450665976595385797529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G017082P08LogY ^ 2) = (q11EdgeS000G017082P08LogY * q11EdgeS000G017082P08LogY) := pow_two q11EdgeS000G017082P08LogY
  have hBridge8 : (q11EdgeS000G017082P08LogY ^ 2) = N3.frac (33198817629345561562009) (841450665976595385797529) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G017082P08LogH1 = N3.frac (65903285945931944159581182717355757853210754577427754170801642219529067419614890408256902167427627) (193008023551521122545003369525271743260616727284060545152739519962940325619354683845526093660153185) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G017082P08LogH2 = N3.frac (47208852824913047939436791075734565180810023730176320990458151244375185248) (229375329244661342550460863377441170125126308530892943950150043860058752265) := rfl
  have hInt19 : (841450665976595385797529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (229375329244661342550460863377441170125126308530892943950150043860058752265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (193008023551521122545003369525271743260616727284060545152739519962940325619354683845526093660153185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (33198817629345561562009 : Int) * (47208852824913047939436791075734565180810023730176320990458151244375185248 : Int) * (193008023551521122545003369525271743260616727284060545152739519962940325619354683845526093660153185 : Int) = (1567278095424903311246726208931843433005178816074239119888468898548958879829995793081537614043232 : Int) * 841450665976595385797529 * 229375329244661342550460863377441170125126308530892943950150043860058752265 := rfl
  have hBridge23 : ((q11EdgeS000G017082P08LogY ^ 2) * q11EdgeS000G017082P08LogH2) = N3.frac (1567278095424903311246726208931843433005178816074239119888468898548958879829995793081537614043232) (193008023551521122545003369525271743260616727284060545152739519962940325619354683845526093660153185) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (193008023551521122545003369525271743260616727284060545152739519962940325619354683845526093660153185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (193008023551521122545003369525271743260616727284060545152739519962940325619354683845526093660153185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 193008023551521122545003369525271743260616727284060545152739519962940325619354683845526093660153185 + (1567278095424903311246726208931843433005178816074239119888468898548958879829995793081537614043232 : Int) * 3) * (193008023551521122545003369525271743260616727284060545152739519962940325619354683845526093660153185 : Int) = (65903285945931944159581182717355757853210754577427754170801642219529067419614890408256902167427627 : Int) * 3 * 193008023551521122545003369525271743260616727284060545152739519962940325619354683845526093660153185 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G017082P08LogY ^ 2) * q11EdgeS000G017082P08LogH2)) = N3.frac (65903285945931944159581182717355757853210754577427754170801642219529067419614890408256902167427627) (193008023551521122545003369525271743260616727284060545152739519962940325619354683845526093660153185) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (193008023551521122545003369525271743260616727284060545152739519962940325619354683845526093660153185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (193008023551521122545003369525271743260616727284060545152739519962940325619354683845526093660153185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (65903285945931944159581182717355757853210754577427754170801642219529067419614890408256902167427627 : Int) * 193008023551521122545003369525271743260616727284060545152739519962940325619354683845526093660153185 = (65903285945931944159581182717355757853210754577427754170801642219529067419614890408256902167427627 : Int) * 193008023551521122545003369525271743260616727284060545152739519962940325619354683845526093660153185 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G017082P08LogY ^ 2) * q11EdgeS000G017082P08LogH2)) = q11EdgeS000G017082P08LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G017082P08LogY ^ 2) 1 4 q11EdgeS000G017082P08LogH2 q11EdgeS000G017082P08LogH1 q11EdgeS000G017082P08LogH2_exact hBridge32
theorem q11EdgeS000G017082P08LogH0_exact : hsum (q11EdgeS000G017082P08LogY ^ 2) 0 6 = q11EdgeS000G017082P08LogH0 := by
  have hBridge1 : q11EdgeS000G017082P08LogY = N3.frac (-182205427003) (917306200773) := rfl
  have hInt2 : (917306200773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (917306200773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (841450665976595385797529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-182205427003 : Int) * (-182205427003 : Int) * (841450665976595385797529 : Int) = (33198817629345561562009 : Int) * 917306200773 * 917306200773 := rfl
  have hBridge6 : (q11EdgeS000G017082P08LogY * q11EdgeS000G017082P08LogY) = N3.frac (33198817629345561562009) (841450665976595385797529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G017082P08LogY ^ 2) = (q11EdgeS000G017082P08LogY * q11EdgeS000G017082P08LogY) := pow_two q11EdgeS000G017082P08LogY
  have hBridge8 : (q11EdgeS000G017082P08LogY ^ 2) = N3.frac (33198817629345561562009) (841450665976595385797529) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G017082P08LogH0 = N3.frac (164594641127547462560388261114568092998724112600795392316875847313720433537357948429764018101152976357993131986167114702508) (162406729956253855549355911736771477502379231116639985869348705995475970165764625239465574657741339138339963814739534479865) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G017082P08LogH1 = N3.frac (65903285945931944159581182717355757853210754577427754170801642219529067419614890408256902167427627) (193008023551521122545003369525271743260616727284060545152739519962940325619354683845526093660153185) := rfl
  have hInt19 : (841450665976595385797529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (193008023551521122545003369525271743260616727284060545152739519962940325619354683845526093660153185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (162406729956253855549355911736771477502379231116639985869348705995475970165764625239465574657741339138339963814739534479865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (33198817629345561562009 : Int) * (65903285945931944159581182717355757853210754577427754170801642219529067419614890408256902167427627 : Int) * (162406729956253855549355911736771477502379231116639985869348705995475970165764625239465574657741339138339963814739534479865 : Int) = (2187911171293607011032349377796615496344881484155406447527141318244463371593323190298443443411637219653168171427580222643 : Int) * 841450665976595385797529 * 193008023551521122545003369525271743260616727284060545152739519962940325619354683845526093660153185 := rfl
  have hBridge23 : ((q11EdgeS000G017082P08LogY ^ 2) * q11EdgeS000G017082P08LogH1) = N3.frac (2187911171293607011032349377796615496344881484155406447527141318244463371593323190298443443411637219653168171427580222643) (162406729956253855549355911736771477502379231116639985869348705995475970165764625239465574657741339138339963814739534479865) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (162406729956253855549355911736771477502379231116639985869348705995475970165764625239465574657741339138339963814739534479865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (162406729956253855549355911736771477502379231116639985869348705995475970165764625239465574657741339138339963814739534479865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 162406729956253855549355911736771477502379231116639985869348705995475970165764625239465574657741339138339963814739534479865 + (2187911171293607011032349377796615496344881484155406447527141318244463371593323190298443443411637219653168171427580222643 : Int) * 1) * (162406729956253855549355911736771477502379231116639985869348705995475970165764625239465574657741339138339963814739534479865 : Int) = (164594641127547462560388261114568092998724112600795392316875847313720433537357948429764018101152976357993131986167114702508 : Int) * 1 * 162406729956253855549355911736771477502379231116639985869348705995475970165764625239465574657741339138339963814739534479865 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G017082P08LogY ^ 2) * q11EdgeS000G017082P08LogH1)) = N3.frac (164594641127547462560388261114568092998724112600795392316875847313720433537357948429764018101152976357993131986167114702508) (162406729956253855549355911736771477502379231116639985869348705995475970165764625239465574657741339138339963814739534479865) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (162406729956253855549355911736771477502379231116639985869348705995475970165764625239465574657741339138339963814739534479865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (162406729956253855549355911736771477502379231116639985869348705995475970165764625239465574657741339138339963814739534479865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (164594641127547462560388261114568092998724112600795392316875847313720433537357948429764018101152976357993131986167114702508 : Int) * 162406729956253855549355911736771477502379231116639985869348705995475970165764625239465574657741339138339963814739534479865 = (164594641127547462560388261114568092998724112600795392316875847313720433537357948429764018101152976357993131986167114702508 : Int) * 162406729956253855549355911736771477502379231116639985869348705995475970165764625239465574657741339138339963814739534479865 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G017082P08LogY ^ 2) * q11EdgeS000G017082P08LogH1)) = q11EdgeS000G017082P08LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G017082P08LogY ^ 2) 0 5 q11EdgeS000G017082P08LogH1 q11EdgeS000G017082P08LogH0 q11EdgeS000G017082P08LogH1_exact hBridge32
theorem q11EdgeS000G017082P08LogP0_exact : (q11EdgeS000G017082P08LogY ^ 2) ^ (0 : Nat) = q11EdgeS000G017082P08LogP0 := by
  have hBridge1 : q11EdgeS000G017082P08LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G017082P08LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS000G017082P08LogP1_exact : (q11EdgeS000G017082P08LogY ^ 2) ^ (1 : Nat) = q11EdgeS000G017082P08LogP1 := by
  have hBridge1 : q11EdgeS000G017082P08LogP1 = N3.frac (33198817629345561562009) (841450665976595385797529) := rfl
  have hBridge2 : q11EdgeS000G017082P08LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G017082P08LogY = N3.frac (-182205427003) (917306200773) := rfl
  have hInt4 : (917306200773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (917306200773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (841450665976595385797529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-182205427003 : Int) * (-182205427003 : Int) * (841450665976595385797529 : Int) = (33198817629345561562009 : Int) * 917306200773 * 917306200773 := rfl
  have hBridge8 : (q11EdgeS000G017082P08LogY * q11EdgeS000G017082P08LogY) = N3.frac (33198817629345561562009) (841450665976595385797529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G017082P08LogY ^ 2) = (q11EdgeS000G017082P08LogY * q11EdgeS000G017082P08LogY) := pow_two q11EdgeS000G017082P08LogY
  have hBridge10 : (q11EdgeS000G017082P08LogY ^ 2) = N3.frac (33198817629345561562009) (841450665976595385797529) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (841450665976595385797529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (841450665976595385797529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (33198817629345561562009 : Int) * (841450665976595385797529 : Int) = (33198817629345561562009 : Int) * 1 * 841450665976595385797529 := rfl
  have hBridge15 : (q11EdgeS000G017082P08LogP0 * (q11EdgeS000G017082P08LogY ^ 2)) = N3.frac (33198817629345561562009) (841450665976595385797529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (841450665976595385797529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (841450665976595385797529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (33198817629345561562009 : Int) * 841450665976595385797529 = (33198817629345561562009 : Int) * 841450665976595385797529 := rfl
  have hBridge19 : (q11EdgeS000G017082P08LogP0 * (q11EdgeS000G017082P08LogY ^ 2)) = q11EdgeS000G017082P08LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G017082P08LogY ^ 2) 0 q11EdgeS000G017082P08LogP0 q11EdgeS000G017082P08LogP1 q11EdgeS000G017082P08LogP0_exact hBridge19
theorem q11EdgeS000G017082P08LogP2_exact : (q11EdgeS000G017082P08LogY ^ 2) ^ (2 : Nat) = q11EdgeS000G017082P08LogP2 := by
  have hBridge1 : q11EdgeS000G017082P08LogP2 = N3.frac (1102161491986545652194577744506460099952116081) (708039223272455899584263212374594507243382505841) := rfl
  have hBridge2 : q11EdgeS000G017082P08LogP1 = N3.frac (33198817629345561562009) (841450665976595385797529) := rfl
  have hBridge3 : q11EdgeS000G017082P08LogY = N3.frac (-182205427003) (917306200773) := rfl
  have hInt4 : (917306200773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (917306200773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (841450665976595385797529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-182205427003 : Int) * (-182205427003 : Int) * (841450665976595385797529 : Int) = (33198817629345561562009 : Int) * 917306200773 * 917306200773 := rfl
  have hBridge8 : (q11EdgeS000G017082P08LogY * q11EdgeS000G017082P08LogY) = N3.frac (33198817629345561562009) (841450665976595385797529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G017082P08LogY ^ 2) = (q11EdgeS000G017082P08LogY * q11EdgeS000G017082P08LogY) := pow_two q11EdgeS000G017082P08LogY
  have hBridge10 : (q11EdgeS000G017082P08LogY ^ 2) = N3.frac (33198817629345561562009) (841450665976595385797529) := hBridge9.trans hBridge8
  have hInt11 : (841450665976595385797529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (841450665976595385797529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (708039223272455899584263212374594507243382505841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (33198817629345561562009 : Int) * (33198817629345561562009 : Int) * (708039223272455899584263212374594507243382505841 : Int) = (1102161491986545652194577744506460099952116081 : Int) * 841450665976595385797529 * 841450665976595385797529 := rfl
  have hBridge15 : (q11EdgeS000G017082P08LogP1 * (q11EdgeS000G017082P08LogY ^ 2)) = N3.frac (1102161491986545652194577744506460099952116081) (708039223272455899584263212374594507243382505841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (708039223272455899584263212374594507243382505841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (708039223272455899584263212374594507243382505841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1102161491986545652194577744506460099952116081 : Int) * 708039223272455899584263212374594507243382505841 = (1102161491986545652194577744506460099952116081 : Int) * 708039223272455899584263212374594507243382505841 := rfl
  have hBridge19 : (q11EdgeS000G017082P08LogP1 * (q11EdgeS000G017082P08LogY ^ 2)) = q11EdgeS000G017082P08LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G017082P08LogY ^ 2) 1 q11EdgeS000G017082P08LogP1 q11EdgeS000G017082P08LogP2 q11EdgeS000G017082P08LogP1_exact hBridge19
theorem q11EdgeS000G017082P08LogP3_exact : (q11EdgeS000G017082P08LogY ^ 2) ^ (3 : Nat) = q11EdgeS000G017082P08LogP3 := by
  have hBridge1 : q11EdgeS000G017082P08LogP3 = N3.frac (36590458370548738675647690814516671394867253876687879448055247566729) (595780075960159331299898346434912130195133268911410244026363750285866889) := rfl
  have hBridge2 : q11EdgeS000G017082P08LogP2 = N3.frac (1102161491986545652194577744506460099952116081) (708039223272455899584263212374594507243382505841) := rfl
  have hBridge3 : q11EdgeS000G017082P08LogY = N3.frac (-182205427003) (917306200773) := rfl
  have hInt4 : (917306200773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (917306200773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (841450665976595385797529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-182205427003 : Int) * (-182205427003 : Int) * (841450665976595385797529 : Int) = (33198817629345561562009 : Int) * 917306200773 * 917306200773 := rfl
  have hBridge8 : (q11EdgeS000G017082P08LogY * q11EdgeS000G017082P08LogY) = N3.frac (33198817629345561562009) (841450665976595385797529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G017082P08LogY ^ 2) = (q11EdgeS000G017082P08LogY * q11EdgeS000G017082P08LogY) := pow_two q11EdgeS000G017082P08LogY
  have hBridge10 : (q11EdgeS000G017082P08LogY ^ 2) = N3.frac (33198817629345561562009) (841450665976595385797529) := hBridge9.trans hBridge8
  have hInt11 : (708039223272455899584263212374594507243382505841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (841450665976595385797529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (595780075960159331299898346434912130195133268911410244026363750285866889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1102161491986545652194577744506460099952116081 : Int) * (33198817629345561562009 : Int) * (595780075960159331299898346434912130195133268911410244026363750285866889 : Int) = (36590458370548738675647690814516671394867253876687879448055247566729 : Int) * 708039223272455899584263212374594507243382505841 * 841450665976595385797529 := rfl
  have hBridge15 : (q11EdgeS000G017082P08LogP2 * (q11EdgeS000G017082P08LogY ^ 2)) = N3.frac (36590458370548738675647690814516671394867253876687879448055247566729) (595780075960159331299898346434912130195133268911410244026363750285866889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (595780075960159331299898346434912130195133268911410244026363750285866889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (595780075960159331299898346434912130195133268911410244026363750285866889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (36590458370548738675647690814516671394867253876687879448055247566729 : Int) * 595780075960159331299898346434912130195133268911410244026363750285866889 = (36590458370548738675647690814516671394867253876687879448055247566729 : Int) * 595780075960159331299898346434912130195133268911410244026363750285866889 := rfl
  have hBridge19 : (q11EdgeS000G017082P08LogP2 * (q11EdgeS000G017082P08LogY ^ 2)) = q11EdgeS000G017082P08LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G017082P08LogY ^ 2) 2 q11EdgeS000G017082P08LogP2 q11EdgeS000G017082P08LogP3 q11EdgeS000G017082P08LogP2_exact hBridge19
theorem q11EdgeS000G017082P08LogP4_exact : (q11EdgeS000G017082P08LogY ^ 2) ^ (4 : Nat) = q11EdgeS000G017082P08LogP4 := by
  have hBridge1 : q11EdgeS000G017082P08LogP4 = N3.frac (1214759954418008335897958781865339005465957270575785861425555966977709939192029069698798561) (501319541692262655961047713052653878599004486452105312085037714189455391219103074923444399117281) := rfl
  have hBridge2 : q11EdgeS000G017082P08LogP3 = N3.frac (36590458370548738675647690814516671394867253876687879448055247566729) (595780075960159331299898346434912130195133268911410244026363750285866889) := rfl
  have hBridge3 : q11EdgeS000G017082P08LogY = N3.frac (-182205427003) (917306200773) := rfl
  have hInt4 : (917306200773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (917306200773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (841450665976595385797529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-182205427003 : Int) * (-182205427003 : Int) * (841450665976595385797529 : Int) = (33198817629345561562009 : Int) * 917306200773 * 917306200773 := rfl
  have hBridge8 : (q11EdgeS000G017082P08LogY * q11EdgeS000G017082P08LogY) = N3.frac (33198817629345561562009) (841450665976595385797529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G017082P08LogY ^ 2) = (q11EdgeS000G017082P08LogY * q11EdgeS000G017082P08LogY) := pow_two q11EdgeS000G017082P08LogY
  have hBridge10 : (q11EdgeS000G017082P08LogY ^ 2) = N3.frac (33198817629345561562009) (841450665976595385797529) := hBridge9.trans hBridge8
  have hInt11 : (595780075960159331299898346434912130195133268911410244026363750285866889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (841450665976595385797529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (501319541692262655961047713052653878599004486452105312085037714189455391219103074923444399117281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (36590458370548738675647690814516671394867253876687879448055247566729 : Int) * (33198817629345561562009 : Int) * (501319541692262655961047713052653878599004486452105312085037714189455391219103074923444399117281 : Int) = (1214759954418008335897958781865339005465957270575785861425555966977709939192029069698798561 : Int) * 595780075960159331299898346434912130195133268911410244026363750285866889 * 841450665976595385797529 := rfl
  have hBridge15 : (q11EdgeS000G017082P08LogP3 * (q11EdgeS000G017082P08LogY ^ 2)) = N3.frac (1214759954418008335897958781865339005465957270575785861425555966977709939192029069698798561) (501319541692262655961047713052653878599004486452105312085037714189455391219103074923444399117281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (501319541692262655961047713052653878599004486452105312085037714189455391219103074923444399117281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (501319541692262655961047713052653878599004486452105312085037714189455391219103074923444399117281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1214759954418008335897958781865339005465957270575785861425555966977709939192029069698798561 : Int) * 501319541692262655961047713052653878599004486452105312085037714189455391219103074923444399117281 = (1214759954418008335897958781865339005465957270575785861425555966977709939192029069698798561 : Int) * 501319541692262655961047713052653878599004486452105312085037714189455391219103074923444399117281 := rfl
  have hBridge19 : (q11EdgeS000G017082P08LogP3 * (q11EdgeS000G017082P08LogY ^ 2)) = q11EdgeS000G017082P08LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G017082P08LogY ^ 2) 3 q11EdgeS000G017082P08LogP3 q11EdgeS000G017082P08LogP4 q11EdgeS000G017082P08LogP3_exact hBridge19
theorem q11EdgeS000G017082P08LogP5_exact : (q11EdgeS000G017082P08LogY ^ 2) ^ (5 : Nat) = q11EdgeS000G017082P08LogP5 := by
  have hBridge1 : q11EdgeS000G017082P08LogP5 = N3.frac (40328594190155585924192776153578063463020635043177253420118317324712651318716920564869865359773883830889801469049) (421835662224035988439885485030575266239946054848415547712594041546690831599388636985624869240886595164519386531790998649) := rfl
  have hBridge2 : q11EdgeS000G017082P08LogP4 = N3.frac (1214759954418008335897958781865339005465957270575785861425555966977709939192029069698798561) (501319541692262655961047713052653878599004486452105312085037714189455391219103074923444399117281) := rfl
  have hBridge3 : q11EdgeS000G017082P08LogY = N3.frac (-182205427003) (917306200773) := rfl
  have hInt4 : (917306200773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (917306200773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (841450665976595385797529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-182205427003 : Int) * (-182205427003 : Int) * (841450665976595385797529 : Int) = (33198817629345561562009 : Int) * 917306200773 * 917306200773 := rfl
  have hBridge8 : (q11EdgeS000G017082P08LogY * q11EdgeS000G017082P08LogY) = N3.frac (33198817629345561562009) (841450665976595385797529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G017082P08LogY ^ 2) = (q11EdgeS000G017082P08LogY * q11EdgeS000G017082P08LogY) := pow_two q11EdgeS000G017082P08LogY
  have hBridge10 : (q11EdgeS000G017082P08LogY ^ 2) = N3.frac (33198817629345561562009) (841450665976595385797529) := hBridge9.trans hBridge8
  have hInt11 : (501319541692262655961047713052653878599004486452105312085037714189455391219103074923444399117281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (841450665976595385797529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (421835662224035988439885485030575266239946054848415547712594041546690831599388636985624869240886595164519386531790998649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1214759954418008335897958781865339005465957270575785861425555966977709939192029069698798561 : Int) * (33198817629345561562009 : Int) * (421835662224035988439885485030575266239946054848415547712594041546690831599388636985624869240886595164519386531790998649 : Int) = (40328594190155585924192776153578063463020635043177253420118317324712651318716920564869865359773883830889801469049 : Int) * 501319541692262655961047713052653878599004486452105312085037714189455391219103074923444399117281 * 841450665976595385797529 := rfl
  have hBridge15 : (q11EdgeS000G017082P08LogP4 * (q11EdgeS000G017082P08LogY ^ 2)) = N3.frac (40328594190155585924192776153578063463020635043177253420118317324712651318716920564869865359773883830889801469049) (421835662224035988439885485030575266239946054848415547712594041546690831599388636985624869240886595164519386531790998649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (421835662224035988439885485030575266239946054848415547712594041546690831599388636985624869240886595164519386531790998649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (421835662224035988439885485030575266239946054848415547712594041546690831599388636985624869240886595164519386531790998649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (40328594190155585924192776153578063463020635043177253420118317324712651318716920564869865359773883830889801469049 : Int) * 421835662224035988439885485030575266239946054848415547712594041546690831599388636985624869240886595164519386531790998649 = (40328594190155585924192776153578063463020635043177253420118317324712651318716920564869865359773883830889801469049 : Int) * 421835662224035988439885485030575266239946054848415547712594041546690831599388636985624869240886595164519386531790998649 := rfl
  have hBridge19 : (q11EdgeS000G017082P08LogP4 * (q11EdgeS000G017082P08LogY ^ 2)) = q11EdgeS000G017082P08LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G017082P08LogY ^ 2) 4 q11EdgeS000G017082P08LogP4 q11EdgeS000G017082P08LogP5 q11EdgeS000G017082P08LogP4_exact hBridge19
theorem q11EdgeS000G017082P08LogP6_exact : (q11EdgeS000G017082P08LogY ^ 2) ^ (6 : Nat) = q11EdgeS000G017082P08LogP6 := by
  have hBridge1 : q11EdgeS000G017082P08LogP6 = N3.frac (1338861643766860256234892641204558894313874770746806919470543991315601009199469829956373916965012447264279379818620827664813475307759441) (354953898911093222749512510145003815543974477312353018142098920770069279503382523707463545599512449599157340689415573439157378471467378226538321) := rfl
  have hBridge2 : q11EdgeS000G017082P08LogP5 = N3.frac (40328594190155585924192776153578063463020635043177253420118317324712651318716920564869865359773883830889801469049) (421835662224035988439885485030575266239946054848415547712594041546690831599388636985624869240886595164519386531790998649) := rfl
  have hBridge3 : q11EdgeS000G017082P08LogY = N3.frac (-182205427003) (917306200773) := rfl
  have hInt4 : (917306200773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (917306200773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (841450665976595385797529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-182205427003 : Int) * (-182205427003 : Int) * (841450665976595385797529 : Int) = (33198817629345561562009 : Int) * 917306200773 * 917306200773 := rfl
  have hBridge8 : (q11EdgeS000G017082P08LogY * q11EdgeS000G017082P08LogY) = N3.frac (33198817629345561562009) (841450665976595385797529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G017082P08LogY ^ 2) = (q11EdgeS000G017082P08LogY * q11EdgeS000G017082P08LogY) := pow_two q11EdgeS000G017082P08LogY
  have hBridge10 : (q11EdgeS000G017082P08LogY ^ 2) = N3.frac (33198817629345561562009) (841450665976595385797529) := hBridge9.trans hBridge8
  have hInt11 : (421835662224035988439885485030575266239946054848415547712594041546690831599388636985624869240886595164519386531790998649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (841450665976595385797529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (354953898911093222749512510145003815543974477312353018142098920770069279503382523707463545599512449599157340689415573439157378471467378226538321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (40328594190155585924192776153578063463020635043177253420118317324712651318716920564869865359773883830889801469049 : Int) * (33198817629345561562009 : Int) * (354953898911093222749512510145003815543974477312353018142098920770069279503382523707463545599512449599157340689415573439157378471467378226538321 : Int) = (1338861643766860256234892641204558894313874770746806919470543991315601009199469829956373916965012447264279379818620827664813475307759441 : Int) * 421835662224035988439885485030575266239946054848415547712594041546690831599388636985624869240886595164519386531790998649 * 841450665976595385797529 := rfl
  have hBridge15 : (q11EdgeS000G017082P08LogP5 * (q11EdgeS000G017082P08LogY ^ 2)) = N3.frac (1338861643766860256234892641204558894313874770746806919470543991315601009199469829956373916965012447264279379818620827664813475307759441) (354953898911093222749512510145003815543974477312353018142098920770069279503382523707463545599512449599157340689415573439157378471467378226538321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (354953898911093222749512510145003815543974477312353018142098920770069279503382523707463545599512449599157340689415573439157378471467378226538321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (354953898911093222749512510145003815543974477312353018142098920770069279503382523707463545599512449599157340689415573439157378471467378226538321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1338861643766860256234892641204558894313874770746806919470543991315601009199469829956373916965012447264279379818620827664813475307759441 : Int) * 354953898911093222749512510145003815543974477312353018142098920770069279503382523707463545599512449599157340689415573439157378471467378226538321 = (1338861643766860256234892641204558894313874770746806919470543991315601009199469829956373916965012447264279379818620827664813475307759441 : Int) * 354953898911093222749512510145003815543974477312353018142098920770069279503382523707463545599512449599157340689415573439157378471467378226538321 := rfl
  have hBridge19 : (q11EdgeS000G017082P08LogP5 * (q11EdgeS000G017082P08LogY ^ 2)) = q11EdgeS000G017082P08LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G017082P08LogY ^ 2) 5 q11EdgeS000G017082P08LogP5 q11EdgeS000G017082P08LogP6 q11EdgeS000G017082P08LogP5_exact hBridge19
def q11EdgeS000G017082P08LogPositive : QI := ⟨((319444841279 : Rat) / 1099511627776), ((39930605589 : Rat) / 137438953472)⟩
theorem q11EdgeS000G017082P08LogPositive_exact : logPos q11EdgeS000G017082P08LogArgument q11EdgeS000G017082P08LogK = q11EdgeS000G017082P08LogPositive := by
  refine q11LogPos082_exact q11EdgeS000G017082P08LogArgument q11EdgeS000G017082P08LogK q11EdgeS000G017082P08LogDown q11EdgeS000G017082P08LogUp q11EdgeS000G017082P08LogY q11EdgeS000G017082P08LogH0 q11EdgeS000G017082P08LogP6 q11EdgeS000G017082P08LogPositive
    q11EdgeS000G017082P08LogDown_exact q11EdgeS000G017082P08LogUp_exact q11EdgeS000G017082P08LogY_exact q11EdgeS000G017082P08LogH0_exact q11EdgeS000G017082P08LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G017082P08LogDown = N3.frac (367550386885) (549755813888) := rfl
  have hBridge5 : q11EdgeS000G017082P08LogUp = N3.frac (735100773771) (1099511627776) := rfl
  have hBridge6 : q11EdgeS000G017082P08LogY = N3.frac (-182205427003) (917306200773) := rfl
  have hBridge7 : q11EdgeS000G017082P08LogH0 = N3.frac (164594641127547462560388261114568092998724112600795392316875847313720433537357948429764018101152976357993131986167114702508) (162406729956253855549355911736771477502379231116639985869348705995475970165764625239465574657741339138339963814739534479865) := rfl
  have hBridge8 : q11EdgeS000G017082P08LogP6 = N3.frac (1338861643766860256234892641204558894313874770746806919470543991315601009199469829956373916965012447264279379818620827664813475307759441) (354953898911093222749512510145003815543974477312353018142098920770069279503382523707463545599512449599157340689415573439157378471467378226538321) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (367550386885 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 367550386884 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS000G017082P08LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (917306200773 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 917306200772 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-182205427003 : Int) * 1 < (0 : Int) * 917306200773 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 182205427002 rfl
  have hBridge16 : q11EdgeS000G017082P08LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS000G017082P08LogY) = N3.frac (182205427003) (917306200773) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-182205427003) (917306200773))
  have hInt18 : (917306200773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (162406729956253855549355911736771477502379231116639985869348705995475970165764625239465574657741339138339963814739534479865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (148976700436137792725512814182445364068617335563865927859028667048633829118573843410974311630215897598335961668973018392287599815935645 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-182205427003 : Int) * (164594641127547462560388261114568092998724112600795392316875847313720433537357948429764018101152976357993131986167114702508 : Int) * (148976700436137792725512814182445364068617335563865927859028667048633829118573843410974311630215897598335961668973018392287599815935645 : Int) = (-29990036869050330801964698789848540088751941670620177334531269242733862093240586746101206272645599303932502405680916623686949455023524 : Int) * 917306200773 * 162406729956253855549355911736771477502379231116639985869348705995475970165764625239465574657741339138339963814739534479865 := rfl
  have hBridge22 : (q11EdgeS000G017082P08LogY * q11EdgeS000G017082P08LogH0) = N3.frac (-29990036869050330801964698789848540088751941670620177334531269242733862093240586746101206272645599303932502405680916623686949455023524) (148976700436137792725512814182445364068617335563865927859028667048633829118573843410974311630215897598335961668973018392287599815935645) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (148976700436137792725512814182445364068617335563865927859028667048633829118573843410974311630215897598335961668973018392287599815935645 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (148976700436137792725512814182445364068617335563865927859028667048633829118573843410974311630215897598335961668973018392287599815935645 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-29990036869050330801964698789848540088751941670620177334531269242733862093240586746101206272645599303932502405680916623686949455023524 : Int) * (148976700436137792725512814182445364068617335563865927859028667048633829118573843410974311630215897598335961668973018392287599815935645 : Int) = (-59980073738100661603929397579697080177503883341240354669062538485467724186481173492202412545291198607865004811361833247373898910047048 : Int) * 1 * 148976700436137792725512814182445364068617335563865927859028667048633829118573843410974311630215897598335961668973018392287599815935645 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS000G017082P08LogY * q11EdgeS000G017082P08LogH0)) = N3.frac (-59980073738100661603929397579697080177503883341240354669062538485467724186481173492202412545291198607865004811361833247373898910047048) (148976700436137792725512814182445364068617335563865927859028667048633829118573843410974311630215897598335961668973018392287599815935645) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (917306200773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (354953898911093222749512510145003815543974477312353018142098920770069279503382523707463545599512449599157340689415573439157378471467378226538321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (325601412459698425864383933718948069364232110095873031092908704059535790273249263024617987478284807742917666930061804245212624316092202703392889760004322133 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (182205427003 : Int) * (1338861643766860256234892641204558894313874770746806919470543991315601009199469829956373916965012447264279379818620827664813475307759441 : Int) * (325601412459698425864383933718948069364232110095873031092908704059535790273249263024617987478284807742917666930061804245212624316092202703392889760004322133 : Int) = (243947857500479246367908606758539125608721101311390687960925502618355005616767131568416910402141758764998043588939828595216614626798705786609585323 : Int) * 917306200773 * 354953898911093222749512510145003815543974477312353018142098920770069279503382523707463545599512449599157340689415573439157378471467378226538321 := rfl
  have hBridge32 : ((-q11EdgeS000G017082P08LogY) * q11EdgeS000G017082P08LogP6) = N3.frac (243947857500479246367908606758539125608721101311390687960925502618355005616767131568416910402141758764998043588939828595216614626798705786609585323) (325601412459698425864383933718948069364232110095873031092908704059535790273249263024617987478284807742917666930061804245212624316092202703392889760004322133) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (917306200773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (917306200773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (841450665976595385797529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-182205427003 : Int) * (-182205427003 : Int) * (841450665976595385797529 : Int) = (33198817629345561562009 : Int) * 917306200773 * 917306200773 := rfl
  have hBridge37 : (q11EdgeS000G017082P08LogY * q11EdgeS000G017082P08LogY) = N3.frac (33198817629345561562009) (841450665976595385797529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS000G017082P08LogY ^ 2) = (q11EdgeS000G017082P08LogY * q11EdgeS000G017082P08LogY) := pow_two q11EdgeS000G017082P08LogY
  have hBridge39 : (q11EdgeS000G017082P08LogY ^ 2) = N3.frac (33198817629345561562009) (841450665976595385797529) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (841450665976595385797529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (841450665976595385797529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 841450665976595385797529 - (33198817629345561562009 : Int) * 1) * (841450665976595385797529 : Int) = (808251848347249824235520 : Int) * 1 * 841450665976595385797529 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS000G017082P08LogY ^ 2)) = N3.frac (808251848347249824235520) (841450665976595385797529) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (325601412459698425864383933718948069364232110095873031092908704059535790273249263024617987478284807742917666930061804245212624316092202703392889760004322133 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (841450665976595385797529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (312755048021254311674475981976737799077414012553308010544511020019950916969752333315708292324989072350909340628512311590873127502497668066336676961625047040 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (808251848347249824235520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (243947857500479246367908606758539125608721101311390687960925502618355005616767131568416910402141758764998043588939828595216614626798705786609585323 : Int) * 841450665976595385797529 * (312755048021254311674475981976737799077414012553308010544511020019950916969752333315708292324989072350909340628512311590873127502497668066336676961625047040 : Int) = (243947857500479246367908606758539125608721101311390687960925502618355005616767131568416910402141758764998043588939828595216614626798705786609585323 : Int) * 325601412459698425864383933718948069364232110095873031092908704059535790273249263024617987478284807742917666930061804245212624316092202703392889760004322133 * (808251848347249824235520 : Int) := rfl
  have hBridge50 : (((-q11EdgeS000G017082P08LogY) * q11EdgeS000G017082P08LogP6) / ((1 : Rat) - (q11EdgeS000G017082P08LogY ^ 2))) = N3.frac (243947857500479246367908606758539125608721101311390687960925502618355005616767131568416910402141758764998043588939828595216614626798705786609585323) (312755048021254311674475981976737799077414012553308010544511020019950916969752333315708292324989072350909340628512311590873127502497668066336676961625047040) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (312755048021254311674475981976737799077414012553308010544511020019950916969752333315708292324989072350909340628512311590873127502497668066336676961625047040 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (156377524010627155837237990988368899538707006276654005272255510009975458484876166657854146162494536175454670314256155795436563751248834033168338480812523520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (243947857500479246367908606758539125608721101311390687960925502618355005616767131568416910402141758764998043588939828595216614626798705786609585323 : Int) * (156377524010627155837237990988368899538707006276654005272255510009975458484876166657854146162494536175454670314256155795436563751248834033168338480812523520 : Int) = (243947857500479246367908606758539125608721101311390687960925502618355005616767131568416910402141758764998043588939828595216614626798705786609585323 : Int) * 1 * 312755048021254311674475981976737799077414012553308010544511020019950916969752333315708292324989072350909340628512311590873127502497668066336676961625047040 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS000G017082P08LogY) * q11EdgeS000G017082P08LogP6) / ((1 : Rat) - (q11EdgeS000G017082P08LogY ^ 2)))) = N3.frac (243947857500479246367908606758539125608721101311390687960925502618355005616767131568416910402141758764998043588939828595216614626798705786609585323) (156377524010627155837237990988368899538707006276654005272255510009975458484876166657854146162494536175454670314256155795436563751248834033168338480812523520) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge61 : (q11EdgeS000G017082P08LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS000G017082P08LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge62 : (q11EdgeS000G017082P08LogK : Rat) = N3.frac (1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS000G017082P08LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((735100773771 : Int) * 549755813888 - (367550386885 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge71 : (q11EdgeS000G017082P08LogUp - q11EdgeS000G017082P08LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (735100773770 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (367550386885 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 549755813888 * (735100773770 : Int) = (1 : Int) * 1099511627776 * (367550386885 : Int) := rfl
  have hBridge77 : ((q11EdgeS000G017082P08LogUp - q11EdgeS000G017082P08LogDown) / q11EdgeS000G017082P08LogDown) = N3.frac (1) (735100773770) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (148976700436137792725512814182445364068617335563865927859028667048633829118573843410974311630215897598335961668973018392287599815935645 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (156377524010627155837237990988368899538707006276654005272255510009975458484876166657854146162494536175454670314256155795436563751248834033168338480812523520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (1094642668074390090860665936918582296770949043936578036905788570069828209394133166604979023137461753228182692199793090568055946258741838232178369365687664640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-59980073738100661603929397579697080177503883341240354669062538485467724186481173492202412545291198607865004811361833247373898910047048 : Int) * 156377524010627155837237990988368899538707006276654005272255510009975458484876166657854146162494536175454670314256155795436563751248834033168338480812523520 - (243947857500479246367908606758539125608721101311390687960925502618355005616767131568416910402141758764998043588939828595216614626798705786609585323 : Int) * 148976700436137792725512814182445364068617335563865927859028667048633829118573843410974311630215897598335961668973018392287599815935645) * (1094642668074390090860665936918582296770949043936578036905788570069828209394133166604979023137461753228182692199793090568055946258741838232178369365687664640 : Int) = (-440718233187854982635968937833200257969819065812468616874400132667468357272186929661139944657743773565475860639615797408821624436067085460989430697301940397 : Int) * 148976700436137792725512814182445364068617335563865927859028667048633829118573843410974311630215897598335961668973018392287599815935645 * 156377524010627155837237990988368899538707006276654005272255510009975458484876166657854146162494536175454670314256155795436563751248834033168338480812523520 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS000G017082P08LogY * q11EdgeS000G017082P08LogH0)) - ((2 : Rat) * (((-q11EdgeS000G017082P08LogY) * q11EdgeS000G017082P08LogP6) / ((1 : Rat) - (q11EdgeS000G017082P08LogY ^ 2))))) = N3.frac (-440718233187854982635968937833200257969819065812468616874400132667468357272186929661139944657743773565475860639615797408821624436067085460989430697301940397) (1094642668074390090860665936918582296770949043936578036905788570069828209394133166604979023137461753228182692199793090568055946258741838232178369365687664640) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS000G017082P08LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (1094642668074390090860665936918582296770949043936578036905788570069828209394133166604979023137461753228182692199793090568055946258741838232178369365687664640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (104393259818495759092394441310747365643591789621026805582598549849493809642232243214128401101823973963564175815562542969518274904131110976426922737664000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-440718233187854982635968937833200257969819065812468616874400132667468357272186929661139944657743773565475860639615797408821624436067085460989430697301940397 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 1094642668074390090860665936918582296770949043936578036905788570069828209394133166604979023137461753228182692199793090568055946258741838232178369365687664640) * (104393259818495759092394441310747365643591789621026805582598549849493809642232243214128401101823973963564175815562542969518274904131110976426922737664000000000000000000000 : Int) = (30329727736332375196457883478594520808928979646516240181025567717747087030404846698837700011088331562613991977580722435982529380504623525779639571720440905514355525953763 : Int) * 1094642668074390090860665936918582296770949043936578036905788570069828209394133166604979023137461753228182692199793090568055946258741838232178369365687664640 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS000G017082P08LogY * q11EdgeS000G017082P08LogH0)) - ((2 : Rat) * (((-q11EdgeS000G017082P08LogY) * q11EdgeS000G017082P08LogP6) / ((1 : Rat) - (q11EdgeS000G017082P08LogY ^ 2))))) + ((q11EdgeS000G017082P08LogK : Rat) * L2.lo)) = N3.frac (30329727736332375196457883478594520808928979646516240181025567717747087030404846698837700011088331562613991977580722435982529380504623525779639571720440905514355525953763) (104393259818495759092394441310747365643591789621026805582598549849493809642232243214128401101823973963564175815562542969518274904131110976426922737664000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (148976700436137792725512814182445364068617335563865927859028667048633829118573843410974311630215897598335961668973018392287599815935645 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (156377524010627155837237990988368899538707006276654005272255510009975458484876166657854146162494536175454670314256155795436563751248834033168338480812523520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (72976177871626006057377729127905486451396602929105202460385904671321880626275544440331934875830783548545512813319539371203729750582789215478557957712510976 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-59980073738100661603929397579697080177503883341240354669062538485467724186481173492202412545291198607865004811361833247373898910047048 : Int) * 156377524010627155837237990988368899538707006276654005272255510009975458484876166657854146162494536175454670314256155795436563751248834033168338480812523520 + (243947857500479246367908606758539125608721101311390687960925502618355005616767131568416910402141758764998043588939828595216614626798705786609585323 : Int) * 148976700436137792725512814182445364068617335563865927859028667048633829118573843410974311630215897598335961668973018392287599815935645) * (72976177871626006057377729127905486451396602929105202460385904671321880626275544440331934875830783548545512813319539371203729750582789215478557957712510976 : Int) = (-29381215318172331841950632578831984223351420486024879900995366747634088041014456735093340179993801862366082528642879144244268273535632045720503312317849725 : Int) * 148976700436137792725512814182445364068617335563865927859028667048633829118573843410974311630215897598335961668973018392287599815935645 * 156377524010627155837237990988368899538707006276654005272255510009975458484876166657854146162494536175454670314256155795436563751248834033168338480812523520 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS000G017082P08LogY * q11EdgeS000G017082P08LogH0)) + ((2 : Rat) * (((-q11EdgeS000G017082P08LogY) * q11EdgeS000G017082P08LogP6) / ((1 : Rat) - (q11EdgeS000G017082P08LogY ^ 2))))) = N3.frac (-29381215318172331841950632578831984223351420486024879900995366747634088041014456735093340179993801862366082528642879144244268273535632045720503312317849725) (72976177871626006057377729127905486451396602929105202460385904671321880626275544440331934875830783548545512813319539371203729750582789215478557957712510976) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (72976177871626006057377729127905486451396602929105202460385904671321880626275544440331934875830783548545512813319539371203729750582789215478557957712510976 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (735100773770 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (364880889358130030286888645639527432256983014645526012301929523356609403131377722201659674379153917742727564066597696856018648752913946077392789788562554880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-29381215318172331841950632578831984223351420486024879900995366747634088041014456735093340179993801862366082528642879144244268273535632045720503312317849725 : Int) * 735100773770 + (1 : Int) * 72976177871626006057377729127905486451396602929105202460385904671321880626275544440331934875830783548545512813319539371203729750582789215478557957712510976) * (364880889358130030286888645639527432256983014645526012301929523356609403131377722201659674379153917742727564066597696856018648752913946077392789788562554880 : Int) = (-146906076590365290681276692004419738432253808124393277114723869371056182034269583932402631342743382349640534553048761471998399352142620454669306019109216881 : Int) * 72976177871626006057377729127905486451396602929105202460385904671321880626275544440331934875830783548545512813319539371203729750582789215478557957712510976 * 735100773770 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS000G017082P08LogY * q11EdgeS000G017082P08LogH0)) + ((2 : Rat) * (((-q11EdgeS000G017082P08LogY) * q11EdgeS000G017082P08LogP6) / ((1 : Rat) - (q11EdgeS000G017082P08LogY ^ 2))))) + ((q11EdgeS000G017082P08LogUp - q11EdgeS000G017082P08LogDown) / q11EdgeS000G017082P08LogDown)) = N3.frac (-146906076590365290681276692004419738432253808124393277114723869371056182034269583932402631342743382349640534553048761471998399352142620454669306019109216881) (364880889358130030286888645639527432256983014645526012301929523356609403131377722201659674379153917742727564066597696856018648752913946077392789788562554880) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS000G017082P08LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (364880889358130030286888645639527432256983014645526012301929523356609403131377722201659674379153917742727564066597696856018648752913946077392789788562554880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (34797753272831919697464813770249121881197263207008935194199516616497936547410747738042800367274657987854725271854180989839424968043703658808974245888000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-146906076590365290681276692004419738432253808124393277114723869371056182034269583932402631342743382349640534553048761471998399352142620454669306019109216881 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 364880889358130030286888645639527432256983014645526012301929523356609403131377722201659674379153917742727564066597696856018648752913946077392789788562554880) * (34797753272831919697464813770249121881197263207008935194199516616497936547410747738042800367274657987854725271854180989839424968043703658808974245888000000000000000000000 : Int) = (10109909354059972036146918002844578910870661576412884345613801655778251791198154823138118747303560360245848608730437305335451010028812992389319166240576490454304598782559 : Int) * 364880889358130030286888645639527432256983014645526012301929523356609403131377722201659674379153917742727564066597696856018648752913946077392789788562554880 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS000G017082P08LogY * q11EdgeS000G017082P08LogH0)) + ((2 : Rat) * (((-q11EdgeS000G017082P08LogY) * q11EdgeS000G017082P08LogP6) / ((1 : Rat) - (q11EdgeS000G017082P08LogY ^ 2))))) + ((q11EdgeS000G017082P08LogUp - q11EdgeS000G017082P08LogDown) / q11EdgeS000G017082P08LogDown)) + ((q11EdgeS000G017082P08LogK : Rat) * L2.hi)) = N3.frac (10109909354059972036146918002844578910870661576412884345613801655778251791198154823138118747303560360245848608730437305335451010028812992389319166240576490454304598782559) (34797753272831919697464813770249121881197263207008935194199516616497936547410747738042800367274657987854725271854180989839424968043703658808974245888000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (104393259818495759092394441310747365643591789621026805582598549849493809642232243214128401101823973963564175815562542969518274904131110976426922737664000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (319444841279 : Int) * 104393259818495759092394441310747365643591789621026805582598549849493809642232243214128401101823973963564175815562542969518274904131110976426922737664000000000000000000000 ≤ (30329727736332375196457883478594520808928979646516240181025567717747087030404846698837700011088331562613991977580722435982529380504623525779639571720440905514355525953763 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 60919476621211852403625892415649767363376858721213989367497624626852289325407686129496605541921312290358507029812171216331805853402760505452841602248458877002571042521088 rfl
  have hInt115 : (30329727736332375196457883478594520808928979646516240181025567717747087030404846698837700011088331562613991977580722435982529380504623525779639571720440905514355525953763 : Int) * 1099511627776 < ((319444841279 : Int)+1) * 104393259818495759092394441310747365643591789621026805582598549849493809642232243214128401101823973963564175815562542969518274904131110976426922737664000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 43473783197283906688768548895097598280214930899812816215100925222641520316824557084631795559902661673205668785750371753186469050728350470974081135415541122997428957478911 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS000G017082P08LogY * q11EdgeS000G017082P08LogH0)) - ((2 : Rat) * (((-q11EdgeS000G017082P08LogY) * q11EdgeS000G017082P08LogP6) / ((1 : Rat) - (q11EdgeS000G017082P08LogY ^ 2))))) + ((q11EdgeS000G017082P08LogK : Rat) * L2.lo))) = N3.frac (319444841279) 1099511627776 := root129_rdn_cert (319444841279 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (34797753272831919697464813770249121881197263207008935194199516616497936547410747738042800367274657987854725271854180989839424968043703658808974245888000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((319444844712 : Int)-1) * 34797753272831919697464813770249121881197263207008935194199516616497936547410747738042800367274657987854725271854180989839424968043703658808974245888000000000000000000000 < (10109909354059972036146918002844578910870661576412884345613801655778251791198154823138118747303560360245848608730437305335451010028812992389319166240576490454304598782559 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 18803964828269389169476785505510395362585524004532410887902182000313078644781461926492775278293524836641941050353492013626421173542510798680913141681775153534033968758783 rfl
  have hInt119 : (10109909354059972036146918002844578910870661576412884345613801655778251791198154823138118747303560360245848608730437305335451010028812992389319166240576490454304598782559 : Int) * 1099511627776 ≤ (319444844712 : Int) * 34797753272831919697464813770249121881197263207008935194199516616497936547410747738042800367274657987854725271854180989839424968043703658808974245888000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 15993788444562530527988028264738726518611739202476524306297334616184857902629285811550025088981133151212784221500688976213003794501192860128061104206224846465966031241216 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS000G017082P08LogY * q11EdgeS000G017082P08LogH0)) + ((2 : Rat) * (((-q11EdgeS000G017082P08LogY) * q11EdgeS000G017082P08LogP6) / ((1 : Rat) - (q11EdgeS000G017082P08LogY ^ 2))))) + ((q11EdgeS000G017082P08LogUp - q11EdgeS000G017082P08LogDown) / q11EdgeS000G017082P08LogDown)) + ((q11EdgeS000G017082P08LogK : Rat) * L2.hi))) = N3.frac (319444844712) 1099511627776 := root129_rup_cert (319444844712 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS000G017082P08LogPositive.lo = N3.frac (319444841279) (1099511627776) := rfl
  have hBridge122 : q11EdgeS000G017082P08LogPositive.hi = N3.frac (39930605589) (137438953472) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (319444841279 : Int) * 1099511627776 = (319444841279 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS000G017082P08LogY * q11EdgeS000G017082P08LogH0)) - ((2 : Rat) * (((-q11EdgeS000G017082P08LogY) * q11EdgeS000G017082P08LogP6) / ((1 : Rat) - (q11EdgeS000G017082P08LogY ^ 2))))) + ((q11EdgeS000G017082P08LogK : Rat) * L2.lo))) = q11EdgeS000G017082P08LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (319444844712 : Int) * 137438953472 = (39930605589 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS000G017082P08LogY * q11EdgeS000G017082P08LogH0)) + ((2 : Rat) * (((-q11EdgeS000G017082P08LogY) * q11EdgeS000G017082P08LogP6) / ((1 : Rat) - (q11EdgeS000G017082P08LogY ^ 2))))) + ((q11EdgeS000G017082P08LogUp - q11EdgeS000G017082P08LogDown) / q11EdgeS000G017082P08LogDown)) + ((q11EdgeS000G017082P08LogK : Rat) * L2.hi))) = q11EdgeS000G017082P08LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS000G017082P08LogValue : QI := ⟨((319444841279 : Rat) / 1099511627776), ((39930605589 : Rat) / 137438953472)⟩
theorem q11EdgeS000G017082P08LogValue_exact : logI q11EdgeS000G017082P08LogArgument = q11EdgeS000G017082P08LogValue := by
  refine q11LogI082_exact q11EdgeS000G017082P08LogArgument q11EdgeS000G017082P08LogK q11EdgeS000G017082P08LogPositive q11EdgeS000G017082P08LogValue q11EdgeS000G017082P08LogK_exact q11EdgeS000G017082P08LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G017082P08LogArgument = N3.frac (2090035023576871380764741775105359493475121) (1563063115207179488583807040719528025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1563063115207179488583807040719528025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1563063115207179488583807040719528024999999 rfl
  have hInt7 : (0 : Int) * 1563063115207179488583807040719528025000000 < (2090035023576871380764741775105359493475121 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2090035023576871380764741775105359493475120 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS000G017082P08LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G017082P08LogPositive.lo = N3.frac (319444841279) (1099511627776) := rfl
  have hBridge10 : q11EdgeS000G017082P08LogPositive.hi = N3.frac (39930605589) (137438953472) := rfl
  have hBridge11 : q11EdgeS000G017082P08LogValue.lo = N3.frac (319444841279) (1099511627776) := rfl
  have hBridge12 : q11EdgeS000G017082P08LogValue.hi = N3.frac (39930605589) (137438953472) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (319444841279 : Int) * 1099511627776 = (319444841279 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS000G017082P08LogPositive.lo = q11EdgeS000G017082P08LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (39930605589 : Int) * 137438953472 = (39930605589 : Int) * 137438953472 := rfl
  have hBridge20 : q11EdgeS000G017082P08LogPositive.hi = q11EdgeS000G017082P08LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS000G017082P08AtanMagnitude : Rat := ((1445184638845749231239 : Rat) / 38423732525000000000)
def q11EdgeS000G017082P08AtanReduced : Rat := ((38423732525000000000 : Rat) / 1445184638845749231239)
def q11EdgeS000G017082P08AtanRatio : Rat := ((38423732525000000000 : Rat) / 1445184638845749231239)
def q11EdgeS000G017082P08AtanDown : Rat := ((29233178625 : Rat) / 1099511627776)
def q11EdgeS000G017082P08AtanUp : Rat := ((14616589313 : Rat) / 549755813888)
def q11EdgeS000G017082P08AtanIndex : Nat := 0
theorem q11EdgeS000G017082P08AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS000G017082P08AtanArgument = q11EdgeS000G017082P08AtanMagnitude := by
  have hBridge1 : q11EdgeS000G017082P08AtanArgument = N3.frac (1445184638845749231239) (38423732525000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (38423732525000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 38423732524999999999 rfl
  have hInt5 : (0 : Int) * 38423732525000000000 ≤ (1445184638845749231239 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1445184638845749231239 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS000G017082P08AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS000G017082P08AtanMagnitude = N3.frac (1445184638845749231239) (38423732525000000000) := rfl
  have hInt8 : (38423732525000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (38423732525000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1445184638845749231239 : Int) * 38423732525000000000 = (1445184638845749231239 : Int) * 38423732525000000000 := rfl
  have hBridge11 : q11EdgeS000G017082P08AtanArgument = q11EdgeS000G017082P08AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS000G017082P08AtanReduced_exact : q11AtanPArg082 q11EdgeS000G017082P08AtanMagnitude = q11EdgeS000G017082P08AtanReduced := by
  have hBridge1 : q11EdgeS000G017082P08AtanMagnitude = N3.frac (1445184638845749231239) (38423732525000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (38423732525000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 38423732524999999999 rfl
  have hInt5 : (1 : Int) * 38423732525000000000 < (1445184638845749231239 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1406760906320749231238 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS000G017082P08AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (38423732525000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (1445184638845749231239 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1445184638845749231239 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 38423732525000000000 * (1445184638845749231239 : Int) = (38423732525000000000 : Int) * 1 * (1445184638845749231239 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS000G017082P08AtanMagnitude) = N3.frac (38423732525000000000) (1445184638845749231239) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS000G017082P08AtanReduced = N3.frac (38423732525000000000) (1445184638845749231239) := rfl
  have hInt14 : (1445184638845749231239 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1445184638845749231239 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (38423732525000000000 : Int) * 1445184638845749231239 = (38423732525000000000 : Int) * 1445184638845749231239 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS000G017082P08AtanMagnitude) = q11EdgeS000G017082P08AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS000G017082P08AtanIndex_exact : atIdx q11EdgeS000G017082P08AtanReduced = q11EdgeS000G017082P08AtanIndex := by
  have hBridge1 : q11EdgeS000G017082P08AtanReduced = N3.frac (38423732525000000000) (1445184638845749231239) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (1445184638845749231239 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1445184638845749231238 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (38423732525000000000 : Int) * 8 < (1 : Int) * 1445184638845749231239 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1137794778645749231238 rfl
  have hBridge13 : q11EdgeS000G017082P08AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS000G017082P08AtanIndex]
theorem q11EdgeS000G017082P08AtanRatio_exact : (q11EdgeS000G017082P08AtanReduced - (q11EdgeS000G017082P08AtanIndex : Rat) / 4) / (1 + q11EdgeS000G017082P08AtanReduced * ((q11EdgeS000G017082P08AtanIndex : Rat) / 4)) = q11EdgeS000G017082P08AtanRatio := by
  have hBridge1 : q11EdgeS000G017082P08AtanReduced = N3.frac (38423732525000000000) (1445184638845749231239) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS000G017082P08AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS000G017082P08AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS000G017082P08AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS000G017082P08AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (1445184638845749231239 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1445184638845749231239 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((38423732525000000000 : Int) * 1 - (0 : Int) * 1445184638845749231239) * (1445184638845749231239 : Int) = (38423732525000000000 : Int) * 1445184638845749231239 * 1 := rfl
  have hBridge16 : (q11EdgeS000G017082P08AtanReduced - ((q11EdgeS000G017082P08AtanIndex : Rat) / (4 : Rat))) = N3.frac (38423732525000000000) (1445184638845749231239) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (1445184638845749231239 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (38423732525000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1445184638845749231239 * 1 := rfl
  have hBridge22 : (q11EdgeS000G017082P08AtanReduced * ((q11EdgeS000G017082P08AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS000G017082P08AtanReduced * ((q11EdgeS000G017082P08AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1445184638845749231239 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1445184638845749231239 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (38423732525000000000 : Int) * 1 * (1445184638845749231239 : Int) = (38423732525000000000 : Int) * 1445184638845749231239 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS000G017082P08AtanReduced - ((q11EdgeS000G017082P08AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G017082P08AtanReduced * ((q11EdgeS000G017082P08AtanIndex : Rat) / (4 : Rat))))) = N3.frac (38423732525000000000) (1445184638845749231239) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS000G017082P08AtanRatio = N3.frac (38423732525000000000) (1445184638845749231239) := rfl
  have hInt35 : (1445184638845749231239 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (1445184638845749231239 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (38423732525000000000 : Int) * 1445184638845749231239 = (38423732525000000000 : Int) * 1445184638845749231239 := rfl
  have hBridge38 : ((q11EdgeS000G017082P08AtanReduced - ((q11EdgeS000G017082P08AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G017082P08AtanReduced * ((q11EdgeS000G017082P08AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS000G017082P08AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS000G017082P08AtanDown_exact : rdn q11EdgeS000G017082P08AtanRatio = q11EdgeS000G017082P08AtanDown := by
  have hBridge1 : q11EdgeS000G017082P08AtanRatio = N3.frac (38423732525000000000) (1445184638845749231239) := rfl
  have hInt2 : 0 < (1445184638845749231239 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (29233178625 : Int) * 1445184638845749231239 ≤ (38423732525000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 308483515633882933625 rfl
  have hInt4 : (38423732525000000000 : Int) * 1099511627776 < ((29233178625 : Int)+1) * 1445184638845749231239 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1136701123211866297613 rfl
  have hBridge5 : (rdn q11EdgeS000G017082P08AtanRatio) = N3.frac (29233178625) 1099511627776 := root129_rdn_cert (29233178625 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G017082P08AtanDown = N3.frac (29233178625) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (29233178625 : Int) * 1099511627776 = (29233178625 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS000G017082P08AtanRatio) = q11EdgeS000G017082P08AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS000G017082P08AtanUp_exact : rup q11EdgeS000G017082P08AtanRatio = q11EdgeS000G017082P08AtanUp := by
  have hBridge1 : q11EdgeS000G017082P08AtanRatio = N3.frac (38423732525000000000) (1445184638845749231239) := rfl
  have hInt2 : 0 < (1445184638845749231239 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((29233178626 : Int)-1) * 1445184638845749231239 < (38423732525000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 308483515633882933624 rfl
  have hInt4 : (38423732525000000000 : Int) * 1099511627776 ≤ (29233178626 : Int) * 1445184638845749231239 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1136701123211866297614 rfl
  have hBridge5 : (rup q11EdgeS000G017082P08AtanRatio) = N3.frac (29233178626) 1099511627776 := root129_rup_cert (29233178626 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G017082P08AtanUp = N3.frac (14616589313) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (29233178626 : Int) * 549755813888 = (14616589313 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS000G017082P08AtanRatio) = q11EdgeS000G017082P08AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS000G017082P08AtanH0 : Rat := ((28398058476253898368165541344266756949556598013781677308547832374271856486168795230910746939660392499962920936756281536511 : Rat) / (11 * 2 ^ 400))
def q11EdgeS000G017082P08AtanH1 : Rat := ((23485897018612577740759355256492354760174182603513707826762849809889271949711901677888882004574211 : Rat) / (33 * 2 ^ 320))
def q11EdgeS000G017082P08AtanH2 : Rat := ((19425509783142529340508371465338151386329841490956440553687709812594364411 : Rat) / (55 * 2 ^ 240))
def q11EdgeS000G017082P08AtanH3 : Rat := ((16067684187586141027804782163874072329995516207111 : Rat) / (77 * 2 ^ 160))
def q11EdgeS000G017082P08AtanH4 : Rat := ((13290492807168230509752311 : Rat) / (99 * 2 ^ 80))
def q11EdgeS000G017082P08AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G017082P08AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G017082P08AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G017082P08AtanP1 : Rat := ((854578732521156890625 : Rat) / (1 * 2 ^ 80))
def q11EdgeS000G017082P08AtanP2 : Rat := ((730304810077467013798354879645918212890625 : Rat) / (1 * 2 ^ 160))
def q11EdgeS000G017082P08AtanP3 : Rat := ((624102958950105966452078491020975995164339203990634918212890625 : Rat) / (1 * 2 ^ 240))
def q11EdgeS000G017082P08AtanP4 : Rat := ((533345115622285165592551015611604840798912959856818183715842661962568759918212890625 : Rat) / (1 * 2 ^ 320))
def q11EdgeS000G017082P08AtanP5 : Rat := ((455785392904842329842233524423954592292826715709766204033422680202785212573854090833105146884918212890625 : Rat) / (1 * 2 ^ 400))
def q11EdgeS000G017082P08AtanP6 : Rat := ((389504503370277653055083250476573216301103996992495643310568234507505587420551971146887271198604550460004247725009918212890625 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS000G017082P08AtanH6_exact : hsum (-q11EdgeS000G017082P08AtanDown ^ 2) 6 0 = q11EdgeS000G017082P08AtanH6 := by
  have hBridge1 : q11EdgeS000G017082P08AtanDown = N3.frac (29233178625) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (29233178625 : Int) * (29233178625 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (854578732521156890625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G017082P08AtanDown * q11EdgeS000G017082P08AtanDown) = N3.frac (854578732521156890625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G017082P08AtanDown ^ 2) = (q11EdgeS000G017082P08AtanDown * q11EdgeS000G017082P08AtanDown) := pow_two q11EdgeS000G017082P08AtanDown
  have hBridge8 : (q11EdgeS000G017082P08AtanDown ^ 2) = N3.frac (854578732521156890625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G017082P08AtanDown ^ 2)) = N3.frac (-854578732521156890625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (854578732521156890625) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G017082P08AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS000G017082P08AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS000G017082P08AtanH5_exact : hsum (-q11EdgeS000G017082P08AtanDown ^ 2) 5 1 = q11EdgeS000G017082P08AtanH5 := by
  have hBridge1 : q11EdgeS000G017082P08AtanDown = N3.frac (29233178625) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (29233178625 : Int) * (29233178625 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (854578732521156890625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G017082P08AtanDown * q11EdgeS000G017082P08AtanDown) = N3.frac (854578732521156890625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G017082P08AtanDown ^ 2) = (q11EdgeS000G017082P08AtanDown * q11EdgeS000G017082P08AtanDown) := pow_two q11EdgeS000G017082P08AtanDown
  have hBridge8 : (q11EdgeS000G017082P08AtanDown ^ 2) = N3.frac (854578732521156890625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G017082P08AtanDown ^ 2)) = N3.frac (-854578732521156890625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (854578732521156890625) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G017082P08AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G017082P08AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-854578732521156890625 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS000G017082P08AtanDown ^ 2)) * q11EdgeS000G017082P08AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G017082P08AtanDown ^ 2)) * q11EdgeS000G017082P08AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G017082P08AtanDown ^ 2)) * q11EdgeS000G017082P08AtanH6)) = q11EdgeS000G017082P08AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G017082P08AtanDown ^ 2) 5 0 q11EdgeS000G017082P08AtanH6 q11EdgeS000G017082P08AtanH5 q11EdgeS000G017082P08AtanH6_exact hBridge33
private theorem root158SharedFracBridge_0dba068fb7c2a6d8 : q11EdgeS000G017082P08AtanH4 = N3.frac (13290492807168230509752311) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS000G017082P08AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G017082P08AtanH4_exact : hsum (-q11EdgeS000G017082P08AtanDown ^ 2) 4 2 = q11EdgeS000G017082P08AtanH4 := by
  have hBridge1 : q11EdgeS000G017082P08AtanDown = N3.frac (29233178625) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (29233178625 : Int) * (29233178625 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (854578732521156890625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G017082P08AtanDown * q11EdgeS000G017082P08AtanDown) = N3.frac (854578732521156890625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G017082P08AtanDown ^ 2) = (q11EdgeS000G017082P08AtanDown * q11EdgeS000G017082P08AtanDown) := pow_two q11EdgeS000G017082P08AtanDown
  have hBridge8 : (q11EdgeS000G017082P08AtanDown ^ 2) = N3.frac (854578732521156890625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G017082P08AtanDown ^ 2)) = N3.frac (-854578732521156890625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (854578732521156890625) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G017082P08AtanH4 = N3.frac (13290492807168230509752311) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_0dba068fb7c2a6d8
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G017082P08AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-854578732521156890625 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-854578732521156890625 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS000G017082P08AtanDown ^ 2)) * q11EdgeS000G017082P08AtanH5) = N3.frac (-854578732521156890625) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-854578732521156890625 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13290492807168230509752311 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G017082P08AtanDown ^ 2)) * q11EdgeS000G017082P08AtanH5)) = N3.frac (13290492807168230509752311) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13290492807168230509752311 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13290492807168230509752311 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G017082P08AtanDown ^ 2)) * q11EdgeS000G017082P08AtanH5)) = q11EdgeS000G017082P08AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G017082P08AtanDown ^ 2) 4 1 q11EdgeS000G017082P08AtanH5 q11EdgeS000G017082P08AtanH4 q11EdgeS000G017082P08AtanH5_exact hBridge33
private theorem root158SharedFracBridge_81008e7cf5a795da : q11EdgeS000G017082P08AtanH3 = N3.frac (16067684187586141027804782163874072329995516207111) (((77 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS000G017082P08AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G017082P08AtanH3_exact : hsum (-q11EdgeS000G017082P08AtanDown ^ 2) 3 3 = q11EdgeS000G017082P08AtanH3 := by
  have hBridge1 : q11EdgeS000G017082P08AtanDown = N3.frac (29233178625) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (29233178625 : Int) * (29233178625 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (854578732521156890625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G017082P08AtanDown * q11EdgeS000G017082P08AtanDown) = N3.frac (854578732521156890625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G017082P08AtanDown ^ 2) = (q11EdgeS000G017082P08AtanDown * q11EdgeS000G017082P08AtanDown) := pow_two q11EdgeS000G017082P08AtanDown
  have hBridge8 : (q11EdgeS000G017082P08AtanDown ^ 2) = N3.frac (854578732521156890625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G017082P08AtanDown ^ 2)) = N3.frac (-854578732521156890625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (854578732521156890625) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G017082P08AtanH3 = N3.frac (16067684187586141027804782163874072329995516207111) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_81008e7cf5a795da
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G017082P08AtanH4 = N3.frac (13290492807168230509752311) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_0dba068fb7c2a6d8
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-854578732521156890625 : Int) * (13290492807168230509752311 : Int) * (((11 * 2 ^ 160 : Nat) : Int) : Int) = (-1261974721970153205107285143577269459963109375 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G017082P08AtanDown ^ 2)) * q11EdgeS000G017082P08AtanH4) = N3.frac (-1261974721970153205107285143577269459963109375) (((11 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 160 : Nat) : Int) + (-1261974721970153205107285143577269459963109375 : Int) * 7) * (((77 * 2 ^ 160 : Nat) : Int) : Int) = (16067684187586141027804782163874072329995516207111 : Int) * 7 * ((11 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G017082P08AtanDown ^ 2)) * q11EdgeS000G017082P08AtanH4)) = N3.frac (16067684187586141027804782163874072329995516207111) (((77 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (16067684187586141027804782163874072329995516207111 : Int) * ((77 * 2 ^ 160 : Nat) : Int) = (16067684187586141027804782163874072329995516207111 : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G017082P08AtanDown ^ 2)) * q11EdgeS000G017082P08AtanH4)) = q11EdgeS000G017082P08AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G017082P08AtanDown ^ 2) 3 2 q11EdgeS000G017082P08AtanH4 q11EdgeS000G017082P08AtanH3 q11EdgeS000G017082P08AtanH4_exact hBridge33
private theorem root158SharedFracBridge_076351114a06ae24 : q11EdgeS000G017082P08AtanH2 = N3.frac (19425509783142529340508371465338151386329841490956440553687709812594364411) (((55 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS000G017082P08AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G017082P08AtanH2_exact : hsum (-q11EdgeS000G017082P08AtanDown ^ 2) 2 4 = q11EdgeS000G017082P08AtanH2 := by
  have hBridge1 : q11EdgeS000G017082P08AtanDown = N3.frac (29233178625) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (29233178625 : Int) * (29233178625 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (854578732521156890625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G017082P08AtanDown * q11EdgeS000G017082P08AtanDown) = N3.frac (854578732521156890625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G017082P08AtanDown ^ 2) = (q11EdgeS000G017082P08AtanDown * q11EdgeS000G017082P08AtanDown) := pow_two q11EdgeS000G017082P08AtanDown
  have hBridge8 : (q11EdgeS000G017082P08AtanDown ^ 2) = N3.frac (854578732521156890625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G017082P08AtanDown ^ 2)) = N3.frac (-854578732521156890625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (854578732521156890625) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G017082P08AtanH2 = N3.frac (19425509783142529340508371465338151386329841490956440553687709812594364411) (((55 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_076351114a06ae24
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G017082P08AtanH3 = N3.frac (16067684187586141027804782163874072329995516207111) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_81008e7cf5a795da
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((11 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-854578732521156890625 : Int) * (16067684187586141027804782163874072329995516207111 : Int) * (((11 * 2 ^ 240 : Nat) : Int) : Int) = (-1961585883939656981580208566790457554496274935073597129991680324890625 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G017082P08AtanDown ^ 2)) * q11EdgeS000G017082P08AtanH3) = N3.frac (-1961585883939656981580208566790457554496274935073597129991680324890625) (((11 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((55 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 240 : Nat) : Int) + (-1961585883939656981580208566790457554496274935073597129991680324890625 : Int) * 5) * (((55 * 2 ^ 240 : Nat) : Int) : Int) = (19425509783142529340508371465338151386329841490956440553687709812594364411 : Int) * 5 * ((11 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G017082P08AtanDown ^ 2)) * q11EdgeS000G017082P08AtanH3)) = N3.frac (19425509783142529340508371465338151386329841490956440553687709812594364411) (((55 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((55 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt31 : (((55 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt32 : (19425509783142529340508371465338151386329841490956440553687709812594364411 : Int) * ((55 * 2 ^ 240 : Nat) : Int) = (19425509783142529340508371465338151386329841490956440553687709812594364411 : Int) * ((55 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G017082P08AtanDown ^ 2)) * q11EdgeS000G017082P08AtanH3)) = q11EdgeS000G017082P08AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G017082P08AtanDown ^ 2) 2 3 q11EdgeS000G017082P08AtanH3 q11EdgeS000G017082P08AtanH2 q11EdgeS000G017082P08AtanH3_exact hBridge33
private theorem root158SharedFracBridge_6569987b2fa058c7 : q11EdgeS000G017082P08AtanH1 = N3.frac (23485897018612577740759355256492354760174182603513707826762849809889271949711901677888882004574211) (((33 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS000G017082P08AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G017082P08AtanH1_exact : hsum (-q11EdgeS000G017082P08AtanDown ^ 2) 1 5 = q11EdgeS000G017082P08AtanH1 := by
  have hBridge1 : q11EdgeS000G017082P08AtanDown = N3.frac (29233178625) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (29233178625 : Int) * (29233178625 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (854578732521156890625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G017082P08AtanDown * q11EdgeS000G017082P08AtanDown) = N3.frac (854578732521156890625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G017082P08AtanDown ^ 2) = (q11EdgeS000G017082P08AtanDown * q11EdgeS000G017082P08AtanDown) := pow_two q11EdgeS000G017082P08AtanDown
  have hBridge8 : (q11EdgeS000G017082P08AtanDown ^ 2) = N3.frac (854578732521156890625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G017082P08AtanDown ^ 2)) = N3.frac (-854578732521156890625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (854578732521156890625) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G017082P08AtanH1 = N3.frac (23485897018612577740759355256492354760174182603513707826762849809889271949711901677888882004574211) (((33 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_6569987b2fa058c7
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G017082P08AtanH2 = N3.frac (19425509783142529340508371465338151386329841490956440553687709812594364411) (((55 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_076351114a06ae24
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((55 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt22 : (((11 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-854578732521156890625 : Int) * (19425509783142529340508371465338151386329841490956440553687709812594364411 : Int) * (((11 * 2 ^ 320 : Nat) : Int) : Int) = (-3320125505811055195294503790906166818522380803157547551535958718381677958381457454566983909375 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((55 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G017082P08AtanDown ^ 2)) * q11EdgeS000G017082P08AtanH2) = N3.frac (-3320125505811055195294503790906166818522380803157547551535958718381677958381457454566983909375) (((11 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((33 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 33 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 32)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 320 : Nat) : Int) + (-3320125505811055195294503790906166818522380803157547551535958718381677958381457454566983909375 : Int) * 3) * (((33 * 2 ^ 320 : Nat) : Int) : Int) = (23485897018612577740759355256492354760174182603513707826762849809889271949711901677888882004574211 : Int) * 3 * ((11 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G017082P08AtanDown ^ 2)) * q11EdgeS000G017082P08AtanH2)) = N3.frac (23485897018612577740759355256492354760174182603513707826762849809889271949711901677888882004574211) (((33 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((33 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 33 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 32)
  have hInt31 : (((33 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 33 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 32)
  have hInt32 : (23485897018612577740759355256492354760174182603513707826762849809889271949711901677888882004574211 : Int) * ((33 * 2 ^ 320 : Nat) : Int) = (23485897018612577740759355256492354760174182603513707826762849809889271949711901677888882004574211 : Int) * ((33 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G017082P08AtanDown ^ 2)) * q11EdgeS000G017082P08AtanH2)) = q11EdgeS000G017082P08AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G017082P08AtanDown ^ 2) 1 4 q11EdgeS000G017082P08AtanH2 q11EdgeS000G017082P08AtanH1 q11EdgeS000G017082P08AtanH2_exact hBridge33
private theorem root158SharedFracBridge_3bf89642e1dbfb4f : q11EdgeS000G017082P08AtanH0 = N3.frac (28398058476253898368165541344266756949556598013781677308547832374271856486168795230910746939660392499962920936756281536511) (((11 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS000G017082P08AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G017082P08AtanH0_exact : hsum (-q11EdgeS000G017082P08AtanDown ^ 2) 0 6 = q11EdgeS000G017082P08AtanH0 := by
  have hBridge1 : q11EdgeS000G017082P08AtanDown = N3.frac (29233178625) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (29233178625 : Int) * (29233178625 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (854578732521156890625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G017082P08AtanDown * q11EdgeS000G017082P08AtanDown) = N3.frac (854578732521156890625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G017082P08AtanDown ^ 2) = (q11EdgeS000G017082P08AtanDown * q11EdgeS000G017082P08AtanDown) := pow_two q11EdgeS000G017082P08AtanDown
  have hBridge8 : (q11EdgeS000G017082P08AtanDown ^ 2) = N3.frac (854578732521156890625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G017082P08AtanDown ^ 2)) = N3.frac (-854578732521156890625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (854578732521156890625) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G017082P08AtanH0 = N3.frac (28398058476253898368165541344266756949556598013781677308547832374271856486168795230910746939660392499962920936756281536511) (((11 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_3bf89642e1dbfb4f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G017082P08AtanH1 = N3.frac (23485897018612577740759355256492354760174182603513707826762849809889271949711901677888882004574211) (((33 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_6569987b2fa058c7
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((33 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 33 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 32)
  have hInt22 : (((11 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-854578732521156890625 : Int) * (23485897018612577740759355256492354760174182603513707826762849809889271949711901677888882004574211 : Int) * (((11 * 2 ^ 400 : Nat) : Int) : Int) = (-6690182702096118049569547766373668070165707339781332589420547675267356016457910015351946421123645832013954943940890625 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((33 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G017082P08AtanDown ^ 2)) * q11EdgeS000G017082P08AtanH1) = N3.frac (-6690182702096118049569547766373668070165707339781332589420547675267356016457910015351946421123645832013954943940890625) (((11 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((11 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 400 : Nat) : Int) + (-6690182702096118049569547766373668070165707339781332589420547675267356016457910015351946421123645832013954943940890625 : Int) * 1) * (((11 * 2 ^ 400 : Nat) : Int) : Int) = (28398058476253898368165541344266756949556598013781677308547832374271856486168795230910746939660392499962920936756281536511 : Int) * 1 * ((11 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G017082P08AtanDown ^ 2)) * q11EdgeS000G017082P08AtanH1)) = N3.frac (28398058476253898368165541344266756949556598013781677308547832374271856486168795230910746939660392499962920936756281536511) (((11 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((11 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt31 : (((11 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt32 : (28398058476253898368165541344266756949556598013781677308547832374271856486168795230910746939660392499962920936756281536511 : Int) * ((11 * 2 ^ 400 : Nat) : Int) = (28398058476253898368165541344266756949556598013781677308547832374271856486168795230910746939660392499962920936756281536511 : Int) * ((11 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G017082P08AtanDown ^ 2)) * q11EdgeS000G017082P08AtanH1)) = q11EdgeS000G017082P08AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G017082P08AtanDown ^ 2) 0 5 q11EdgeS000G017082P08AtanH1 q11EdgeS000G017082P08AtanH0 q11EdgeS000G017082P08AtanH1_exact hBridge33
theorem q11EdgeS000G017082P08AtanP0_exact : (q11EdgeS000G017082P08AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS000G017082P08AtanP0 := by
  have hBridge1 : q11EdgeS000G017082P08AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G017082P08AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_6e5d1220673e86b5 : q11EdgeS000G017082P08AtanP1 = N3.frac (854578732521156890625) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS000G017082P08AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G017082P08AtanP1_exact : (q11EdgeS000G017082P08AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS000G017082P08AtanP1 := by
  have hBridge1 : q11EdgeS000G017082P08AtanP1 = N3.frac (854578732521156890625) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_6e5d1220673e86b5
  have hBridge2 : q11EdgeS000G017082P08AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G017082P08AtanDown = N3.frac (29233178625) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (29233178625 : Int) * (29233178625 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (854578732521156890625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G017082P08AtanDown * q11EdgeS000G017082P08AtanDown) = N3.frac (854578732521156890625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G017082P08AtanDown ^ 2) = (q11EdgeS000G017082P08AtanDown * q11EdgeS000G017082P08AtanDown) := pow_two q11EdgeS000G017082P08AtanDown
  have hBridge10 : (q11EdgeS000G017082P08AtanDown ^ 2) = N3.frac (854578732521156890625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (854578732521156890625 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (854578732521156890625 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G017082P08AtanP0 * (q11EdgeS000G017082P08AtanDown ^ 2)) = N3.frac (854578732521156890625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (854578732521156890625 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (854578732521156890625 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G017082P08AtanP0 * (q11EdgeS000G017082P08AtanDown ^ 2)) = q11EdgeS000G017082P08AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G017082P08AtanDown ^ 2) 0 q11EdgeS000G017082P08AtanP0 q11EdgeS000G017082P08AtanP1 q11EdgeS000G017082P08AtanP0_exact hBridge19
private theorem root158SharedFracBridge_49ec2787555c1f27 : q11EdgeS000G017082P08AtanP2 = N3.frac (730304810077467013798354879645918212890625) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS000G017082P08AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G017082P08AtanP2_exact : (q11EdgeS000G017082P08AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS000G017082P08AtanP2 := by
  have hBridge1 : q11EdgeS000G017082P08AtanP2 = N3.frac (730304810077467013798354879645918212890625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_49ec2787555c1f27
  have hBridge2 : q11EdgeS000G017082P08AtanP1 = N3.frac (854578732521156890625) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_6e5d1220673e86b5
  have hBridge3 : q11EdgeS000G017082P08AtanDown = N3.frac (29233178625) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (29233178625 : Int) * (29233178625 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (854578732521156890625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G017082P08AtanDown * q11EdgeS000G017082P08AtanDown) = N3.frac (854578732521156890625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G017082P08AtanDown ^ 2) = (q11EdgeS000G017082P08AtanDown * q11EdgeS000G017082P08AtanDown) := pow_two q11EdgeS000G017082P08AtanDown
  have hBridge10 : (q11EdgeS000G017082P08AtanDown ^ 2) = N3.frac (854578732521156890625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (854578732521156890625 : Int) * (854578732521156890625 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (730304810077467013798354879645918212890625 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G017082P08AtanP1 * (q11EdgeS000G017082P08AtanDown ^ 2)) = N3.frac (730304810077467013798354879645918212890625) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (730304810077467013798354879645918212890625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (730304810077467013798354879645918212890625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G017082P08AtanP1 * (q11EdgeS000G017082P08AtanDown ^ 2)) = q11EdgeS000G017082P08AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G017082P08AtanDown ^ 2) 1 q11EdgeS000G017082P08AtanP1 q11EdgeS000G017082P08AtanP2 q11EdgeS000G017082P08AtanP1_exact hBridge19
private theorem root158SharedFracBridge_535a6aaaf936325b : q11EdgeS000G017082P08AtanP3 = N3.frac (624102958950105966452078491020975995164339203990634918212890625) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS000G017082P08AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G017082P08AtanP3_exact : (q11EdgeS000G017082P08AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS000G017082P08AtanP3 := by
  have hBridge1 : q11EdgeS000G017082P08AtanP3 = N3.frac (624102958950105966452078491020975995164339203990634918212890625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_535a6aaaf936325b
  have hBridge2 : q11EdgeS000G017082P08AtanP2 = N3.frac (730304810077467013798354879645918212890625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_49ec2787555c1f27
  have hBridge3 : q11EdgeS000G017082P08AtanDown = N3.frac (29233178625) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (29233178625 : Int) * (29233178625 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (854578732521156890625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G017082P08AtanDown * q11EdgeS000G017082P08AtanDown) = N3.frac (854578732521156890625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G017082P08AtanDown ^ 2) = (q11EdgeS000G017082P08AtanDown * q11EdgeS000G017082P08AtanDown) := pow_two q11EdgeS000G017082P08AtanDown
  have hBridge10 : (q11EdgeS000G017082P08AtanDown ^ 2) = N3.frac (854578732521156890625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (730304810077467013798354879645918212890625 : Int) * (854578732521156890625 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (624102958950105966452078491020975995164339203990634918212890625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G017082P08AtanP2 * (q11EdgeS000G017082P08AtanDown ^ 2)) = N3.frac (624102958950105966452078491020975995164339203990634918212890625) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (624102958950105966452078491020975995164339203990634918212890625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (624102958950105966452078491020975995164339203990634918212890625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G017082P08AtanP2 * (q11EdgeS000G017082P08AtanDown ^ 2)) = q11EdgeS000G017082P08AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G017082P08AtanDown ^ 2) 2 q11EdgeS000G017082P08AtanP2 q11EdgeS000G017082P08AtanP3 q11EdgeS000G017082P08AtanP2_exact hBridge19
private theorem root158SharedFracBridge_bfc910ba1bf8a03d : q11EdgeS000G017082P08AtanP4 = N3.frac (533345115622285165592551015611604840798912959856818183715842661962568759918212890625) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS000G017082P08AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G017082P08AtanP4_exact : (q11EdgeS000G017082P08AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS000G017082P08AtanP4 := by
  have hBridge1 : q11EdgeS000G017082P08AtanP4 = N3.frac (533345115622285165592551015611604840798912959856818183715842661962568759918212890625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_bfc910ba1bf8a03d
  have hBridge2 : q11EdgeS000G017082P08AtanP3 = N3.frac (624102958950105966452078491020975995164339203990634918212890625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_535a6aaaf936325b
  have hBridge3 : q11EdgeS000G017082P08AtanDown = N3.frac (29233178625) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (29233178625 : Int) * (29233178625 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (854578732521156890625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G017082P08AtanDown * q11EdgeS000G017082P08AtanDown) = N3.frac (854578732521156890625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G017082P08AtanDown ^ 2) = (q11EdgeS000G017082P08AtanDown * q11EdgeS000G017082P08AtanDown) := pow_two q11EdgeS000G017082P08AtanDown
  have hBridge10 : (q11EdgeS000G017082P08AtanDown ^ 2) = N3.frac (854578732521156890625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (624102958950105966452078491020975995164339203990634918212890625 : Int) * (854578732521156890625 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (533345115622285165592551015611604840798912959856818183715842661962568759918212890625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G017082P08AtanP3 * (q11EdgeS000G017082P08AtanDown ^ 2)) = N3.frac (533345115622285165592551015611604840798912959856818183715842661962568759918212890625) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (533345115622285165592551015611604840798912959856818183715842661962568759918212890625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (533345115622285165592551015611604840798912959856818183715842661962568759918212890625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G017082P08AtanP3 * (q11EdgeS000G017082P08AtanDown ^ 2)) = q11EdgeS000G017082P08AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G017082P08AtanDown ^ 2) 3 q11EdgeS000G017082P08AtanP3 q11EdgeS000G017082P08AtanP4 q11EdgeS000G017082P08AtanP3_exact hBridge19
private theorem root158SharedFracBridge_6de4fdb77b4560b6 : q11EdgeS000G017082P08AtanP5 = N3.frac (455785392904842329842233524423954592292826715709766204033422680202785212573854090833105146884918212890625) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS000G017082P08AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G017082P08AtanP5_exact : (q11EdgeS000G017082P08AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS000G017082P08AtanP5 := by
  have hBridge1 : q11EdgeS000G017082P08AtanP5 = N3.frac (455785392904842329842233524423954592292826715709766204033422680202785212573854090833105146884918212890625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_6de4fdb77b4560b6
  have hBridge2 : q11EdgeS000G017082P08AtanP4 = N3.frac (533345115622285165592551015611604840798912959856818183715842661962568759918212890625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_bfc910ba1bf8a03d
  have hBridge3 : q11EdgeS000G017082P08AtanDown = N3.frac (29233178625) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (29233178625 : Int) * (29233178625 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (854578732521156890625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G017082P08AtanDown * q11EdgeS000G017082P08AtanDown) = N3.frac (854578732521156890625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G017082P08AtanDown ^ 2) = (q11EdgeS000G017082P08AtanDown * q11EdgeS000G017082P08AtanDown) := pow_two q11EdgeS000G017082P08AtanDown
  have hBridge10 : (q11EdgeS000G017082P08AtanDown ^ 2) = N3.frac (854578732521156890625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (533345115622285165592551015611604840798912959856818183715842661962568759918212890625 : Int) * (854578732521156890625 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (455785392904842329842233524423954592292826715709766204033422680202785212573854090833105146884918212890625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G017082P08AtanP4 * (q11EdgeS000G017082P08AtanDown ^ 2)) = N3.frac (455785392904842329842233524423954592292826715709766204033422680202785212573854090833105146884918212890625) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (455785392904842329842233524423954592292826715709766204033422680202785212573854090833105146884918212890625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (455785392904842329842233524423954592292826715709766204033422680202785212573854090833105146884918212890625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G017082P08AtanP4 * (q11EdgeS000G017082P08AtanDown ^ 2)) = q11EdgeS000G017082P08AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G017082P08AtanDown ^ 2) 4 q11EdgeS000G017082P08AtanP4 q11EdgeS000G017082P08AtanP5 q11EdgeS000G017082P08AtanP4_exact hBridge19
private theorem root158SharedFracBridge_7995e322fac5901d : q11EdgeS000G017082P08AtanP6 = N3.frac (389504503370277653055083250476573216301103996992495643310568234507505587420551971146887271198604550460004247725009918212890625) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS000G017082P08AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G017082P08AtanP6_exact : (q11EdgeS000G017082P08AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS000G017082P08AtanP6 := by
  have hBridge1 : q11EdgeS000G017082P08AtanP6 = N3.frac (389504503370277653055083250476573216301103996992495643310568234507505587420551971146887271198604550460004247725009918212890625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_7995e322fac5901d
  have hBridge2 : q11EdgeS000G017082P08AtanP5 = N3.frac (455785392904842329842233524423954592292826715709766204033422680202785212573854090833105146884918212890625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_6de4fdb77b4560b6
  have hBridge3 : q11EdgeS000G017082P08AtanDown = N3.frac (29233178625) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (29233178625 : Int) * (29233178625 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (854578732521156890625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G017082P08AtanDown * q11EdgeS000G017082P08AtanDown) = N3.frac (854578732521156890625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G017082P08AtanDown ^ 2) = (q11EdgeS000G017082P08AtanDown * q11EdgeS000G017082P08AtanDown) := pow_two q11EdgeS000G017082P08AtanDown
  have hBridge10 : (q11EdgeS000G017082P08AtanDown ^ 2) = N3.frac (854578732521156890625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (455785392904842329842233524423954592292826715709766204033422680202785212573854090833105146884918212890625 : Int) * (854578732521156890625 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (389504503370277653055083250476573216301103996992495643310568234507505587420551971146887271198604550460004247725009918212890625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G017082P08AtanP5 * (q11EdgeS000G017082P08AtanDown ^ 2)) = N3.frac (389504503370277653055083250476573216301103996992495643310568234507505587420551971146887271198604550460004247725009918212890625) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (389504503370277653055083250476573216301103996992495643310568234507505587420551971146887271198604550460004247725009918212890625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (389504503370277653055083250476573216301103996992495643310568234507505587420551971146887271198604550460004247725009918212890625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G017082P08AtanP5 * (q11EdgeS000G017082P08AtanDown ^ 2)) = q11EdgeS000G017082P08AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G017082P08AtanDown ^ 2) 5 q11EdgeS000G017082P08AtanP5 q11EdgeS000G017082P08AtanP6 q11EdgeS000G017082P08AtanP5_exact hBridge19
def q11EdgeS000G017082P08AtanSeries : QI := ⟨((13046910849620504817290788249982624674562106766331416838599610417895572954227363486526060693300521325763831958526800217981828276711043848207960747973626587125 : Rat) / (143 * 2 ^ 520)), ((13046910850066914860236477142960028383669840111812866559621161860901660333813298451268680771263237171411832948059783211967562285809180134748408565973109676043 : Rat) / (143 * 2 ^ 520))⟩
def q11EdgeS000G017082P08AtanShifted : QI := ⟨((13046910849620504817290788249982624674562106766331416838599610417895572954227363486526060693300521325763831958526800217981828276711043848207960747973626587125 : Rat) / (143 * 2 ^ 520)), ((13046910850066914860236477142960028383669840111812866559621161860901660333813298451268680771263237171411832948059783211967562285809180134748408565973109676043 : Rat) / (143 * 2 ^ 520))⟩
def q11EdgeS000G017082P08AtanPositive : QI := ⟨((72283917806973794031130734767397160479493026063644707470048185809770202347744105562696784325011011482641495300879226064371146240921368273262824330944773322437965584385749989 : Rat) / (13637542724609375 * 2 ^ 520)), ((72283917807016367010619093651872305503050094209506623801930221500345546344120568084383476731286510624742956335755997323430109772455619552453719309344944772965251657604484123 : Rat) / (13637542724609375 * 2 ^ 520))⟩
def q11EdgeS000G017082P08AtanValue : QI := ⟨((1697882532855 : Rat) / 1099511627776), ((1697882532857 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_4f76459527f66b3d : q11EdgeS000G017082P08AtanSeries.lo = N3.frac (13046910849620504817290788249982624674562106766331416838599610417895572954227363486526060693300521325763831958526800217981828276711043848207960747973626587125) (((143 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G017082P08AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_96e1278ca289feb6 : q11EdgeS000G017082P08AtanSeries.hi = N3.frac (13046910850066914860236477142960028383669840111812866559621161860901660333813298451268680771263237171411832948059783211967562285809180134748408565973109676043) (((143 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G017082P08AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G017082P08AtanSeries_exact : atser q11EdgeS000G017082P08AtanRatio = q11EdgeS000G017082P08AtanSeries := by
  refine q11Atser082_exact q11EdgeS000G017082P08AtanRatio q11EdgeS000G017082P08AtanDown q11EdgeS000G017082P08AtanUp q11EdgeS000G017082P08AtanH0 q11EdgeS000G017082P08AtanP6 q11EdgeS000G017082P08AtanSeries
    q11EdgeS000G017082P08AtanDown_exact q11EdgeS000G017082P08AtanUp_exact q11EdgeS000G017082P08AtanH0_exact q11EdgeS000G017082P08AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G017082P08AtanDown = N3.frac (29233178625) (1099511627776) := rfl
  have hBridge5 : q11EdgeS000G017082P08AtanUp = N3.frac (14616589313) (549755813888) := rfl
  have hBridge6 : q11EdgeS000G017082P08AtanH0 = N3.frac (28398058476253898368165541344266756949556598013781677308547832374271856486168795230910746939660392499962920936756281536511) (((11 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_3bf89642e1dbfb4f
  have hBridge7 : q11EdgeS000G017082P08AtanP6 = N3.frac (389504503370277653055083250476573216301103996992495643310568234507505587420551971146887271198604550460004247725009918212890625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_7995e322fac5901d
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (29233178625 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 29233178625 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS000G017082P08AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((11 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt14 : (((11 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt15 : (29233178625 : Int) * (28398058476253898368165541344266756949556598013781677308547832374271856486168795230910746939660392499962920936756281536511 : Int) * (((11 * 2 ^ 440 : Nat) : Int) : Int) = (830165516039525531849179283686772725555848144284199984512888023153647034970537232886261986719264350789026373620948706247615522277375 : Int) * 1099511627776 * ((11 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS000G017082P08AtanDown * q11EdgeS000G017082P08AtanH0) = N3.frac (830165516039525531849179283686772725555848144284199984512888023153647034970537232886261986719264350789026373620948706247615522277375) (((11 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (29233178625 : Int) * (389504503370277653055083250476573216301103996992495643310568234507505587420551971146887271198604550460004247725009918212890625 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (11386454722265241147605025625427281210020934928783087925432127549608799740250548768632801711687624674335130092003964819014072418212890625 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS000G017082P08AtanDown * q11EdgeS000G017082P08AtanP6) = N3.frac (11386454722265241147605025625427281210020934928783087925432127549608799740250548768632801711687624674335130092003964819014072418212890625) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11386454722265241147605025625427281210020934928783087925432127549608799740250548768632801711687624674335130092003964819014072418212890625 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (11386454722265241147605025625427281210020934928783087925432127549608799740250548768632801711687624674335130092003964819014072418212890625 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS000G017082P08AtanDown * q11EdgeS000G017082P08AtanP6) / (13 : Rat)) = N3.frac (11386454722265241147605025625427281210020934928783087925432127549608799740250548768632801711687624674335130092003964819014072418212890625) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((11 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((143 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 143 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 142)
  have hInt32 : ((830165516039525531849179283686772725555848144284199984512888023153647034970537232886261986719264350789026373620948706247615522277375 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (11386454722265241147605025625427281210020934928783087925432127549608799740250548768632801711687624674335130092003964819014072418212890625 : Int) * ((11 * 2 ^ 440 : Nat) : Int)) * (((143 * 2 ^ 520 : Nat) : Int) : Int) = (13046910849620504817290788249982624674562106766331416838599610417895572954227363486526060693300521325763831958526800217981828276711043848207960747973626587125 : Int) * ((11 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS000G017082P08AtanDown * q11EdgeS000G017082P08AtanH0) - ((q11EdgeS000G017082P08AtanDown * q11EdgeS000G017082P08AtanP6) / (13 : Rat))) = N3.frac (13046910849620504817290788249982624674562106766331416838599610417895572954227363486526060693300521325763831958526800217981828276711043848207960747973626587125) (((143 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((11 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((143 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 143 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 142)
  have hInt37 : ((830165516039525531849179283686772725555848144284199984512888023153647034970537232886261986719264350789026373620948706247615522277375 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (11386454722265241147605025625427281210020934928783087925432127549608799740250548768632801711687624674335130092003964819014072418212890625 : Int) * ((11 * 2 ^ 440 : Nat) : Int)) * (((143 * 2 ^ 520 : Nat) : Int) : Int) = (13046910849620504817541290253872459979809417330090817025220070986328800888586870292617454287586033398673753596183927960817201138735131074226270341174310180875 : Int) * ((11 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS000G017082P08AtanDown * q11EdgeS000G017082P08AtanH0) + ((q11EdgeS000G017082P08AtanDown * q11EdgeS000G017082P08AtanP6) / (13 : Rat))) = N3.frac (13046910849620504817541290253872459979809417330090817025220070986328800888586870292617454287586033398673753596183927960817201138735131074226270341174310180875) (((143 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((14616589313 : Int) * 1099511627776 - (29233178625 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS000G017082P08AtanUp - q11EdgeS000G017082P08AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((143 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 143 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 142)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((143 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 143 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 142)
  have hInt47 : ((13046910849620504817541290253872459979809417330090817025220070986328800888586870292617454287586033398673753596183927960817201138735131074226270341174310180875 : Int) * 1099511627776 + (1 : Int) * ((143 * 2 ^ 520 : Nat) : Int)) * (((143 * 2 ^ 520 : Nat) : Int) : Int) = (13046910850066914860236477142960028383669840111812866559621161860901660333813298451268680771263237171411832948059783211967562285809180134748408565973109676043 : Int) * ((143 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS000G017082P08AtanDown * q11EdgeS000G017082P08AtanH0) + ((q11EdgeS000G017082P08AtanDown * q11EdgeS000G017082P08AtanP6) / (13 : Rat))) + (q11EdgeS000G017082P08AtanUp - q11EdgeS000G017082P08AtanDown)) = N3.frac (13046910850066914860236477142960028383669840111812866559621161860901660333813298451268680771263237171411832948059783211967562285809180134748408565973109676043) (((143 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS000G017082P08AtanSeries.lo = N3.frac (13046910849620504817290788249982624674562106766331416838599610417895572954227363486526060693300521325763831958526800217981828276711043848207960747973626587125) (((143 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_4f76459527f66b3d
  have hBridge52 : q11EdgeS000G017082P08AtanSeries.hi = N3.frac (13046910850066914860236477142960028383669840111812866559621161860901660333813298451268680771263237171411832948059783211967562285809180134748408565973109676043) (((143 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_96e1278ca289feb6
  have hInt53 : (((143 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 143 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 142)
  have hInt54 : (((143 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 143 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 142)
  have hInt55 : (13046910849620504817290788249982624674562106766331416838599610417895572954227363486526060693300521325763831958526800217981828276711043848207960747973626587125 : Int) * ((143 * 2 ^ 520 : Nat) : Int) = (13046910849620504817290788249982624674562106766331416838599610417895572954227363486526060693300521325763831958526800217981828276711043848207960747973626587125 : Int) * ((143 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS000G017082P08AtanDown * q11EdgeS000G017082P08AtanH0) - ((q11EdgeS000G017082P08AtanDown * q11EdgeS000G017082P08AtanP6) / (13 : Rat))) = q11EdgeS000G017082P08AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((143 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 143 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 142)
  have hInt58 : (((143 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 143 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 142)
  have hInt59 : (13046910850066914860236477142960028383669840111812866559621161860901660333813298451268680771263237171411832948059783211967562285809180134748408565973109676043 : Int) * ((143 * 2 ^ 520 : Nat) : Int) = (13046910850066914860236477142960028383669840111812866559621161860901660333813298451268680771263237171411832948059783211967562285809180134748408565973109676043 : Int) * ((143 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS000G017082P08AtanDown * q11EdgeS000G017082P08AtanH0) + ((q11EdgeS000G017082P08AtanDown * q11EdgeS000G017082P08AtanP6) / (13 : Rat))) + (q11EdgeS000G017082P08AtanUp - q11EdgeS000G017082P08AtanDown)) = q11EdgeS000G017082P08AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_0134660dcaedc0a3 : q11EdgeS000G017082P08AtanShifted.lo = N3.frac (13046910849620504817290788249982624674562106766331416838599610417895572954227363486526060693300521325763831958526800217981828276711043848207960747973626587125) (((143 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G017082P08AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_4ccef0be8da166f5 : q11EdgeS000G017082P08AtanShifted.hi = N3.frac (13046910850066914860236477142960028383669840111812866559621161860901660333813298451268680771263237171411832948059783211967562285809180134748408565973109676043) (((143 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G017082P08AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G017082P08AtanShifted_exact : atanS q11EdgeS000G017082P08AtanReduced = q11EdgeS000G017082P08AtanShifted := by
  refine q11AtanS082_exact q11EdgeS000G017082P08AtanReduced q11EdgeS000G017082P08AtanRatio q11EdgeS000G017082P08AtanIndex q11EdgeS000G017082P08AtanSeries q11EdgeS000G017082P08AtanShifted
    q11EdgeS000G017082P08AtanIndex_exact q11EdgeS000G017082P08AtanRatio_exact q11EdgeS000G017082P08AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G017082P08AtanSeries.lo = N3.frac (13046910849620504817290788249982624674562106766331416838599610417895572954227363486526060693300521325763831958526800217981828276711043848207960747973626587125) (((143 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_4f76459527f66b3d
  have hBridge5 : q11EdgeS000G017082P08AtanSeries.hi = N3.frac (13046910850066914860236477142960028383669840111812866559621161860901660333813298451268680771263237171411832948059783211967562285809180134748408565973109676043) (((143 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_96e1278ca289feb6
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((143 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 143 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 142)
  have hInt8 : (((143 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 143 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 142)
  have hInt9 : ((0 : Int) * ((143 * 2 ^ 520 : Nat) : Int) + (13046910849620504817290788249982624674562106766331416838599610417895572954227363486526060693300521325763831958526800217981828276711043848207960747973626587125 : Int) * 1) * (((143 * 2 ^ 520 : Nat) : Int) : Int) = (13046910849620504817290788249982624674562106766331416838599610417895572954227363486526060693300521325763831958526800217981828276711043848207960747973626587125 : Int) * 1 * ((143 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS000G017082P08AtanSeries.lo) = N3.frac (13046910849620504817290788249982624674562106766331416838599610417895572954227363486526060693300521325763831958526800217981828276711043848207960747973626587125) (((143 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((143 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 143 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 142)
  have hInt13 : (((143 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 143 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 142)
  have hInt14 : ((0 : Int) * ((143 * 2 ^ 520 : Nat) : Int) + (13046910850066914860236477142960028383669840111812866559621161860901660333813298451268680771263237171411832948059783211967562285809180134748408565973109676043 : Int) * 1) * (((143 * 2 ^ 520 : Nat) : Int) : Int) = (13046910850066914860236477142960028383669840111812866559621161860901660333813298451268680771263237171411832948059783211967562285809180134748408565973109676043 : Int) * 1 * ((143 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS000G017082P08AtanSeries.hi) = N3.frac (13046910850066914860236477142960028383669840111812866559621161860901660333813298451268680771263237171411832948059783211967562285809180134748408565973109676043) (((143 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS000G017082P08AtanShifted.lo = N3.frac (13046910849620504817290788249982624674562106766331416838599610417895572954227363486526060693300521325763831958526800217981828276711043848207960747973626587125) (((143 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0134660dcaedc0a3
  have hBridge17 : q11EdgeS000G017082P08AtanShifted.hi = N3.frac (13046910850066914860236477142960028383669840111812866559621161860901660333813298451268680771263237171411832948059783211967562285809180134748408565973109676043) (((143 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_4ccef0be8da166f5
  have hInt18 : (((143 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 143 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 142)
  have hInt19 : (((143 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 143 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 142)
  have hInt20 : (13046910849620504817290788249982624674562106766331416838599610417895572954227363486526060693300521325763831958526800217981828276711043848207960747973626587125 : Int) * ((143 * 2 ^ 520 : Nat) : Int) = (13046910849620504817290788249982624674562106766331416838599610417895572954227363486526060693300521325763831958526800217981828276711043848207960747973626587125 : Int) * ((143 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS000G017082P08AtanSeries.lo) = q11EdgeS000G017082P08AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((143 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 143 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 142)
  have hInt23 : (((143 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 143 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 142)
  have hInt24 : (13046910850066914860236477142960028383669840111812866559621161860901660333813298451268680771263237171411832948059783211967562285809180134748408565973109676043 : Int) * ((143 * 2 ^ 520 : Nat) : Int) = (13046910850066914860236477142960028383669840111812866559621161860901660333813298451268680771263237171411832948059783211967562285809180134748408565973109676043 : Int) * ((143 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS000G017082P08AtanSeries.hi) = q11EdgeS000G017082P08AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS000G017082P08AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_606d4a09d842f004 : q11EdgeS000G017082P08AtanPositive.lo = N3.frac (72283917806973794031130734767397160479493026063644707470048185809770202347744105562696784325011011482641495300879226064371146240921368273262824330944773322437965584385749989) (((13637542724609375 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G017082P08AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_d3b3cc743ab60541 : q11EdgeS000G017082P08AtanPositive.hi = N3.frac (72283917807016367010619093651872305503050094209506623801930221500345546344120568084383476731286510624742956335755997323430109772455619552453719309344944772965251657604484123) (((13637542724609375 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G017082P08AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G017082P08AtanPositive_exact : atanP q11EdgeS000G017082P08AtanMagnitude = q11EdgeS000G017082P08AtanPositive := by
  refine q11AtanP082_exact q11EdgeS000G017082P08AtanMagnitude q11EdgeS000G017082P08AtanReduced q11EdgeS000G017082P08AtanShifted q11EdgeS000G017082P08AtanPositive
    q11EdgeS000G017082P08AtanReduced_exact q11EdgeS000G017082P08AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G017082P08AtanMagnitude = N3.frac (1445184638845749231239) (38423732525000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (38423732525000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 38423732524999999999 rfl
  have hInt7 : (1 : Int) * 38423732525000000000 < (1445184638845749231239 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1406760906320749231238 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS000G017082P08AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS000G017082P08AtanShifted.lo = N3.frac (13046910849620504817290788249982624674562106766331416838599610417895572954227363486526060693300521325763831958526800217981828276711043848207960747973626587125) (((143 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0134660dcaedc0a3
  have hBridge24 : q11EdgeS000G017082P08AtanShifted.hi = N3.frac (13046910850066914860236477142960028383669840111812866559621161860901660333813298451268680771263237171411832948059783211967562285809180134748408565973109676043) (((143 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_4ccef0be8da166f5
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((143 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 143 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 142)
  have hInt32 : (((13637542724609375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13637542724609375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt33 : ((157079632679489661923 : Int) * ((143 * 2 ^ 520 : Nat) : Int) - (13046910850066914860236477142960028383669840111812866559621161860901660333813298451268680771263237171411832948059783211967562285809180134748408565973109676043 : Int) * 100000000000000000000) * (((13637542724609375 * 2 ^ 520 : Nat) : Int) : Int) = (72283917806973794031130734767397160479493026063644707470048185809770202347744105562696784325011011482641495300879226064371146240921368273262824330944773322437965584385749989 : Int) * 100000000000000000000 * ((143 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G017082P08AtanShifted.hi) = N3.frac (72283917806973794031130734767397160479493026063644707470048185809770202347744105562696784325011011482641495300879226064371146240921368273262824330944773322437965584385749989) (((13637542724609375 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((143 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 143 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 142)
  have hInt42 : (((13637542724609375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13637542724609375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt43 : ((314159265358979323847 : Int) * ((143 * 2 ^ 520 : Nat) : Int) - (13046910849620504817290788249982624674562106766331416838599610417895572954227363486526060693300521325763831958526800217981828276711043848207960747973626587125 : Int) * 200000000000000000000) * (((13637542724609375 * 2 ^ 520 : Nat) : Int) : Int) = (72283917807016367010619093651872305503050094209506623801930221500345546344120568084383476731286510624742956335755997323430109772455619552453719309344944772965251657604484123 : Int) * 200000000000000000000 * ((143 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G017082P08AtanShifted.lo) = N3.frac (72283917807016367010619093651872305503050094209506623801930221500345546344120568084383476731286510624742956335755997323430109772455619552453719309344944772965251657604484123) (((13637542724609375 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS000G017082P08AtanPositive.lo = N3.frac (72283917806973794031130734767397160479493026063644707470048185809770202347744105562696784325011011482641495300879226064371146240921368273262824330944773322437965584385749989) (((13637542724609375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_606d4a09d842f004
  have hBridge46 : q11EdgeS000G017082P08AtanPositive.hi = N3.frac (72283917807016367010619093651872305503050094209506623801930221500345546344120568084383476731286510624742956335755997323430109772455619552453719309344944772965251657604484123) (((13637542724609375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d3b3cc743ab60541
  have hInt47 : (((13637542724609375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13637542724609375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt48 : (((13637542724609375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13637542724609375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt49 : (72283917806973794031130734767397160479493026063644707470048185809770202347744105562696784325011011482641495300879226064371146240921368273262824330944773322437965584385749989 : Int) * ((13637542724609375 * 2 ^ 520 : Nat) : Int) = (72283917806973794031130734767397160479493026063644707470048185809770202347744105562696784325011011482641495300879226064371146240921368273262824330944773322437965584385749989 : Int) * ((13637542724609375 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G017082P08AtanShifted.hi) = q11EdgeS000G017082P08AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((13637542724609375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13637542724609375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt52 : (((13637542724609375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13637542724609375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt53 : (72283917807016367010619093651872305503050094209506623801930221500345546344120568084383476731286510624742956335755997323430109772455619552453719309344944772965251657604484123 : Int) * ((13637542724609375 * 2 ^ 520 : Nat) : Int) = (72283917807016367010619093651872305503050094209506623801930221500345546344120568084383476731286510624742956335755997323430109772455619552453719309344944772965251657604484123 : Int) * ((13637542724609375 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G017082P08AtanShifted.lo) = q11EdgeS000G017082P08AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS000G017082P08AtanValue_exact : atanI q11EdgeS000G017082P08AtanArgument = q11EdgeS000G017082P08AtanValue := by
  refine q11AtanI082_exact q11EdgeS000G017082P08AtanArgument q11EdgeS000G017082P08AtanMagnitude q11EdgeS000G017082P08AtanPositive q11EdgeS000G017082P08AtanValue
    q11EdgeS000G017082P08AtanMagnitude_exact q11EdgeS000G017082P08AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G017082P08AtanArgument = N3.frac (1445184638845749231239) (38423732525000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (38423732525000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 38423732524999999999 rfl
  have hInt7 : (0 : Int) * 38423732525000000000 ≤ (1445184638845749231239 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1445184638845749231239 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS000G017082P08AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G017082P08AtanPositive.lo = N3.frac (72283917806973794031130734767397160479493026063644707470048185809770202347744105562696784325011011482641495300879226064371146240921368273262824330944773322437965584385749989) (((13637542724609375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_606d4a09d842f004
  have hBridge10 : q11EdgeS000G017082P08AtanPositive.hi = N3.frac (72283917807016367010619093651872305503050094209506623801930221500345546344120568084383476731286510624742956335755997323430109772455619552453719309344944772965251657604484123) (((13637542724609375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d3b3cc743ab60541
  have hInt11 : 0 < ((13637542724609375 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 13637542724609375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt12 : (1697882532855 : Int) * ((13637542724609375 * 2 ^ 520 : Nat) : Int) ≤ (72283917806973794031130734767397160479493026063644707470048185809770202347744105562696784325011011482641495300879226064371146240921368273262824330944773322437965584385749989 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 46234288865234067650328075758000501573602320720986503716328279841757429707296192419384031263481022237378258368808803352435350647533284864378018867143980469843059503964094464 rfl
  have hInt13 : (72283917806973794031130734767397160479493026063644707470048185809770202347744105562696784325011011482641495300879226064371146240921368273262824330944773322437965584385749989 : Int) * 1099511627776 < ((1697882532855 : Int)+1) * ((13637542724609375 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 575196827680761090860536906634166303095660537429322773282786722017283581290653715446731056779407209879421214215305662996456121072876256284579077384096330156940496035905535 rfl
  have hBridge14 : (rdn q11EdgeS000G017082P08AtanPositive.lo) = N3.frac (1697882532855) 1099511627776 := root129_rdn_cert (1697882532855 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((13637542724609375 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 13637542724609375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt16 : ((1697882532857 : Int)-1) * ((13637542724609375 * 2 ^ 520 : Nat) : Int) < (72283917807016367010619093651872305503050094209506623801930221500345546344120568084383476731286510624742956335755997323430109772455619552453719309344944772965251657604484123 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 46234289148838975621277703358263696383698164056906784983741952705016069331102214985945648182089548595316853404918672857649674559518297682752292809355267538188546876477800447 rfl
  have hInt17 : (72283917807016367010619093651872305503050094209506623801930221500345546344120568084383476731286510624742956335755997323430109772455619552453719309344944772965251657604484123 : Int) * 1099511627776 ≤ (1697882532857 : Int) * ((13637542724609375 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 575196544075853119910909306370971492999817201509041505869113858758643957484631148885114138170880851940826178105436157782132209087863437910305135172809261811453123522199552 rfl
  have hBridge18 : (rup q11EdgeS000G017082P08AtanPositive.hi) = N3.frac (1697882532857) 1099511627776 := root129_rup_cert (1697882532857 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS000G017082P08AtanValue.lo = N3.frac (1697882532855) (1099511627776) := rfl
  have hBridge20 : q11EdgeS000G017082P08AtanValue.hi = N3.frac (1697882532857) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1697882532855 : Int) * 1099511627776 = (1697882532855 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS000G017082P08AtanPositive.lo) = q11EdgeS000G017082P08AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1697882532857 : Int) * 1099511627776 = (1697882532857 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS000G017082P08AtanPositive.hi) = q11EdgeS000G017082P08AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS000G017082P08 : EV := ⟨⟨((-517078809055 : Rat) / 549755813888), ((-1034157616125 : Rat) / 1099511627776)⟩, ⟨((319444841279 : Rat) / 2199023255552), ((39930605589 : Rat) / 274877906944)⟩, ⟨((1697882532855 : Rat) / 1099511627776), ((1697882532857 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS000G017082P08AtU_exact : edge q11EdgeS000G017082P08U q11EdgeS000G017082Y = q11EdgeS000G017082P08 := by
  refine q11Edge082_exact q11EdgeS000G017082P08U q11EdgeS000G017082Y q11EdgeS000G017082P08LogArgument q11EdgeS000G017082P08AtanArgument q11EdgeS000G017082P08LogValue q11EdgeS000G017082P08AtanValue q11EdgeS000G017082P08
    q11EdgeS000G017082P08LogArgument_exact q11EdgeS000G017082P08AtanArgument_exact q11EdgeS000G017082P08LogValue_exact q11EdgeS000G017082P08AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G017082P08U = N3.frac (1445184638845749231239) (1250225225792208805000) := rfl
  have hBridge5 : q11EdgeS000G017082Y = N3.frac (7684746505000000) (250045045158441761) := rfl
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
  have hInt17 : 0 < (1250225225792208805000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1250225225792208804999 rfl
  have hInt18 : (0 : Int) * 1250225225792208805000 ≤ (1445184638845749231239 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1445184638845749231239 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS000G017082P08U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (250045045158441761 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 250045045158441760 rfl
  have hInt22 : (0 : Int) * 250045045158441761 ≤ (7684746505000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7684746505000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS000G017082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS000G017082P08LogValue.lo = N3.frac (319444841279) (1099511627776) := rfl
  have hBridge25 : q11EdgeS000G017082P08LogValue.hi = N3.frac (39930605589) (137438953472) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (319444841279 : Int) * (2199023255552 : Int) = (319444841279 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G017082P08LogValue.lo) = N3.frac (319444841279) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (39930605589 : Int) * (274877906944 : Int) = (39930605589 : Int) * 2 * 137438953472 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G017082P08LogValue.hi) = N3.frac (39930605589) (274877906944) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS000G017082P08AtanValue.lo = N3.frac (1697882532855) (1099511627776) := rfl
  have hBridge37 : q11EdgeS000G017082P08AtanValue.hi = N3.frac (1697882532857) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((319444841279 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1879578414273 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G017082P08LogValue.lo) - (1 : Rat)) = N3.frac (-1879578414273) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (1250225225792208805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (2749274346194817284648059535360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (1445184638845749231239 : Int) * (-1879578414273 : Int) * (2749274346194817284648059535360000 : Int) = (-2716337851813391537098808415074247 : Int) * 1250225225792208805000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS000G017082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G017082P08LogValue.lo) - (1 : Rat))) = N3.frac (-2716337851813391537098808415074247) (2749274346194817284648059535360000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (250045045158441761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (4295741165929402007262593024 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (7684746505000000 : Int) * (1697882532855 : Int) * (4295741165929402007262593024 : Int) = (203871825941531389402734375 : Int) * 250045045158441761 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS000G017082Y * q11EdgeS000G017082P08AtanValue.lo) = N3.frac (203871825941531389402734375) (4295741165929402007262593024) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (2749274346194817284648059535360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (4295741165929402007262593024 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (2749274346194817284648059535360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-2716337851813391537098808415074247 : Int) * 4295741165929402007262593024 + (203871825941531389402734375 : Int) * 2749274346194817284648059535360000) * (2749274346194817284648059535360000 : Int) = (-2585859883210811447881058415074247 : Int) * 2749274346194817284648059535360000 * 4295741165929402007262593024 := rfl
  have hBridge57 : ((q11EdgeS000G017082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G017082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS000G017082Y * q11EdgeS000G017082P08AtanValue.lo)) = N3.frac (-2585859883210811447881058415074247) (2749274346194817284648059535360000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((39930605589 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (-234947301355 : Int) * 274877906944 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G017082P08LogValue.hi) - (1 : Rat)) = N3.frac (-234947301355) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (1250225225792208805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (68731858654870432116201488384000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (1445184638845749231239 : Int) * (-234947301355 : Int) * (68731858654870432116201488384000 : Int) = (-67908446171301816798533782605769 : Int) * 1250225225792208805000 * 274877906944 := rfl
  have hBridge67 : (q11EdgeS000G017082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G017082P08LogValue.hi) - (1 : Rat))) = N3.frac (-67908446171301816798533782605769) (68731858654870432116201488384000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (250045045158441761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (4295741165929402007262593024 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (7684746505000000 : Int) * (1697882532857 : Int) * (4295741165929402007262593024 : Int) = (203871825941771537731015625 : Int) * 250045045158441761 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS000G017082Y * q11EdgeS000G017082P08AtanValue.hi) = N3.frac (203871825941771537731015625) (4295741165929402007262593024) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (68731858654870432116201488384000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (4295741165929402007262593024 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (68731858654870432116201488384000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-67908446171301816798533782605769 : Int) * 4295741165929402007262593024 + (203871825941771537731015625 : Int) * 68731858654870432116201488384000) * (68731858654870432116201488384000 : Int) = (-64646496956233472194837532605769 : Int) * 68731858654870432116201488384000 * 4295741165929402007262593024 := rfl
  have hBridge77 : ((q11EdgeS000G017082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G017082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS000G017082Y * q11EdgeS000G017082P08AtanValue.hi)) = N3.frac (-64646496956233472194837532605769) (68731858654870432116201488384000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (2749274346194817284648059535360000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-1034157618110 : Int) * 2749274346194817284648059535360000 ≤ (-2585859883210811447881058415074247 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1983236696777194725342946502115328 rfl
  have hInt80 : (-2585859883210811447881058415074247 : Int) * 1099511627776 < ((-1034157618110 : Int)+1) * 2749274346194817284648059535360000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 766037649417622559305113033244671 rfl
  have hBridge81 : (rdn ((q11EdgeS000G017082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G017082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS000G017082Y * q11EdgeS000G017082P08AtanValue.lo))) = N3.frac (-1034157618110) 1099511627776 := root129_rdn_cert (-1034157618110 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (68731858654870432116201488384000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-1034157616125 : Int)-1) * 68731858654870432116201488384000 < (-64646496956233472194837532605769 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 65492613852189750261972002144255 rfl
  have hInt84 : (-64646496956233472194837532605769 : Int) * 1099511627776 ≤ (-1034157616125 : Int) * 68731858654870432116201488384000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3239244802680681854229486239744 rfl
  have hBridge85 : (rup ((q11EdgeS000G017082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G017082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS000G017082Y * q11EdgeS000G017082P08AtanValue.hi))) = N3.frac (-1034157616125) 1099511627776 := root129_rup_cert (-1034157616125 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS000G017082P08.g.lo = N3.frac (-517078809055) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-1034157618110 : Int) * 549755813888 = (-517078809055 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS000G017082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G017082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS000G017082Y * q11EdgeS000G017082P08AtanValue.lo))) = q11EdgeS000G017082P08.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS000G017082P08.g.hi = N3.frac (-1034157616125) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-1034157616125 : Int) * 1099511627776 = (-1034157616125 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS000G017082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G017082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS000G017082Y * q11EdgeS000G017082P08AtanValue.hi))) = q11EdgeS000G017082P08.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS000G017082P08.l.lo = N3.frac (319444841279) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (319444841279 : Int) * 2199023255552 = (319444841279 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G017082P08LogValue.lo) = q11EdgeS000G017082P08.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS000G017082P08.l.hi = N3.frac (39930605589) (274877906944) := rfl
  have hInt102 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (39930605589 : Int) * 274877906944 = (39930605589 : Int) * 274877906944 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G017082P08LogValue.hi) = q11EdgeS000G017082P08.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS000G017082P08.a.lo = N3.frac (1697882532855) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1697882532855 : Int) * 1099511627776 = (1697882532855 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS000G017082P08AtanValue.lo = q11EdgeS000G017082P08.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS000G017082P08.a.hi = N3.frac (1697882532857) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1697882532857 : Int) * 1099511627776 = (1697882532857 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS000G017082P08AtanValue.hi = q11EdgeS000G017082P08.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS000G017082P08_exact : edge (q11EdgeS000G017082X - pinnedEdge 8) q11EdgeS000G017082Y = q11EdgeS000G017082P08 := by
  rw [q11EdgeS000G017082P08U_exact]
  exact q11EdgeS000G017082P08AtU_exact

end Li2Lean.P0.Q11Data
end
