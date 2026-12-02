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
def q11EdgeS004G033082E0U : Rat := ((737363555837091577081 : Rat) / 409946365931480845000)
def q11EdgeS004G033082E0LogArgument : Rat := ((703398290845869261494883924329955764480561 : Rat) / 168056022940427598817413414601914025000000)
def q11EdgeS004G033082E0AtanArgument : Rat := ((737363555837091577081 : Rat) / 399616412787500000000)
theorem q11EdgeS004G033082E0U_exact : q11EdgeS004G033082X = q11EdgeS004G033082E0U := by
  have hBridge1 : q11EdgeS004G033082X = N3.frac (737363555837091577081) (409946365931480845000) := rfl
  have hBridge2 : q11EdgeS004G033082E0U = N3.frac (737363555837091577081) (409946365931480845000) := rfl
  have hInt3 : (409946365931480845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (409946365931480845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (737363555837091577081 : Int) * 409946365931480845000 = (737363555837091577081 : Int) * 409946365931480845000 := rfl
  have hBridge6 : q11EdgeS004G033082X = q11EdgeS004G033082E0U := by simpa only [hBridge1, hBridge2] using N3.eq hInt3 hInt4 hInt5
  exact hBridge6
theorem q11EdgeS004G033082E0LogArgument_exact : q11EdgeS004G033082E0U ^ 2 + q11EdgeS004G033082Y ^ 2 = q11EdgeS004G033082E0LogArgument := by
  have hBridge1 : q11EdgeS004G033082E0U = N3.frac (737363555837091577081) (409946365931480845000) := rfl
  have hInt2 : (409946365931480845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (409946365931480845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (168056022940427598817413414601914025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (737363555837091577081 : Int) * (737363555837091577081 : Int) * (168056022940427598817413414601914025000000 : Int) = (543705013476719667974727674329955764480561 : Int) * 409946365931480845000 * 409946365931480845000 := rfl
  have hBridge6 : (q11EdgeS004G033082E0U * q11EdgeS004G033082E0U) = N3.frac (543705013476719667974727674329955764480561) (168056022940427598817413414601914025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G033082E0U ^ 2) = (q11EdgeS004G033082E0U * q11EdgeS004G033082E0U) := pow_two q11EdgeS004G033082E0U
  have hBridge8 : (q11EdgeS004G033082E0U ^ 2) = N3.frac (543705013476719667974727674329955764480561) (168056022940427598817413414601914025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G033082Y = N3.frac (79923282557500000) (81989273186296169) := rfl
  have hInt10 : (81989273186296169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (81989273186296169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6722240917617103952696536584076561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (79923282557500000 : Int) * (79923282557500000 : Int) * (6722240917617103952696536584076561 : Int) = (6387731094765983740806250000000000 : Int) * 81989273186296169 * 81989273186296169 := rfl
  have hBridge14 : (q11EdgeS004G033082Y * q11EdgeS004G033082Y) = N3.frac (6387731094765983740806250000000000) (6722240917617103952696536584076561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS004G033082Y ^ 2) = (q11EdgeS004G033082Y * q11EdgeS004G033082Y) := pow_two q11EdgeS004G033082Y
  have hBridge16 : (q11EdgeS004G033082Y ^ 2) = N3.frac (6387731094765983740806250000000000) (6722240917617103952696536584076561) := hBridge15.trans hBridge14
  have hInt17 : (168056022940427598817413414601914025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (6722240917617103952696536584076561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (168056022940427598817413414601914025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((543705013476719667974727674329955764480561 : Int) * 6722240917617103952696536584076561 + (6387731094765983740806250000000000 : Int) * 168056022940427598817413414601914025000000) * (168056022940427598817413414601914025000000 : Int) = (703398290845869261494883924329955764480561 : Int) * 168056022940427598817413414601914025000000 * 6722240917617103952696536584076561 := rfl
  have hBridge21 : ((q11EdgeS004G033082E0U ^ 2) + (q11EdgeS004G033082Y ^ 2)) = N3.frac (703398290845869261494883924329955764480561) (168056022940427598817413414601914025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS004G033082E0LogArgument = N3.frac (703398290845869261494883924329955764480561) (168056022940427598817413414601914025000000) := rfl
  have hInt23 : (168056022940427598817413414601914025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (168056022940427598817413414601914025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (703398290845869261494883924329955764480561 : Int) * 168056022940427598817413414601914025000000 = (703398290845869261494883924329955764480561 : Int) * 168056022940427598817413414601914025000000 := rfl
  have hBridge26 : ((q11EdgeS004G033082E0U ^ 2) + (q11EdgeS004G033082Y ^ 2)) = q11EdgeS004G033082E0LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS004G033082E0AtanArgument_exact : q11EdgeS004G033082E0U / q11EdgeS004G033082Y = q11EdgeS004G033082E0AtanArgument := by
  have hBridge1 : q11EdgeS004G033082E0U = N3.frac (737363555837091577081) (409946365931480845000) := rfl
  have hBridge2 : q11EdgeS004G033082Y = N3.frac (79923282557500000) (81989273186296169) := rfl
  have hInt3 : (409946365931480845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (81989273186296169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (399616412787500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (79923282557500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (737363555837091577081 : Int) * 81989273186296169 * (399616412787500000000 : Int) = (737363555837091577081 : Int) * 409946365931480845000 * (79923282557500000 : Int) := rfl
  have hBridge8 : (q11EdgeS004G033082E0U / q11EdgeS004G033082Y) = N3.frac (737363555837091577081) (399616412787500000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS004G033082E0AtanArgument = N3.frac (737363555837091577081) (399616412787500000000) := rfl
  have hInt10 : (399616412787500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (399616412787500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (737363555837091577081 : Int) * 399616412787500000000 = (737363555837091577081 : Int) * 399616412787500000000 := rfl
  have hBridge13 : (q11EdgeS004G033082E0U / q11EdgeS004G033082Y) = q11EdgeS004G033082E0AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS004G033082E0LogK : Int := 2
def q11EdgeS004G033082E0LogDown : Rat := ((287625290889 : Rat) / 274877906944)
def q11EdgeS004G033082E0LogUp : Rat := ((1150501163557 : Rat) / 1099511627776)
def q11EdgeS004G033082E0LogY : Rat := ((12747383945 : Rat) / 562503197833)
theorem q11EdgeS004G033082E0LogK_exact : logRed q11EdgeS004G033082E0LogArgument = q11EdgeS004G033082E0LogK := by
  have hBridge1 : q11EdgeS004G033082E0LogArgument = N3.frac (703398290845869261494883924329955764480561) (168056022940427598817413414601914025000000) := rfl
  have hInt2 : (168056022940427598817413414601914025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (34869814698025229681170835462979027177041 : Int) * 703398290845869261494883924329955764480561 + (-145947569337622398061145806164306351079422 : Int) * 168056022940427598817413414601914025000000 = 1 := rfl
  have hBridge4 : q11EdgeS004G033082E0LogArgument.num = (703398290845869261494883924329955764480561 : Int) ∧ q11EdgeS004G033082E0LogArgument.den = (168056022940427598817413414601914025000000 : Nat) := N3.canonical hInt2 (34869814698025229681170835462979027177041) (-145947569337622398061145806164306351079422) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 139 ≤ 703398290845869261494883924329955764480561 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (703398290845869261494883924329955764480561 : Nat) < 2 ^ (139 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 703398290845869261494883924329955764480561 = 139 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 136 ≤ 168056022940427598817413414601914025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (168056022940427598817413414601914025000000 : Nat) < 2 ^ (136 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 168056022940427598817413414601914025000000 = 136 := N3.log2 hInt8 hInt9
  have hBridge11 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt12 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt13 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge14 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (3 : Int) = (8 : Rat) := hBridge14
  have hBridge16 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge15.trans hBridge11
  have hInt17 : (168056022940427598817413414601914025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1344448183523420790539307316815312200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (703398290845869261494883924329955764480561 : Int) * 1 * (1344448183523420790539307316815312200000000 : Int) = (703398290845869261494883924329955764480561 : Int) * 168056022940427598817413414601914025000000 * (8 : Int) := rfl
  have hBridge22 : (q11EdgeS004G033082E0LogArgument / pow2z (3 : Int)) = N3.frac (703398290845869261494883924329955764480561) (1344448183523420790539307316815312200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (1344448183523420790539307316815312200000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1344448183523420790539307316815312199999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (703398290845869261494883924329955764480561 : Int) * 3 ≤ (4 : Int) * 1344448183523420790539307316815312200000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3267597861556075377672577494271381506558317 rfl
  have hBridge42 : (q11EdgeS004G033082E0LogArgument / pow2z (3 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (1344448183523420790539307316815312200000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1344448183523420790539307316815312199999999 rfl
  have hInt44 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt45 : (703398290845869261494883924329955764480561 : Int) * 3 < (2 : Int) * 1344448183523420790539307316815312200000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 578701494509233796593962860640757106558316 rfl
  have hBridge46 : (q11EdgeS004G033082E0LogArgument / pow2z (3 : Int)) < ((2 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge38] using N3.lt hInt43 hInt44 hInt45
  have hInt47 : (139 : Int) - 136 = 3 := rfl
  have he : (Nat.log2 q11EdgeS004G033082E0LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS004G033082E0LogArgument.den : Int) = 3 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 703398290845869261494883924329955764480561 : Int) - (Nat.log2 168056022940427598817413414601914025000000 : Int)) = 3
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_lower q11EdgeS004G033082E0LogArgument 3 he hBridge42 hBridge46
theorem q11EdgeS004G033082E0LogDown_exact : rdn (q11EdgeS004G033082E0LogArgument / pow2z q11EdgeS004G033082E0LogK) = q11EdgeS004G033082E0LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G033082E0LogK = pow2z (2 : Int) := by simp only [q11EdgeS004G033082E0LogK]
  have hBridge8 : pow2z q11EdgeS004G033082E0LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G033082E0LogArgument = N3.frac (703398290845869261494883924329955764480561) (168056022940427598817413414601914025000000) := rfl
  have hInt10 : (168056022940427598817413414601914025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (672224091761710395269653658407656100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (703398290845869261494883924329955764480561 : Int) * 1 * (672224091761710395269653658407656100000000 : Int) = (703398290845869261494883924329955764480561 : Int) * 168056022940427598817413414601914025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS004G033082E0LogArgument / pow2z q11EdgeS004G033082E0LogK) = N3.frac (703398290845869261494883924329955764480561) (672224091761710395269653658407656100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (672224091761710395269653658407656100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1150501163556 : Int) * 672224091761710395269653658407656100000000 ≤ (703398290845869261494883924329955764480561 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 574867985485610361063967493395016619662336 rfl
  have hInt18 : (703398290845869261494883924329955764480561 : Int) * 1099511627776 < ((1150501163556 : Int)+1) * 672224091761710395269653658407656100000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 97356106276100034205686165012639480337663 rfl
  have hBridge19 : (rdn (q11EdgeS004G033082E0LogArgument / pow2z q11EdgeS004G033082E0LogK)) = N3.frac (1150501163556) 1099511627776 := root129_rdn_cert (1150501163556 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G033082E0LogDown = N3.frac (287625290889) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1150501163556 : Int) * 274877906944 = (287625290889 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS004G033082E0LogArgument / pow2z q11EdgeS004G033082E0LogK)) = q11EdgeS004G033082E0LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G033082E0LogUp_exact : rup (q11EdgeS004G033082E0LogArgument / pow2z q11EdgeS004G033082E0LogK) = q11EdgeS004G033082E0LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G033082E0LogK = pow2z (2 : Int) := by simp only [q11EdgeS004G033082E0LogK]
  have hBridge8 : pow2z q11EdgeS004G033082E0LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G033082E0LogArgument = N3.frac (703398290845869261494883924329955764480561) (168056022940427598817413414601914025000000) := rfl
  have hInt10 : (168056022940427598817413414601914025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (672224091761710395269653658407656100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (703398290845869261494883924329955764480561 : Int) * 1 * (672224091761710395269653658407656100000000 : Int) = (703398290845869261494883924329955764480561 : Int) * 168056022940427598817413414601914025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS004G033082E0LogArgument / pow2z q11EdgeS004G033082E0LogK) = N3.frac (703398290845869261494883924329955764480561) (672224091761710395269653658407656100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (672224091761710395269653658407656100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1150501163557 : Int)-1) * 672224091761710395269653658407656100000000 < (703398290845869261494883924329955764480561 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 574867985485610361063967493395016619662335 rfl
  have hInt18 : (703398290845869261494883924329955764480561 : Int) * 1099511627776 ≤ (1150501163557 : Int) * 672224091761710395269653658407656100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 97356106276100034205686165012639480337664 rfl
  have hBridge19 : (rup (q11EdgeS004G033082E0LogArgument / pow2z q11EdgeS004G033082E0LogK)) = N3.frac (1150501163557) 1099511627776 := root129_rup_cert (1150501163557 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G033082E0LogUp = N3.frac (1150501163557) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1150501163557 : Int) * 1099511627776 = (1150501163557 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS004G033082E0LogArgument / pow2z q11EdgeS004G033082E0LogK)) = q11EdgeS004G033082E0LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G033082E0LogY_exact : logCoordinate q11EdgeS004G033082E0LogDown = q11EdgeS004G033082E0LogY := by
  have hBridge1 : q11EdgeS004G033082E0LogDown = N3.frac (287625290889) (274877906944) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((287625290889 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (12747383945 : Int) * 274877906944 * 1 := rfl
  have hBridge7 : (q11EdgeS004G033082E0LogDown - (1 : Rat)) = N3.frac (12747383945) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((287625290889 : Int) * 1 + (1 : Int) * 274877906944) * (274877906944 : Int) = (562503197833 : Int) * 274877906944 * 1 := rfl
  have hBridge13 : (q11EdgeS004G033082E0LogDown + (1 : Rat)) = N3.frac (562503197833) (274877906944) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (562503197833 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (562503197833 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (12747383945 : Int) * 274877906944 * (562503197833 : Int) = (12747383945 : Int) * 274877906944 * (562503197833 : Int) := rfl
  have hBridge19 : ((q11EdgeS004G033082E0LogDown - (1 : Rat)) / (q11EdgeS004G033082E0LogDown + (1 : Rat))) = N3.frac (12747383945) (562503197833) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS004G033082E0LogDown = ((q11EdgeS004G033082E0LogDown - (1 : Rat)) / (q11EdgeS004G033082E0LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS004G033082E0LogDown = N3.frac (12747383945) (562503197833) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS004G033082E0LogY = N3.frac (12747383945) (562503197833) := rfl
  have hInt23 : (562503197833 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (562503197833 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (12747383945 : Int) * 562503197833 = (12747383945 : Int) * 562503197833 := rfl
  have hBridge26 : logCoordinate q11EdgeS004G033082E0LogDown = q11EdgeS004G033082E0LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS004G033082E0LogH0 : Rat := ((2198151160615795868936082454896816926926645582908092724338238530513932144364686122470577562462038901944526510808898543932 : Rat) / 2197774814073772139140026753648194247127900843875982407055676339133957313310654035552456938846617515333892066583812225157)
def q11EdgeS004G033082E0LogH1 : Rat := ((2316038617305235293222515427941424310585379263867410648329142266018889041193703809178396833994631 : Rat) / 6945974756905197065883874804319375782638536207200977735668719548039726315353631098265648744007413)
def q11EdgeS004G033082E0LogH2 : Rat := ((21960516766420827796118329698503807527139959953496272801752839255758090592 : Rat) / 109762303705116377510357538090090670914381652740579280499708093776874478585)
def q11EdgeS004G033082E0LogH3 : Rat := ((9915364611771257174741254204973731515130616646479 : Rat) / 69379827807045626644001877910301315655058440522453)
def q11EdgeS004G033082E0LogH4 : Rat := ((3481970785472833688722004 : Rat) / 31324574909662762453693011)
def q11EdgeS004G033082E0LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G033082E0LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G033082E0LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G033082E0LogP1 : Rat := ((162495797441243763025 : Rat) / 316409847572351135895889)
def q11EdgeS004G033082E0LogP2 : Rat := ((26404884186065723082749070258462357150625 : Rat) / 100115191640758480005774715599280397770647100321)
def q11EdgeS004G033082E0LogP3 : Rat := ((4290682712158436427211561045657639942353498242578291730640625 : Rat) / 31677432526729113278602464095264262890153435134366314718530474394480369)
def q11EdgeS004G033082E0LogP4 : Rat := ((697217908879543703372676508871357295142246636670460488996927401357234068937890625 : Rat) / 10023051597265796631867063209696068950416358163349174221744184052005377078432368107165438303041)
def q11EdgeS004G033082E0LogP5 : Rat := ((113294980093697884838306082453332940886321084144186362133689391659268485985215933492090249380869140625 : Rat) / 3171392228100681297460356065870410169015729933442976056357397314767615170722444495746691109446778521405327657408098449)
def q11EdgeS004G033082E0LogP6 : Rat := ((18409958136415275822400484791739321024131181755783819747622930352872460369409668704807351280311118268289829179472900390625 : Rat) / 1003459731485475614050011998083177082111036207482282993385602539660106651630336669501256549494796852437026209236490889336741198144573526376161)
theorem q11EdgeS004G033082E0LogH6_exact : hsum (q11EdgeS004G033082E0LogY ^ 2) 6 0 = q11EdgeS004G033082E0LogH6 := by
  have hBridge1 : q11EdgeS004G033082E0LogY = N3.frac (12747383945) (562503197833) := rfl
  have hInt2 : (562503197833 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (562503197833 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (316409847572351135895889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (12747383945 : Int) * (12747383945 : Int) * (316409847572351135895889 : Int) = (162495797441243763025 : Int) * 562503197833 * 562503197833 := rfl
  have hBridge6 : (q11EdgeS004G033082E0LogY * q11EdgeS004G033082E0LogY) = N3.frac (162495797441243763025) (316409847572351135895889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G033082E0LogY ^ 2) = (q11EdgeS004G033082E0LogY * q11EdgeS004G033082E0LogY) := pow_two q11EdgeS004G033082E0LogY
  have hBridge8 : (q11EdgeS004G033082E0LogY ^ 2) = N3.frac (162495797441243763025) (316409847572351135895889) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G033082E0LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS004G033082E0LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS004G033082E0LogH5_exact : hsum (q11EdgeS004G033082E0LogY ^ 2) 5 1 = q11EdgeS004G033082E0LogH5 := by
  have hBridge1 : q11EdgeS004G033082E0LogY = N3.frac (12747383945) (562503197833) := rfl
  have hInt2 : (562503197833 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (562503197833 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (316409847572351135895889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (12747383945 : Int) * (12747383945 : Int) * (316409847572351135895889 : Int) = (162495797441243763025 : Int) * 562503197833 * 562503197833 := rfl
  have hBridge6 : (q11EdgeS004G033082E0LogY * q11EdgeS004G033082E0LogY) = N3.frac (162495797441243763025) (316409847572351135895889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G033082E0LogY ^ 2) = (q11EdgeS004G033082E0LogY * q11EdgeS004G033082E0LogY) := pow_two q11EdgeS004G033082E0LogY
  have hBridge8 : (q11EdgeS004G033082E0LogY ^ 2) = N3.frac (162495797441243763025) (316409847572351135895889) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G033082E0LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G033082E0LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (316409847572351135895889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (162495797441243763025 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 316409847572351135895889 * 1 := rfl
  have hBridge23 : ((q11EdgeS004G033082E0LogY ^ 2) * q11EdgeS004G033082E0LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G033082E0LogY ^ 2) * q11EdgeS004G033082E0LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G033082E0LogY ^ 2) * q11EdgeS004G033082E0LogH6)) = q11EdgeS004G033082E0LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G033082E0LogY ^ 2) 5 0 q11EdgeS004G033082E0LogH6 q11EdgeS004G033082E0LogH5 q11EdgeS004G033082E0LogH6_exact hBridge32
theorem q11EdgeS004G033082E0LogH4_exact : hsum (q11EdgeS004G033082E0LogY ^ 2) 4 2 = q11EdgeS004G033082E0LogH4 := by
  have hBridge1 : q11EdgeS004G033082E0LogY = N3.frac (12747383945) (562503197833) := rfl
  have hInt2 : (562503197833 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (562503197833 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (316409847572351135895889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (12747383945 : Int) * (12747383945 : Int) * (316409847572351135895889 : Int) = (162495797441243763025 : Int) * 562503197833 * 562503197833 := rfl
  have hBridge6 : (q11EdgeS004G033082E0LogY * q11EdgeS004G033082E0LogY) = N3.frac (162495797441243763025) (316409847572351135895889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G033082E0LogY ^ 2) = (q11EdgeS004G033082E0LogY * q11EdgeS004G033082E0LogY) := pow_two q11EdgeS004G033082E0LogY
  have hBridge8 : (q11EdgeS004G033082E0LogY ^ 2) = N3.frac (162495797441243763025) (316409847572351135895889) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G033082E0LogH4 = N3.frac (3481970785472833688722004) (31324574909662762453693011) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G033082E0LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (316409847572351135895889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3480508323295862494854779 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (162495797441243763025 : Int) * (1 : Int) * (3480508323295862494854779 : Int) = (162495797441243763025 : Int) * 316409847572351135895889 * 11 := rfl
  have hBridge23 : ((q11EdgeS004G033082E0LogY ^ 2) * q11EdgeS004G033082E0LogH5) = N3.frac (162495797441243763025) (3480508323295862494854779) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3480508323295862494854779 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (31324574909662762453693011 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3480508323295862494854779 + (162495797441243763025 : Int) * 9) * (31324574909662762453693011 : Int) = (3481970785472833688722004 : Int) * 9 * 3480508323295862494854779 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G033082E0LogY ^ 2) * q11EdgeS004G033082E0LogH5)) = N3.frac (3481970785472833688722004) (31324574909662762453693011) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (31324574909662762453693011 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (31324574909662762453693011 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3481970785472833688722004 : Int) * 31324574909662762453693011 = (3481970785472833688722004 : Int) * 31324574909662762453693011 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G033082E0LogY ^ 2) * q11EdgeS004G033082E0LogH5)) = q11EdgeS004G033082E0LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G033082E0LogY ^ 2) 4 1 q11EdgeS004G033082E0LogH5 q11EdgeS004G033082E0LogH4 q11EdgeS004G033082E0LogH5_exact hBridge32
theorem q11EdgeS004G033082E0LogH3_exact : hsum (q11EdgeS004G033082E0LogY ^ 2) 3 3 = q11EdgeS004G033082E0LogH3 := by
  have hBridge1 : q11EdgeS004G033082E0LogY = N3.frac (12747383945) (562503197833) := rfl
  have hInt2 : (562503197833 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (562503197833 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (316409847572351135895889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (12747383945 : Int) * (12747383945 : Int) * (316409847572351135895889 : Int) = (162495797441243763025 : Int) * 562503197833 * 562503197833 := rfl
  have hBridge6 : (q11EdgeS004G033082E0LogY * q11EdgeS004G033082E0LogY) = N3.frac (162495797441243763025) (316409847572351135895889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G033082E0LogY ^ 2) = (q11EdgeS004G033082E0LogY * q11EdgeS004G033082E0LogY) := pow_two q11EdgeS004G033082E0LogY
  have hBridge8 : (q11EdgeS004G033082E0LogY ^ 2) = N3.frac (162495797441243763025) (316409847572351135895889) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G033082E0LogH3 = N3.frac (9915364611771257174741254204973731515130616646479) (69379827807045626644001877910301315655058440522453) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G033082E0LogH4 = N3.frac (3481970785472833688722004) (31324574909662762453693011) := rfl
  have hInt19 : (316409847572351135895889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (31324574909662762453693011 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (9911403972435089520571696844328759379294062931779 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (162495797441243763025 : Int) * (3481970785472833688722004 : Int) * (9911403972435089520571696844328759379294062931779 : Int) = (565805619452522024222480092138876548079102100 : Int) * 316409847572351135895889 * 31324574909662762453693011 := rfl
  have hBridge23 : ((q11EdgeS004G033082E0LogY ^ 2) * q11EdgeS004G033082E0LogH4) = N3.frac (565805619452522024222480092138876548079102100) (9911403972435089520571696844328759379294062931779) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (9911403972435089520571696844328759379294062931779 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (69379827807045626644001877910301315655058440522453 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 9911403972435089520571696844328759379294062931779 + (565805619452522024222480092138876548079102100 : Int) * 7) * (69379827807045626644001877910301315655058440522453 : Int) = (9915364611771257174741254204973731515130616646479 : Int) * 7 * 9911403972435089520571696844328759379294062931779 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G033082E0LogY ^ 2) * q11EdgeS004G033082E0LogH4)) = N3.frac (9915364611771257174741254204973731515130616646479) (69379827807045626644001877910301315655058440522453) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (69379827807045626644001877910301315655058440522453 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (69379827807045626644001877910301315655058440522453 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (9915364611771257174741254204973731515130616646479 : Int) * 69379827807045626644001877910301315655058440522453 = (9915364611771257174741254204973731515130616646479 : Int) * 69379827807045626644001877910301315655058440522453 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G033082E0LogY ^ 2) * q11EdgeS004G033082E0LogH4)) = q11EdgeS004G033082E0LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G033082E0LogY ^ 2) 3 2 q11EdgeS004G033082E0LogH4 q11EdgeS004G033082E0LogH3 q11EdgeS004G033082E0LogH4_exact hBridge32
theorem q11EdgeS004G033082E0LogH2_exact : hsum (q11EdgeS004G033082E0LogY ^ 2) 2 4 = q11EdgeS004G033082E0LogH2 := by
  have hBridge1 : q11EdgeS004G033082E0LogY = N3.frac (12747383945) (562503197833) := rfl
  have hInt2 : (562503197833 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (562503197833 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (316409847572351135895889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (12747383945 : Int) * (12747383945 : Int) * (316409847572351135895889 : Int) = (162495797441243763025 : Int) * 562503197833 * 562503197833 := rfl
  have hBridge6 : (q11EdgeS004G033082E0LogY * q11EdgeS004G033082E0LogY) = N3.frac (162495797441243763025) (316409847572351135895889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G033082E0LogY ^ 2) = (q11EdgeS004G033082E0LogY * q11EdgeS004G033082E0LogY) := pow_two q11EdgeS004G033082E0LogY
  have hBridge8 : (q11EdgeS004G033082E0LogY ^ 2) = N3.frac (162495797441243763025) (316409847572351135895889) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G033082E0LogH2 = N3.frac (21960516766420827796118329698503807527139959953496272801752839255758090592) (109762303705116377510357538090090670914381652740579280499708093776874478585) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G033082E0LogH3 = N3.frac (9915364611771257174741254204973731515130616646479) (69379827807045626644001877910301315655058440522453) := rfl
  have hInt19 : (316409847572351135895889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (69379827807045626644001877910301315655058440522453 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (21952460741023275502071507618018134182876330548115856099941618755374895717 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (162495797441243763025 : Int) * (9915364611771257174741254204973731515130616646479 : Int) * (21952460741023275502071507618018134182876330548115856099941618755374895717 : Int) = (1611205079510458809364416097134668852725881076083340362244100076638975 : Int) * 316409847572351135895889 * 69379827807045626644001877910301315655058440522453 := rfl
  have hBridge23 : ((q11EdgeS004G033082E0LogY ^ 2) * q11EdgeS004G033082E0LogH3) = N3.frac (1611205079510458809364416097134668852725881076083340362244100076638975) (21952460741023275502071507618018134182876330548115856099941618755374895717) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (21952460741023275502071507618018134182876330548115856099941618755374895717 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (109762303705116377510357538090090670914381652740579280499708093776874478585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 21952460741023275502071507618018134182876330548115856099941618755374895717 + (1611205079510458809364416097134668852725881076083340362244100076638975 : Int) * 5) * (109762303705116377510357538090090670914381652740579280499708093776874478585 : Int) = (21960516766420827796118329698503807527139959953496272801752839255758090592 : Int) * 5 * 21952460741023275502071507618018134182876330548115856099941618755374895717 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G033082E0LogY ^ 2) * q11EdgeS004G033082E0LogH3)) = N3.frac (21960516766420827796118329698503807527139959953496272801752839255758090592) (109762303705116377510357538090090670914381652740579280499708093776874478585) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (109762303705116377510357538090090670914381652740579280499708093776874478585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (109762303705116377510357538090090670914381652740579280499708093776874478585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (21960516766420827796118329698503807527139959953496272801752839255758090592 : Int) * 109762303705116377510357538090090670914381652740579280499708093776874478585 = (21960516766420827796118329698503807527139959953496272801752839255758090592 : Int) * 109762303705116377510357538090090670914381652740579280499708093776874478585 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G033082E0LogY ^ 2) * q11EdgeS004G033082E0LogH3)) = q11EdgeS004G033082E0LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G033082E0LogY ^ 2) 2 3 q11EdgeS004G033082E0LogH3 q11EdgeS004G033082E0LogH2 q11EdgeS004G033082E0LogH3_exact hBridge32
theorem q11EdgeS004G033082E0LogH1_exact : hsum (q11EdgeS004G033082E0LogY ^ 2) 1 5 = q11EdgeS004G033082E0LogH1 := by
  have hBridge1 : q11EdgeS004G033082E0LogY = N3.frac (12747383945) (562503197833) := rfl
  have hInt2 : (562503197833 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (562503197833 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (316409847572351135895889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (12747383945 : Int) * (12747383945 : Int) * (316409847572351135895889 : Int) = (162495797441243763025 : Int) * 562503197833 * 562503197833 := rfl
  have hBridge6 : (q11EdgeS004G033082E0LogY * q11EdgeS004G033082E0LogY) = N3.frac (162495797441243763025) (316409847572351135895889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G033082E0LogY ^ 2) = (q11EdgeS004G033082E0LogY * q11EdgeS004G033082E0LogY) := pow_two q11EdgeS004G033082E0LogY
  have hBridge8 : (q11EdgeS004G033082E0LogY ^ 2) = N3.frac (162495797441243763025) (316409847572351135895889) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G033082E0LogH1 = N3.frac (2316038617305235293222515427941424310585379263867410648329142266018889041193703809178396833994631) (6945974756905197065883874804319375782638536207200977735668719548039726315353631098265648744007413) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G033082E0LogH2 = N3.frac (21960516766420827796118329698503807527139959953496272801752839255758090592) (109762303705116377510357538090090670914381652740579280499708093776874478585) := rfl
  have hInt19 : (316409847572351135895889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (109762303705116377510357538090090670914381652740579280499708093776874478585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (6945974756905197065883874804319375782638536207200977735668719548039726315353631098265648744007413 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (162495797441243763025 : Int) * (21960516766420827796118329698503807527139959953496272801752839255758090592 : Int) * (6945974756905197065883874804319375782638536207200977735668719548039726315353631098265648744007413 : Int) = (713698336836271261223826501632383039200528133751403106235750005646936075826776423180585992160 : Int) * 316409847572351135895889 * 109762303705116377510357538090090670914381652740579280499708093776874478585 := rfl
  have hBridge23 : ((q11EdgeS004G033082E0LogY ^ 2) * q11EdgeS004G033082E0LogH2) = N3.frac (713698336836271261223826501632383039200528133751403106235750005646936075826776423180585992160) (6945974756905197065883874804319375782638536207200977735668719548039726315353631098265648744007413) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (6945974756905197065883874804319375782638536207200977735668719548039726315353631098265648744007413 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (6945974756905197065883874804319375782638536207200977735668719548039726315353631098265648744007413 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 6945974756905197065883874804319375782638536207200977735668719548039726315353631098265648744007413 + (713698336836271261223826501632383039200528133751403106235750005646936075826776423180585992160 : Int) * 3) * (6945974756905197065883874804319375782638536207200977735668719548039726315353631098265648744007413 : Int) = (2316038617305235293222515427941424310585379263867410648329142266018889041193703809178396833994631 : Int) * 3 * 6945974756905197065883874804319375782638536207200977735668719548039726315353631098265648744007413 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G033082E0LogY ^ 2) * q11EdgeS004G033082E0LogH2)) = N3.frac (2316038617305235293222515427941424310585379263867410648329142266018889041193703809178396833994631) (6945974756905197065883874804319375782638536207200977735668719548039726315353631098265648744007413) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (6945974756905197065883874804319375782638536207200977735668719548039726315353631098265648744007413 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (6945974756905197065883874804319375782638536207200977735668719548039726315353631098265648744007413 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2316038617305235293222515427941424310585379263867410648329142266018889041193703809178396833994631 : Int) * 6945974756905197065883874804319375782638536207200977735668719548039726315353631098265648744007413 = (2316038617305235293222515427941424310585379263867410648329142266018889041193703809178396833994631 : Int) * 6945974756905197065883874804319375782638536207200977735668719548039726315353631098265648744007413 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G033082E0LogY ^ 2) * q11EdgeS004G033082E0LogH2)) = q11EdgeS004G033082E0LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G033082E0LogY ^ 2) 1 4 q11EdgeS004G033082E0LogH2 q11EdgeS004G033082E0LogH1 q11EdgeS004G033082E0LogH2_exact hBridge32
theorem q11EdgeS004G033082E0LogH0_exact : hsum (q11EdgeS004G033082E0LogY ^ 2) 0 6 = q11EdgeS004G033082E0LogH0 := by
  have hBridge1 : q11EdgeS004G033082E0LogY = N3.frac (12747383945) (562503197833) := rfl
  have hInt2 : (562503197833 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (562503197833 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (316409847572351135895889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (12747383945 : Int) * (12747383945 : Int) * (316409847572351135895889 : Int) = (162495797441243763025 : Int) * 562503197833 * 562503197833 := rfl
  have hBridge6 : (q11EdgeS004G033082E0LogY * q11EdgeS004G033082E0LogY) = N3.frac (162495797441243763025) (316409847572351135895889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G033082E0LogY ^ 2) = (q11EdgeS004G033082E0LogY * q11EdgeS004G033082E0LogY) := pow_two q11EdgeS004G033082E0LogY
  have hBridge8 : (q11EdgeS004G033082E0LogY ^ 2) = N3.frac (162495797441243763025) (316409847572351135895889) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G033082E0LogH0 = N3.frac (2198151160615795868936082454896816926926645582908092724338238530513932144364686122470577562462038901944526510808898543932) (2197774814073772139140026753648194247127900843875982407055676339133957313310654035552456938846617515333892066583812225157) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G033082E0LogH1 = N3.frac (2316038617305235293222515427941424310585379263867410648329142266018889041193703809178396833994631) (6945974756905197065883874804319375782638536207200977735668719548039726315353631098265648744007413) := rfl
  have hInt19 : (316409847572351135895889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (6945974756905197065883874804319375782638536207200977735668719548039726315353631098265648744007413 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2197774814073772139140026753648194247127900843875982407055676339133957313310654035552456938846617515333892066583812225157 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (162495797441243763025 : Int) * (2316038617305235293222515427941424310585379263867410648329142266018889041193703809178396833994631 : Int) * (2197774814073772139140026753648194247127900843875982407055676339133957313310654035552456938846617515333892066583812225157 : Int) = (376346542023729796055701248622679798744739032110317282562191379974831054032086918120623615421386610634444225086318775 : Int) * 316409847572351135895889 * 6945974756905197065883874804319375782638536207200977735668719548039726315353631098265648744007413 := rfl
  have hBridge23 : ((q11EdgeS004G033082E0LogY ^ 2) * q11EdgeS004G033082E0LogH1) = N3.frac (376346542023729796055701248622679798744739032110317282562191379974831054032086918120623615421386610634444225086318775) (2197774814073772139140026753648194247127900843875982407055676339133957313310654035552456938846617515333892066583812225157) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2197774814073772139140026753648194247127900843875982407055676339133957313310654035552456938846617515333892066583812225157 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2197774814073772139140026753648194247127900843875982407055676339133957313310654035552456938846617515333892066583812225157 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2197774814073772139140026753648194247127900843875982407055676339133957313310654035552456938846617515333892066583812225157 + (376346542023729796055701248622679798744739032110317282562191379974831054032086918120623615421386610634444225086318775 : Int) * 1) * (2197774814073772139140026753648194247127900843875982407055676339133957313310654035552456938846617515333892066583812225157 : Int) = (2198151160615795868936082454896816926926645582908092724338238530513932144364686122470577562462038901944526510808898543932 : Int) * 1 * 2197774814073772139140026753648194247127900843875982407055676339133957313310654035552456938846617515333892066583812225157 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G033082E0LogY ^ 2) * q11EdgeS004G033082E0LogH1)) = N3.frac (2198151160615795868936082454896816926926645582908092724338238530513932144364686122470577562462038901944526510808898543932) (2197774814073772139140026753648194247127900843875982407055676339133957313310654035552456938846617515333892066583812225157) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2197774814073772139140026753648194247127900843875982407055676339133957313310654035552456938846617515333892066583812225157 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2197774814073772139140026753648194247127900843875982407055676339133957313310654035552456938846617515333892066583812225157 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2198151160615795868936082454896816926926645582908092724338238530513932144364686122470577562462038901944526510808898543932 : Int) * 2197774814073772139140026753648194247127900843875982407055676339133957313310654035552456938846617515333892066583812225157 = (2198151160615795868936082454896816926926645582908092724338238530513932144364686122470577562462038901944526510808898543932 : Int) * 2197774814073772139140026753648194247127900843875982407055676339133957313310654035552456938846617515333892066583812225157 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G033082E0LogY ^ 2) * q11EdgeS004G033082E0LogH1)) = q11EdgeS004G033082E0LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G033082E0LogY ^ 2) 0 5 q11EdgeS004G033082E0LogH1 q11EdgeS004G033082E0LogH0 q11EdgeS004G033082E0LogH1_exact hBridge32
theorem q11EdgeS004G033082E0LogP0_exact : (q11EdgeS004G033082E0LogY ^ 2) ^ (0 : Nat) = q11EdgeS004G033082E0LogP0 := by
  have hBridge1 : q11EdgeS004G033082E0LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G033082E0LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS004G033082E0LogP1_exact : (q11EdgeS004G033082E0LogY ^ 2) ^ (1 : Nat) = q11EdgeS004G033082E0LogP1 := by
  have hBridge1 : q11EdgeS004G033082E0LogP1 = N3.frac (162495797441243763025) (316409847572351135895889) := rfl
  have hBridge2 : q11EdgeS004G033082E0LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G033082E0LogY = N3.frac (12747383945) (562503197833) := rfl
  have hInt4 : (562503197833 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (562503197833 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (316409847572351135895889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (12747383945 : Int) * (12747383945 : Int) * (316409847572351135895889 : Int) = (162495797441243763025 : Int) * 562503197833 * 562503197833 := rfl
  have hBridge8 : (q11EdgeS004G033082E0LogY * q11EdgeS004G033082E0LogY) = N3.frac (162495797441243763025) (316409847572351135895889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G033082E0LogY ^ 2) = (q11EdgeS004G033082E0LogY * q11EdgeS004G033082E0LogY) := pow_two q11EdgeS004G033082E0LogY
  have hBridge10 : (q11EdgeS004G033082E0LogY ^ 2) = N3.frac (162495797441243763025) (316409847572351135895889) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (316409847572351135895889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (316409847572351135895889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (162495797441243763025 : Int) * (316409847572351135895889 : Int) = (162495797441243763025 : Int) * 1 * 316409847572351135895889 := rfl
  have hBridge15 : (q11EdgeS004G033082E0LogP0 * (q11EdgeS004G033082E0LogY ^ 2)) = N3.frac (162495797441243763025) (316409847572351135895889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (316409847572351135895889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (316409847572351135895889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (162495797441243763025 : Int) * 316409847572351135895889 = (162495797441243763025 : Int) * 316409847572351135895889 := rfl
  have hBridge19 : (q11EdgeS004G033082E0LogP0 * (q11EdgeS004G033082E0LogY ^ 2)) = q11EdgeS004G033082E0LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G033082E0LogY ^ 2) 0 q11EdgeS004G033082E0LogP0 q11EdgeS004G033082E0LogP1 q11EdgeS004G033082E0LogP0_exact hBridge19
theorem q11EdgeS004G033082E0LogP2_exact : (q11EdgeS004G033082E0LogY ^ 2) ^ (2 : Nat) = q11EdgeS004G033082E0LogP2 := by
  have hBridge1 : q11EdgeS004G033082E0LogP2 = N3.frac (26404884186065723082749070258462357150625) (100115191640758480005774715599280397770647100321) := rfl
  have hBridge2 : q11EdgeS004G033082E0LogP1 = N3.frac (162495797441243763025) (316409847572351135895889) := rfl
  have hBridge3 : q11EdgeS004G033082E0LogY = N3.frac (12747383945) (562503197833) := rfl
  have hInt4 : (562503197833 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (562503197833 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (316409847572351135895889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (12747383945 : Int) * (12747383945 : Int) * (316409847572351135895889 : Int) = (162495797441243763025 : Int) * 562503197833 * 562503197833 := rfl
  have hBridge8 : (q11EdgeS004G033082E0LogY * q11EdgeS004G033082E0LogY) = N3.frac (162495797441243763025) (316409847572351135895889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G033082E0LogY ^ 2) = (q11EdgeS004G033082E0LogY * q11EdgeS004G033082E0LogY) := pow_two q11EdgeS004G033082E0LogY
  have hBridge10 : (q11EdgeS004G033082E0LogY ^ 2) = N3.frac (162495797441243763025) (316409847572351135895889) := hBridge9.trans hBridge8
  have hInt11 : (316409847572351135895889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (316409847572351135895889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (100115191640758480005774715599280397770647100321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (162495797441243763025 : Int) * (162495797441243763025 : Int) * (100115191640758480005774715599280397770647100321 : Int) = (26404884186065723082749070258462357150625 : Int) * 316409847572351135895889 * 316409847572351135895889 := rfl
  have hBridge15 : (q11EdgeS004G033082E0LogP1 * (q11EdgeS004G033082E0LogY ^ 2)) = N3.frac (26404884186065723082749070258462357150625) (100115191640758480005774715599280397770647100321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (100115191640758480005774715599280397770647100321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (100115191640758480005774715599280397770647100321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (26404884186065723082749070258462357150625 : Int) * 100115191640758480005774715599280397770647100321 = (26404884186065723082749070258462357150625 : Int) * 100115191640758480005774715599280397770647100321 := rfl
  have hBridge19 : (q11EdgeS004G033082E0LogP1 * (q11EdgeS004G033082E0LogY ^ 2)) = q11EdgeS004G033082E0LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G033082E0LogY ^ 2) 1 q11EdgeS004G033082E0LogP1 q11EdgeS004G033082E0LogP2 q11EdgeS004G033082E0LogP1_exact hBridge19
theorem q11EdgeS004G033082E0LogP3_exact : (q11EdgeS004G033082E0LogY ^ 2) ^ (3 : Nat) = q11EdgeS004G033082E0LogP3 := by
  have hBridge1 : q11EdgeS004G033082E0LogP3 = N3.frac (4290682712158436427211561045657639942353498242578291730640625) (31677432526729113278602464095264262890153435134366314718530474394480369) := rfl
  have hBridge2 : q11EdgeS004G033082E0LogP2 = N3.frac (26404884186065723082749070258462357150625) (100115191640758480005774715599280397770647100321) := rfl
  have hBridge3 : q11EdgeS004G033082E0LogY = N3.frac (12747383945) (562503197833) := rfl
  have hInt4 : (562503197833 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (562503197833 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (316409847572351135895889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (12747383945 : Int) * (12747383945 : Int) * (316409847572351135895889 : Int) = (162495797441243763025 : Int) * 562503197833 * 562503197833 := rfl
  have hBridge8 : (q11EdgeS004G033082E0LogY * q11EdgeS004G033082E0LogY) = N3.frac (162495797441243763025) (316409847572351135895889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G033082E0LogY ^ 2) = (q11EdgeS004G033082E0LogY * q11EdgeS004G033082E0LogY) := pow_two q11EdgeS004G033082E0LogY
  have hBridge10 : (q11EdgeS004G033082E0LogY ^ 2) = N3.frac (162495797441243763025) (316409847572351135895889) := hBridge9.trans hBridge8
  have hInt11 : (100115191640758480005774715599280397770647100321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (316409847572351135895889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (31677432526729113278602464095264262890153435134366314718530474394480369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (26404884186065723082749070258462357150625 : Int) * (162495797441243763025 : Int) * (31677432526729113278602464095264262890153435134366314718530474394480369 : Int) = (4290682712158436427211561045657639942353498242578291730640625 : Int) * 100115191640758480005774715599280397770647100321 * 316409847572351135895889 := rfl
  have hBridge15 : (q11EdgeS004G033082E0LogP2 * (q11EdgeS004G033082E0LogY ^ 2)) = N3.frac (4290682712158436427211561045657639942353498242578291730640625) (31677432526729113278602464095264262890153435134366314718530474394480369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (31677432526729113278602464095264262890153435134366314718530474394480369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (31677432526729113278602464095264262890153435134366314718530474394480369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (4290682712158436427211561045657639942353498242578291730640625 : Int) * 31677432526729113278602464095264262890153435134366314718530474394480369 = (4290682712158436427211561045657639942353498242578291730640625 : Int) * 31677432526729113278602464095264262890153435134366314718530474394480369 := rfl
  have hBridge19 : (q11EdgeS004G033082E0LogP2 * (q11EdgeS004G033082E0LogY ^ 2)) = q11EdgeS004G033082E0LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G033082E0LogY ^ 2) 2 q11EdgeS004G033082E0LogP2 q11EdgeS004G033082E0LogP3 q11EdgeS004G033082E0LogP2_exact hBridge19
theorem q11EdgeS004G033082E0LogP4_exact : (q11EdgeS004G033082E0LogY ^ 2) ^ (4 : Nat) = q11EdgeS004G033082E0LogP4 := by
  have hBridge1 : q11EdgeS004G033082E0LogP4 = N3.frac (697217908879543703372676508871357295142246636670460488996927401357234068937890625) (10023051597265796631867063209696068950416358163349174221744184052005377078432368107165438303041) := rfl
  have hBridge2 : q11EdgeS004G033082E0LogP3 = N3.frac (4290682712158436427211561045657639942353498242578291730640625) (31677432526729113278602464095264262890153435134366314718530474394480369) := rfl
  have hBridge3 : q11EdgeS004G033082E0LogY = N3.frac (12747383945) (562503197833) := rfl
  have hInt4 : (562503197833 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (562503197833 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (316409847572351135895889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (12747383945 : Int) * (12747383945 : Int) * (316409847572351135895889 : Int) = (162495797441243763025 : Int) * 562503197833 * 562503197833 := rfl
  have hBridge8 : (q11EdgeS004G033082E0LogY * q11EdgeS004G033082E0LogY) = N3.frac (162495797441243763025) (316409847572351135895889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G033082E0LogY ^ 2) = (q11EdgeS004G033082E0LogY * q11EdgeS004G033082E0LogY) := pow_two q11EdgeS004G033082E0LogY
  have hBridge10 : (q11EdgeS004G033082E0LogY ^ 2) = N3.frac (162495797441243763025) (316409847572351135895889) := hBridge9.trans hBridge8
  have hInt11 : (31677432526729113278602464095264262890153435134366314718530474394480369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (316409847572351135895889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (10023051597265796631867063209696068950416358163349174221744184052005377078432368107165438303041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (4290682712158436427211561045657639942353498242578291730640625 : Int) * (162495797441243763025 : Int) * (10023051597265796631867063209696068950416358163349174221744184052005377078432368107165438303041 : Int) = (697217908879543703372676508871357295142246636670460488996927401357234068937890625 : Int) * 31677432526729113278602464095264262890153435134366314718530474394480369 * 316409847572351135895889 := rfl
  have hBridge15 : (q11EdgeS004G033082E0LogP3 * (q11EdgeS004G033082E0LogY ^ 2)) = N3.frac (697217908879543703372676508871357295142246636670460488996927401357234068937890625) (10023051597265796631867063209696068950416358163349174221744184052005377078432368107165438303041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (10023051597265796631867063209696068950416358163349174221744184052005377078432368107165438303041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (10023051597265796631867063209696068950416358163349174221744184052005377078432368107165438303041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (697217908879543703372676508871357295142246636670460488996927401357234068937890625 : Int) * 10023051597265796631867063209696068950416358163349174221744184052005377078432368107165438303041 = (697217908879543703372676508871357295142246636670460488996927401357234068937890625 : Int) * 10023051597265796631867063209696068950416358163349174221744184052005377078432368107165438303041 := rfl
  have hBridge19 : (q11EdgeS004G033082E0LogP3 * (q11EdgeS004G033082E0LogY ^ 2)) = q11EdgeS004G033082E0LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G033082E0LogY ^ 2) 3 q11EdgeS004G033082E0LogP3 q11EdgeS004G033082E0LogP4 q11EdgeS004G033082E0LogP3_exact hBridge19
theorem q11EdgeS004G033082E0LogP5_exact : (q11EdgeS004G033082E0LogY ^ 2) ^ (5 : Nat) = q11EdgeS004G033082E0LogP5 := by
  have hBridge1 : q11EdgeS004G033082E0LogP5 = N3.frac (113294980093697884838306082453332940886321084144186362133689391659268485985215933492090249380869140625) (3171392228100681297460356065870410169015729933442976056357397314767615170722444495746691109446778521405327657408098449) := rfl
  have hBridge2 : q11EdgeS004G033082E0LogP4 = N3.frac (697217908879543703372676508871357295142246636670460488996927401357234068937890625) (10023051597265796631867063209696068950416358163349174221744184052005377078432368107165438303041) := rfl
  have hBridge3 : q11EdgeS004G033082E0LogY = N3.frac (12747383945) (562503197833) := rfl
  have hInt4 : (562503197833 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (562503197833 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (316409847572351135895889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (12747383945 : Int) * (12747383945 : Int) * (316409847572351135895889 : Int) = (162495797441243763025 : Int) * 562503197833 * 562503197833 := rfl
  have hBridge8 : (q11EdgeS004G033082E0LogY * q11EdgeS004G033082E0LogY) = N3.frac (162495797441243763025) (316409847572351135895889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G033082E0LogY ^ 2) = (q11EdgeS004G033082E0LogY * q11EdgeS004G033082E0LogY) := pow_two q11EdgeS004G033082E0LogY
  have hBridge10 : (q11EdgeS004G033082E0LogY ^ 2) = N3.frac (162495797441243763025) (316409847572351135895889) := hBridge9.trans hBridge8
  have hInt11 : (10023051597265796631867063209696068950416358163349174221744184052005377078432368107165438303041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (316409847572351135895889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3171392228100681297460356065870410169015729933442976056357397314767615170722444495746691109446778521405327657408098449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (697217908879543703372676508871357295142246636670460488996927401357234068937890625 : Int) * (162495797441243763025 : Int) * (3171392228100681297460356065870410169015729933442976056357397314767615170722444495746691109446778521405327657408098449 : Int) = (113294980093697884838306082453332940886321084144186362133689391659268485985215933492090249380869140625 : Int) * 10023051597265796631867063209696068950416358163349174221744184052005377078432368107165438303041 * 316409847572351135895889 := rfl
  have hBridge15 : (q11EdgeS004G033082E0LogP4 * (q11EdgeS004G033082E0LogY ^ 2)) = N3.frac (113294980093697884838306082453332940886321084144186362133689391659268485985215933492090249380869140625) (3171392228100681297460356065870410169015729933442976056357397314767615170722444495746691109446778521405327657408098449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3171392228100681297460356065870410169015729933442976056357397314767615170722444495746691109446778521405327657408098449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3171392228100681297460356065870410169015729933442976056357397314767615170722444495746691109446778521405327657408098449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (113294980093697884838306082453332940886321084144186362133689391659268485985215933492090249380869140625 : Int) * 3171392228100681297460356065870410169015729933442976056357397314767615170722444495746691109446778521405327657408098449 = (113294980093697884838306082453332940886321084144186362133689391659268485985215933492090249380869140625 : Int) * 3171392228100681297460356065870410169015729933442976056357397314767615170722444495746691109446778521405327657408098449 := rfl
  have hBridge19 : (q11EdgeS004G033082E0LogP4 * (q11EdgeS004G033082E0LogY ^ 2)) = q11EdgeS004G033082E0LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G033082E0LogY ^ 2) 4 q11EdgeS004G033082E0LogP4 q11EdgeS004G033082E0LogP5 q11EdgeS004G033082E0LogP4_exact hBridge19
theorem q11EdgeS004G033082E0LogP6_exact : (q11EdgeS004G033082E0LogY ^ 2) ^ (6 : Nat) = q11EdgeS004G033082E0LogP6 := by
  have hBridge1 : q11EdgeS004G033082E0LogP6 = N3.frac (18409958136415275822400484791739321024131181755783819747622930352872460369409668704807351280311118268289829179472900390625) (1003459731485475614050011998083177082111036207482282993385602539660106651630336669501256549494796852437026209236490889336741198144573526376161) := rfl
  have hBridge2 : q11EdgeS004G033082E0LogP5 = N3.frac (113294980093697884838306082453332940886321084144186362133689391659268485985215933492090249380869140625) (3171392228100681297460356065870410169015729933442976056357397314767615170722444495746691109446778521405327657408098449) := rfl
  have hBridge3 : q11EdgeS004G033082E0LogY = N3.frac (12747383945) (562503197833) := rfl
  have hInt4 : (562503197833 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (562503197833 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (316409847572351135895889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (12747383945 : Int) * (12747383945 : Int) * (316409847572351135895889 : Int) = (162495797441243763025 : Int) * 562503197833 * 562503197833 := rfl
  have hBridge8 : (q11EdgeS004G033082E0LogY * q11EdgeS004G033082E0LogY) = N3.frac (162495797441243763025) (316409847572351135895889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G033082E0LogY ^ 2) = (q11EdgeS004G033082E0LogY * q11EdgeS004G033082E0LogY) := pow_two q11EdgeS004G033082E0LogY
  have hBridge10 : (q11EdgeS004G033082E0LogY ^ 2) = N3.frac (162495797441243763025) (316409847572351135895889) := hBridge9.trans hBridge8
  have hInt11 : (3171392228100681297460356065870410169015729933442976056357397314767615170722444495746691109446778521405327657408098449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (316409847572351135895889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1003459731485475614050011998083177082111036207482282993385602539660106651630336669501256549494796852437026209236490889336741198144573526376161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (113294980093697884838306082453332940886321084144186362133689391659268485985215933492090249380869140625 : Int) * (162495797441243763025 : Int) * (1003459731485475614050011998083177082111036207482282993385602539660106651630336669501256549494796852437026209236490889336741198144573526376161 : Int) = (18409958136415275822400484791739321024131181755783819747622930352872460369409668704807351280311118268289829179472900390625 : Int) * 3171392228100681297460356065870410169015729933442976056357397314767615170722444495746691109446778521405327657408098449 * 316409847572351135895889 := rfl
  have hBridge15 : (q11EdgeS004G033082E0LogP5 * (q11EdgeS004G033082E0LogY ^ 2)) = N3.frac (18409958136415275822400484791739321024131181755783819747622930352872460369409668704807351280311118268289829179472900390625) (1003459731485475614050011998083177082111036207482282993385602539660106651630336669501256549494796852437026209236490889336741198144573526376161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1003459731485475614050011998083177082111036207482282993385602539660106651630336669501256549494796852437026209236490889336741198144573526376161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1003459731485475614050011998083177082111036207482282993385602539660106651630336669501256549494796852437026209236490889336741198144573526376161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (18409958136415275822400484791739321024131181755783819747622930352872460369409668704807351280311118268289829179472900390625 : Int) * 1003459731485475614050011998083177082111036207482282993385602539660106651630336669501256549494796852437026209236490889336741198144573526376161 = (18409958136415275822400484791739321024131181755783819747622930352872460369409668704807351280311118268289829179472900390625 : Int) * 1003459731485475614050011998083177082111036207482282993385602539660106651630336669501256549494796852437026209236490889336741198144573526376161 := rfl
  have hBridge19 : (q11EdgeS004G033082E0LogP5 * (q11EdgeS004G033082E0LogY ^ 2)) = q11EdgeS004G033082E0LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G033082E0LogY ^ 2) 5 q11EdgeS004G033082E0LogP5 q11EdgeS004G033082E0LogP6 q11EdgeS004G033082E0LogP5_exact hBridge19
def q11EdgeS004G033082E0LogPositive : QI := ⟨((1574089319817 : Rat) / 1099511627776), ((1574089319819 : Rat) / 1099511627776)⟩
theorem q11EdgeS004G033082E0LogPositive_exact : logPos q11EdgeS004G033082E0LogArgument q11EdgeS004G033082E0LogK = q11EdgeS004G033082E0LogPositive := by
  refine q11LogPos082_exact q11EdgeS004G033082E0LogArgument q11EdgeS004G033082E0LogK q11EdgeS004G033082E0LogDown q11EdgeS004G033082E0LogUp q11EdgeS004G033082E0LogY q11EdgeS004G033082E0LogH0 q11EdgeS004G033082E0LogP6 q11EdgeS004G033082E0LogPositive
    q11EdgeS004G033082E0LogDown_exact q11EdgeS004G033082E0LogUp_exact q11EdgeS004G033082E0LogY_exact q11EdgeS004G033082E0LogH0_exact q11EdgeS004G033082E0LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G033082E0LogDown = N3.frac (287625290889) (274877906944) := rfl
  have hBridge5 : q11EdgeS004G033082E0LogUp = N3.frac (1150501163557) (1099511627776) := rfl
  have hBridge6 : q11EdgeS004G033082E0LogY = N3.frac (12747383945) (562503197833) := rfl
  have hBridge7 : q11EdgeS004G033082E0LogH0 = N3.frac (2198151160615795868936082454896816926926645582908092724338238530513932144364686122470577562462038901944526510808898543932) (2197774814073772139140026753648194247127900843875982407055676339133957313310654035552456938846617515333892066583812225157) := rfl
  have hBridge8 : q11EdgeS004G033082E0LogP6 = N3.frac (18409958136415275822400484791739321024131181755783819747622930352872460369409668704807351280311118268289829179472900390625) (1003459731485475614050011998083177082111036207482282993385602539660106651630336669501256549494796852437026209236490889336741198144573526376161) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt11 : (0 : Int) * 274877906944 < (287625290889 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 287625290888 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS004G033082E0LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (562503197833 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 562503197832 rfl
  have hInt15 : (0 : Int) * 562503197833 ≤ (12747383945 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 12747383945 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS004G033082E0LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (562503197833 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2197774814073772139140026753648194247127900843875982407055676339133957313310654035552456938846617515333892066583812225157 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1236255361033323842239246071496282963075398100436779378433266642837485590497359991146983500921252475070743200179463336562811910484781 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (12747383945 : Int) * (2198151160615795868936082454896816926926645582908092724338238530513932144364686122470577562462038901944526510808898543932 : Int) * (1236255361033323842239246071496282963075398100436779378433266642837485590497359991146983500921252475070743200179463336562811910484781 : Int) = (28020676813516912573073141716747870725908960096267787604800572593453691215893822102545744154605829370613086524512222262052653971740 : Int) * 562503197833 * 2197774814073772139140026753648194247127900843875982407055676339133957313310654035552456938846617515333892066583812225157 := rfl
  have hBridge21 : (q11EdgeS004G033082E0LogY * q11EdgeS004G033082E0LogH0) = N3.frac (28020676813516912573073141716747870725908960096267787604800572593453691215893822102545744154605829370613086524512222262052653971740) (1236255361033323842239246071496282963075398100436779378433266642837485590497359991146983500921252475070743200179463336562811910484781) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1236255361033323842239246071496282963075398100436779378433266642837485590497359991146983500921252475070743200179463336562811910484781 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1236255361033323842239246071496282963075398100436779378433266642837485590497359991146983500921252475070743200179463336562811910484781 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (28020676813516912573073141716747870725908960096267787604800572593453691215893822102545744154605829370613086524512222262052653971740 : Int) * (1236255361033323842239246071496282963075398100436779378433266642837485590497359991146983500921252475070743200179463336562811910484781 : Int) = (56041353627033825146146283433495741451817920192535575209601145186907382431787644205091488309211658741226173049024444524105307943480 : Int) * 1 * 1236255361033323842239246071496282963075398100436779378433266642837485590497359991146983500921252475070743200179463336562811910484781 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS004G033082E0LogY * q11EdgeS004G033082E0LogH0)) = N3.frac (56041353627033825146146283433495741451817920192535575209601145186907382431787644205091488309211658741226173049024444524105307943480) (1236255361033323842239246071496282963075398100436779378433266642837485590497359991146983500921252475070743200179463336562811910484781) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (562503197833 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1003459731485475614050011998083177082111036207482282993385602539660106651630336669501256549494796852437026209236490889336741198144573526376161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (564449307857223548296071053313804975007875885090032665470873015820336200439898479588859650302558670090530261948359886607287044335438494842584134558059113 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (12747383945 : Int) * (18409958136415275822400484791739321024131181755783819747622930352872460369409668704807351280311118268289829179472900390625 : Int) * (564449307857223548296071053313804975007875885090032665470873015820336200439898479588859650302558670090530261948359886607287044335438494842584134558059113 : Int) = (234678804776262206871214611194434489448210783887555574741622494294059585945661579975430174028613143618193971089205374002037353515625 : Int) * 562503197833 * 1003459731485475614050011998083177082111036207482282993385602539660106651630336669501256549494796852437026209236490889336741198144573526376161 := rfl
  have hBridge31 : (q11EdgeS004G033082E0LogY * q11EdgeS004G033082E0LogP6) = N3.frac (234678804776262206871214611194434489448210783887555574741622494294059585945661579975430174028613143618193971089205374002037353515625) (564449307857223548296071053313804975007875885090032665470873015820336200439898479588859650302558670090530261948359886607287044335438494842584134558059113) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (562503197833 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (562503197833 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (316409847572351135895889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (12747383945 : Int) * (12747383945 : Int) * (316409847572351135895889 : Int) = (162495797441243763025 : Int) * 562503197833 * 562503197833 := rfl
  have hBridge36 : (q11EdgeS004G033082E0LogY * q11EdgeS004G033082E0LogY) = N3.frac (162495797441243763025) (316409847572351135895889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS004G033082E0LogY ^ 2) = (q11EdgeS004G033082E0LogY * q11EdgeS004G033082E0LogY) := pow_two q11EdgeS004G033082E0LogY
  have hBridge38 : (q11EdgeS004G033082E0LogY ^ 2) = N3.frac (162495797441243763025) (316409847572351135895889) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (316409847572351135895889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (316409847572351135895889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 316409847572351135895889 - (162495797441243763025 : Int) * 1) * (316409847572351135895889 : Int) = (316247351774909892132864 : Int) * 1 * 316409847572351135895889 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS004G033082E0LogY ^ 2)) = N3.frac (316247351774909892132864) (316409847572351135895889) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (564449307857223548296071053313804975007875885090032665470873015820336200439898479588859650302558670090530261948359886607287044335438494842584134558059113 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (316409847572351135895889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (564159428635387873449222651698162833793520291334837360567772958528138499624844071300782289073193843480142202721820489535659814003684794493921722984562688 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (316247351774909892132864 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (234678804776262206871214611194434489448210783887555574741622494294059585945661579975430174028613143618193971089205374002037353515625 : Int) * 316409847572351135895889 * (564159428635387873449222651698162833793520291334837360567772958528138499624844071300782289073193843480142202721820489535659814003684794493921722984562688 : Int) = (234678804776262206871214611194434489448210783887555574741622494294059585945661579975430174028613143618193971089205374002037353515625 : Int) * 564449307857223548296071053313804975007875885090032665470873015820336200439898479588859650302558670090530261948359886607287044335438494842584134558059113 * (316247351774909892132864 : Int) := rfl
  have hBridge49 : ((q11EdgeS004G033082E0LogY * q11EdgeS004G033082E0LogP6) / ((1 : Rat) - (q11EdgeS004G033082E0LogY ^ 2))) = N3.frac (234678804776262206871214611194434489448210783887555574741622494294059585945661579975430174028613143618193971089205374002037353515625) (564159428635387873449222651698162833793520291334837360567772958528138499624844071300782289073193843480142202721820489535659814003684794493921722984562688) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (564159428635387873449222651698162833793520291334837360567772958528138499624844071300782289073193843480142202721820489535659814003684794493921722984562688 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (282079714317693936724611325849081416896760145667418680283886479264069249812422035650391144536596921740071101360910244767829907001842397246960861492281344 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (234678804776262206871214611194434489448210783887555574741622494294059585945661579975430174028613143618193971089205374002037353515625 : Int) * (282079714317693936724611325849081416896760145667418680283886479264069249812422035650391144536596921740071101360910244767829907001842397246960861492281344 : Int) = (234678804776262206871214611194434489448210783887555574741622494294059585945661579975430174028613143618193971089205374002037353515625 : Int) * 1 * 564159428635387873449222651698162833793520291334837360567772958528138499624844071300782289073193843480142202721820489535659814003684794493921722984562688 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS004G033082E0LogY * q11EdgeS004G033082E0LogP6) / ((1 : Rat) - (q11EdgeS004G033082E0LogY ^ 2)))) = N3.frac (234678804776262206871214611194434489448210783887555574741622494294059585945661579975430174028613143618193971089205374002037353515625) (282079714317693936724611325849081416896760145667418680283886479264069249812422035650391144536596921740071101360910244767829907001842397246960861492281344) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge60 : (q11EdgeS004G033082E0LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS004G033082E0LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS004G033082E0LogK : Rat) = N3.frac (2) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS004G033082E0LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((1150501163557 : Int) * 274877906944 - (287625290889 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge70 : (q11EdgeS004G033082E0LogUp - q11EdgeS004G033082E0LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1150501163556 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (287625290889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 274877906944 * (1150501163556 : Int) = (1 : Int) * 1099511627776 * (287625290889 : Int) := rfl
  have hBridge76 : ((q11EdgeS004G033082E0LogUp - q11EdgeS004G033082E0LogDown) / q11EdgeS004G033082E0LogDown) = N3.frac (1) (1150501163556) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (1236255361033323842239246071496282963075398100436779378433266642837485590497359991146983500921252475070743200179463336562811910484781 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (282079714317693936724611325849081416896760145667418680283886479264069249812422035650391144536596921740071101360910244767829907001842397246960861492281344 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (65160414007387299383385216271137807303151593649173715145577776709999996706669490235240354387953888921956424414370266541368708517425593764047959004716990464 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((56041353627033825146146283433495741451817920192535575209601145186907382431787644205091488309211658741226173049024444524105307943480 : Int) * 282079714317693936724611325849081416896760145667418680283886479264069249812422035650391144536596921740071101360910244767829907001842397246960861492281344 - (234678804776262206871214611194434489448210783887555574741622494294059585945661579975430174028613143618193971089205374002037353515625 : Int) * 1236255361033323842239246071496282963075398100436779378433266642837485590497359991146983500921252475070743200179463336562811910484781) * (65160414007387299383385216271137807303151593649173715145577776709999996706669490235240354387953888921956424414370266541368708517425593764047959004716990464 : Int) = (2953821612405114747274192217261272723510660322849904227206518287624775832386009664271940083605645606809761680072907238321176617625864740912122127798311745 : Int) * 1236255361033323842239246071496282963075398100436779378433266642837485590497359991146983500921252475070743200179463336562811910484781 * 282079714317693936724611325849081416896760145667418680283886479264069249812422035650391144536596921740071101360910244767829907001842397246960861492281344 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS004G033082E0LogY * q11EdgeS004G033082E0LogH0)) - ((2 : Rat) * ((q11EdgeS004G033082E0LogY * q11EdgeS004G033082E0LogP6) / ((1 : Rat) - (q11EdgeS004G033082E0LogY ^ 2))))) = N3.frac (2953821612405114747274192217261272723510660322849904227206518287624775832386009664271940083605645606809761680072907238321176617625864740912122127798311745) (65160414007387299383385216271137807303151593649173715145577776709999996706669490235240354387953888921956424414370266541368708517425593764047959004716990464) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS004G033082E0LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (65160414007387299383385216271137807303151593649173715145577776709999996706669490235240354387953888921956424414370266541368708517425593764047959004716990464 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (31070906642621659938519104133194831515861317467295510838307274203300474503836388700123002237297958813646518904862530966457704790795132524513225080832000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((2953821612405114747274192217261272723510660322849904227206518287624775832386009664271940083605645606809761680072907238321176617625864740912122127798311745 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 65160414007387299383385216271137807303151593649173715145577776709999996706669490235240354387953888921956424414370266541368708517425593764047959004716990464) * (31070906642621659938519104133194831515861317467295510838307274203300474503836388700123002237297958813646518904862530966457704790795132524513225080832000000000000000000000 : Int) = (44481914577047187130119895837445803755916581047883761903788578619568377316045888533320796017970092043704786773370450956205552938098838300040289563426136594802930934793013 : Int) * 65160414007387299383385216271137807303151593649173715145577776709999996706669490235240354387953888921956424414370266541368708517425593764047959004716990464 * 500000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS004G033082E0LogY * q11EdgeS004G033082E0LogH0)) - ((2 : Rat) * ((q11EdgeS004G033082E0LogY * q11EdgeS004G033082E0LogP6) / ((1 : Rat) - (q11EdgeS004G033082E0LogY ^ 2))))) + ((q11EdgeS004G033082E0LogK : Rat) * L2.lo)) = N3.frac (44481914577047187130119895837445803755916581047883761903788578619568377316045888533320796017970092043704786773370450956205552938098838300040289563426136594802930934793013) (31070906642621659938519104133194831515861317467295510838307274203300474503836388700123002237297958813646518904862530966457704790795132524513225080832000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (1236255361033323842239246071496282963075398100436779378433266642837485590497359991146983500921252475070743200179463336562811910484781 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (282079714317693936724611325849081416896760145667418680283886479264069249812422035650391144536596921740071101360910244767829907001842397246960861492281344 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (65160414007387299383385216271137807303151593649173715145577776709999996706669490235240354387953888921956424414370266541368708517425593764047959004716990464 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((56041353627033825146146283433495741451817920192535575209601145186907382431787644205091488309211658741226173049024444524105307943480 : Int) * 282079714317693936724611325849081416896760145667418680283886479264069249812422035650391144536596921740071101360910244767829907001842397246960861492281344 + (234678804776262206871214611194434489448210783887555574741622494294059585945661579975430174028613143618193971089205374002037353515625 : Int) * 1236255361033323842239246071496282963075398100436779378433266642837485590497359991146983500921252475070743200179463336562811910484781) * (65160414007387299383385216271137807303151593649173715145577776709999996706669490235240354387953888921956424414370266541368708517425593764047959004716990464 : Int) = (2953821612405114747382613825067905863085161473221732961331591669780826507916639256635795612312541256758410420474126510672782232269077623701063385122530495 : Int) * 1236255361033323842239246071496282963075398100436779378433266642837485590497359991146983500921252475070743200179463336562811910484781 * 282079714317693936724611325849081416896760145667418680283886479264069249812422035650391144536596921740071101360910244767829907001842397246960861492281344 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS004G033082E0LogY * q11EdgeS004G033082E0LogH0)) + ((2 : Rat) * ((q11EdgeS004G033082E0LogY * q11EdgeS004G033082E0LogP6) / ((1 : Rat) - (q11EdgeS004G033082E0LogY ^ 2))))) = N3.frac (2953821612405114747382613825067905863085161473221732961331591669780826507916639256635795612312541256758410420474126510672782232269077623701063385122530495) (65160414007387299383385216271137807303151593649173715145577776709999996706669490235240354387953888921956424414370266541368708517425593764047959004716990464) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (65160414007387299383385216271137807303151593649173715145577776709999996706669490235240354387953888921956424414370266541368708517425593764047959004716990464 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1150501163556 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (65160414007387299383385216271137807303151593649173715145577776709999996706669490235240354387953888921956424414370266541368708517425593764047959004716990464 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((2953821612405114747382613825067905863085161473221732961331591669780826507916639256635795612312541256758410420474126510672782232269077623701063385122530495 : Int) * 1150501163556 + (1 : Int) * 65160414007387299383385216271137807303151593649173715145577776709999996706669490235240354387953888921956424414370266541368708517425593764047959004716990464) * (65160414007387299383385216271137807303151593649173715145577776709999996706669490235240354387953888921956424414370266541368708517425593764047959004716990464 : Int) = (2953821612461751295064137010866248532789406946416088272516194237737499446043942864679074647366569455857166316493197415538757446790339684557931800063567039 : Int) * 65160414007387299383385216271137807303151593649173715145577776709999996706669490235240354387953888921956424414370266541368708517425593764047959004716990464 * 1150501163556 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS004G033082E0LogY * q11EdgeS004G033082E0LogH0)) + ((2 : Rat) * ((q11EdgeS004G033082E0LogY * q11EdgeS004G033082E0LogP6) / ((1 : Rat) - (q11EdgeS004G033082E0LogY ^ 2))))) + ((q11EdgeS004G033082E0LogUp - q11EdgeS004G033082E0LogDown) / q11EdgeS004G033082E0LogDown)) = N3.frac (2953821612461751295064137010866248532789406946416088272516194237737499446043942864679074647366569455857166316493197415538757446790339684557931800063567039) (65160414007387299383385216271137807303151593649173715145577776709999996706669490235240354387953888921956424414370266541368708517425593764047959004716990464) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS004G033082E0LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (65160414007387299383385216271137807303151593649173715145577776709999996706669490235240354387953888921956424414370266541368708517425593764047959004716990464 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (31070906642621659938519104133194831515861317467295510838307274203300474503836388700123002237297958813646518904862530966457704790795132524513225080832000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((2953821612461751295064137010866248532789406946416088272516194237737499446043942864679074647366569455857166316493197415538757446790339684557931800063567039 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 65160414007387299383385216271137807303151593649173715145577776709999996706669490235240354387953888921956424414370266541368708517425593764047959004716990464) * (31070906642621659938519104133194831515861317467295510838307274203300474503836388700123002237297958813646518904862530966457704790795132524513225080832000000000000000000000 : Int) = (44481914577074193540680630405860372851549857537193291999802591498659197172665288917187647136617792749003155868789475402245465008369956214587516988667657706066251818548427 : Int) * 65160414007387299383385216271137807303151593649173715145577776709999996706669490235240354387953888921956424414370266541368708517425593764047959004716990464 * 250000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS004G033082E0LogY * q11EdgeS004G033082E0LogH0)) + ((2 : Rat) * ((q11EdgeS004G033082E0LogY * q11EdgeS004G033082E0LogP6) / ((1 : Rat) - (q11EdgeS004G033082E0LogY ^ 2))))) + ((q11EdgeS004G033082E0LogUp - q11EdgeS004G033082E0LogDown) / q11EdgeS004G033082E0LogDown)) + ((q11EdgeS004G033082E0LogK : Rat) * L2.hi)) = N3.frac (44481914577074193540680630405860372851549857537193291999802591498659197172665288917187647136617792749003155868789475402245465008369956214587516988667657706066251818548427) (31070906642621659938519104133194831515861317467295510838307274203300474503836388700123002237297958813646518904862530966457704790795132524513225080832000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (31070906642621659938519104133194831515861317467295510838307274203300474503836388700123002237297958813646518904862530966457704790795132524513225080832000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (1574089319817 : Int) * 31070906642621659938519104133194831515861317467295510838307274203300474503836388700123002237297958813646518904862530966457704790795132524513225080832000000000000000000000 ≤ (44481914577047187130119895837445803755916581047883761903788578619568377316045888533320796017970092043704786773370450956205552938098838300040289563426136594802930934793013 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 20299494705189926992756669906438359830615052864348061042423101083397259153560268566041633323067438366646237836235023377500627946514917757188118446948334049971037261529088 rfl
  have hInt114 : (44481914577047187130119895837445803755916581047883761903788578619568377316045888533320796017970092043704786773370450956205552938098838300040289563426136594802930934793013 : Int) * 1099511627776 < ((1574089319817 : Int)+1) * 31070906642621659938519104133194831515861317467295510838307274203300474503836388700123002237297958813646518904862530966457704790795132524513225080832000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10771411937431732945762434226756471685246264602947449795884173119903215350276120134081368914230520447000281068627507588957076844280214767325106633883665950028962738470911 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS004G033082E0LogY * q11EdgeS004G033082E0LogH0)) - ((2 : Rat) * ((q11EdgeS004G033082E0LogY * q11EdgeS004G033082E0LogP6) / ((1 : Rat) - (q11EdgeS004G033082E0LogY ^ 2))))) + ((q11EdgeS004G033082E0LogK : Rat) * L2.lo))) = N3.frac (1574089319817) 1099511627776 := root129_rdn_cert (1574089319817 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (31070906642621659938519104133194831515861317467295510838307274203300474503836388700123002237297958813646518904862530966457704790795132524513225080832000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((1574089319819 : Int)-1) * 31070906642621659938519104133194831515861317467295510838307274203300474503836388700123002237297958813646518904862530966457704790795132524513225080832000000000000000000000 < (44481914577074193540680630405860372851549857537193291999802591498659197172665288917187647136617792749003155868789475402245465008369956214587516988667657706066251818548427 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 18922450498588489282013267706611574627745833575081420199091442370076629216244602577698541448042551415223952394652889858749879018776281587649120353518686711301160254308351 rfl
  have hInt118 : (44481914577074193540680630405860372851549857537193291999802591498659197172665288917187647136617792749003155868789475402245465008369956214587516988667657706066251818548427 : Int) * 1099511627776 ≤ (1574089319819 : Int) * 31070906642621659938519104133194831515861317467295510838307274203300474503836388700123002237297958813646518904862530966457704790795132524513225080832000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 12148456144033170656505836426583256888115483892214090639215831833223845287591786122424460789255407398422566510209641107707825772018850936864104727313313288698839745691648 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS004G033082E0LogY * q11EdgeS004G033082E0LogH0)) + ((2 : Rat) * ((q11EdgeS004G033082E0LogY * q11EdgeS004G033082E0LogP6) / ((1 : Rat) - (q11EdgeS004G033082E0LogY ^ 2))))) + ((q11EdgeS004G033082E0LogUp - q11EdgeS004G033082E0LogDown) / q11EdgeS004G033082E0LogDown)) + ((q11EdgeS004G033082E0LogK : Rat) * L2.hi))) = N3.frac (1574089319819) 1099511627776 := root129_rup_cert (1574089319819 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS004G033082E0LogPositive.lo = N3.frac (1574089319817) (1099511627776) := rfl
  have hBridge121 : q11EdgeS004G033082E0LogPositive.hi = N3.frac (1574089319819) (1099511627776) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1574089319817 : Int) * 1099511627776 = (1574089319817 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS004G033082E0LogY * q11EdgeS004G033082E0LogH0)) - ((2 : Rat) * ((q11EdgeS004G033082E0LogY * q11EdgeS004G033082E0LogP6) / ((1 : Rat) - (q11EdgeS004G033082E0LogY ^ 2))))) + ((q11EdgeS004G033082E0LogK : Rat) * L2.lo))) = q11EdgeS004G033082E0LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1574089319819 : Int) * 1099511627776 = (1574089319819 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS004G033082E0LogY * q11EdgeS004G033082E0LogH0)) + ((2 : Rat) * ((q11EdgeS004G033082E0LogY * q11EdgeS004G033082E0LogP6) / ((1 : Rat) - (q11EdgeS004G033082E0LogY ^ 2))))) + ((q11EdgeS004G033082E0LogUp - q11EdgeS004G033082E0LogDown) / q11EdgeS004G033082E0LogDown)) + ((q11EdgeS004G033082E0LogK : Rat) * L2.hi))) = q11EdgeS004G033082E0LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS004G033082E0LogValue : QI := ⟨((1574089319817 : Rat) / 1099511627776), ((1574089319819 : Rat) / 1099511627776)⟩
theorem q11EdgeS004G033082E0LogValue_exact : logI q11EdgeS004G033082E0LogArgument = q11EdgeS004G033082E0LogValue := by
  refine q11LogI082_exact q11EdgeS004G033082E0LogArgument q11EdgeS004G033082E0LogK q11EdgeS004G033082E0LogPositive q11EdgeS004G033082E0LogValue q11EdgeS004G033082E0LogK_exact q11EdgeS004G033082E0LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G033082E0LogArgument = N3.frac (703398290845869261494883924329955764480561) (168056022940427598817413414601914025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (168056022940427598817413414601914025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 168056022940427598817413414601914024999999 rfl
  have hInt7 : (0 : Int) * 168056022940427598817413414601914025000000 < (703398290845869261494883924329955764480561 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 703398290845869261494883924329955764480560 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS004G033082E0LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G033082E0LogPositive.lo = N3.frac (1574089319817) (1099511627776) := rfl
  have hBridge10 : q11EdgeS004G033082E0LogPositive.hi = N3.frac (1574089319819) (1099511627776) := rfl
  have hBridge11 : q11EdgeS004G033082E0LogValue.lo = N3.frac (1574089319817) (1099511627776) := rfl
  have hBridge12 : q11EdgeS004G033082E0LogValue.hi = N3.frac (1574089319819) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1574089319817 : Int) * 1099511627776 = (1574089319817 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS004G033082E0LogPositive.lo = q11EdgeS004G033082E0LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1574089319819 : Int) * 1099511627776 = (1574089319819 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS004G033082E0LogPositive.hi = q11EdgeS004G033082E0LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS004G033082E0AtanMagnitude : Rat := ((737363555837091577081 : Rat) / 399616412787500000000)
def q11EdgeS004G033082E0AtanReduced : Rat := ((399616412787500000000 : Rat) / 737363555837091577081)
def q11EdgeS004G033082E0AtanRatio : Rat := ((61869269737908422919 : Rat) / 1874343524461683154162)
def q11EdgeS004G033082E0AtanDown : Rat := ((36293230451 : Rat) / 1099511627776)
def q11EdgeS004G033082E0AtanUp : Rat := ((9073307613 : Rat) / 274877906944)
def q11EdgeS004G033082E0AtanIndex : Nat := 2
theorem q11EdgeS004G033082E0AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS004G033082E0AtanArgument = q11EdgeS004G033082E0AtanMagnitude := by
  have hBridge1 : q11EdgeS004G033082E0AtanArgument = N3.frac (737363555837091577081) (399616412787500000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (399616412787500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 399616412787499999999 rfl
  have hInt5 : (0 : Int) * 399616412787500000000 ≤ (737363555837091577081 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 737363555837091577081 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS004G033082E0AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G033082E0AtanMagnitude = N3.frac (737363555837091577081) (399616412787500000000) := rfl
  have hInt8 : (399616412787500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (399616412787500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (737363555837091577081 : Int) * 399616412787500000000 = (737363555837091577081 : Int) * 399616412787500000000 := rfl
  have hBridge11 : q11EdgeS004G033082E0AtanArgument = q11EdgeS004G033082E0AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G033082E0AtanReduced_exact : q11AtanPArg082 q11EdgeS004G033082E0AtanMagnitude = q11EdgeS004G033082E0AtanReduced := by
  have hBridge1 : q11EdgeS004G033082E0AtanMagnitude = N3.frac (737363555837091577081) (399616412787500000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (399616412787500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 399616412787499999999 rfl
  have hInt5 : (1 : Int) * 399616412787500000000 < (737363555837091577081 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 337747143049591577080 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS004G033082E0AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (399616412787500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (737363555837091577081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (737363555837091577081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 399616412787500000000 * (737363555837091577081 : Int) = (399616412787500000000 : Int) * 1 * (737363555837091577081 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS004G033082E0AtanMagnitude) = N3.frac (399616412787500000000) (737363555837091577081) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS004G033082E0AtanReduced = N3.frac (399616412787500000000) (737363555837091577081) := rfl
  have hInt14 : (737363555837091577081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (737363555837091577081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (399616412787500000000 : Int) * 737363555837091577081 = (399616412787500000000 : Int) * 737363555837091577081 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS004G033082E0AtanMagnitude) = q11EdgeS004G033082E0AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS004G033082E0AtanIndex_exact : atIdx q11EdgeS004G033082E0AtanReduced = q11EdgeS004G033082E0AtanIndex := by
  have hBridge1 : q11EdgeS004G033082E0AtanReduced = N3.frac (399616412787500000000) (737363555837091577081) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (737363555837091577081 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 737363555837091577080 rfl
  have hInt12 : (1 : Int) * 737363555837091577081 ≤ (399616412787500000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2459567746462908422919 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS004G033082E0AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt23 : 0 < (737363555837091577081 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 737363555837091577080 rfl
  have hInt24 : (3 : Int) * 737363555837091577081 ≤ (399616412787500000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 984840634788725268757 rfl
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS004G033082E0AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := rfl
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (737363555837091577081 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 737363555837091577080 rfl
  have hInt35 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt36 : (399616412787500000000 : Int) * 8 < (5 : Int) * 737363555837091577081 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 489886476885457885404 rfl
  have hBridge37 : q11EdgeS004G033082E0AtanReduced < ((5 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge33] using N3.lt hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_pos hBridge37, q11EdgeS004G033082E0AtanIndex]
theorem q11EdgeS004G033082E0AtanRatio_exact : (q11EdgeS004G033082E0AtanReduced - (q11EdgeS004G033082E0AtanIndex : Rat) / 4) / (1 + q11EdgeS004G033082E0AtanReduced * ((q11EdgeS004G033082E0AtanIndex : Rat) / 4)) = q11EdgeS004G033082E0AtanRatio := by
  have hBridge1 : q11EdgeS004G033082E0AtanReduced = N3.frac (399616412787500000000) (737363555837091577081) := rfl
  have hBridge2 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge3 : (q11EdgeS004G033082E0AtanIndex : Rat) = (2 : Rat) := by simp only [q11EdgeS004G033082E0AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS004G033082E0AtanIndex : Rat) = N3.frac (2) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2 : Int) * 1 * (2 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS004G033082E0AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (2) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (737363555837091577081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1474727111674183154162 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((399616412787500000000 : Int) * 2 - (1 : Int) * 737363555837091577081) * (1474727111674183154162 : Int) = (61869269737908422919 : Int) * 737363555837091577081 * 2 := rfl
  have hBridge16 : (q11EdgeS004G033082E0AtanReduced - ((q11EdgeS004G033082E0AtanIndex : Rat) / (4 : Rat))) = N3.frac (61869269737908422919) (1474727111674183154162) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (737363555837091577081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (737363555837091577081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (399616412787500000000 : Int) * (1 : Int) * (737363555837091577081 : Int) = (199808206393750000000 : Int) * 737363555837091577081 * 2 := rfl
  have hBridge22 : (q11EdgeS004G033082E0AtanReduced * ((q11EdgeS004G033082E0AtanIndex : Rat) / (4 : Rat))) = N3.frac (199808206393750000000) (737363555837091577081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (737363555837091577081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (737363555837091577081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 737363555837091577081 + (199808206393750000000 : Int) * 1) * (737363555837091577081 : Int) = (937171762230841577081 : Int) * 1 * 737363555837091577081 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS004G033082E0AtanReduced * ((q11EdgeS004G033082E0AtanIndex : Rat) / (4 : Rat)))) = N3.frac (937171762230841577081) (737363555837091577081) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1474727111674183154162 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (737363555837091577081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1874343524461683154162 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (937171762230841577081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (61869269737908422919 : Int) * 737363555837091577081 * (1874343524461683154162 : Int) = (61869269737908422919 : Int) * 1474727111674183154162 * (937171762230841577081 : Int) := rfl
  have hBridge33 : ((q11EdgeS004G033082E0AtanReduced - ((q11EdgeS004G033082E0AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G033082E0AtanReduced * ((q11EdgeS004G033082E0AtanIndex : Rat) / (4 : Rat))))) = N3.frac (61869269737908422919) (1874343524461683154162) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS004G033082E0AtanRatio = N3.frac (61869269737908422919) (1874343524461683154162) := rfl
  have hInt35 : (1874343524461683154162 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (1874343524461683154162 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (61869269737908422919 : Int) * 1874343524461683154162 = (61869269737908422919 : Int) * 1874343524461683154162 := rfl
  have hBridge38 : ((q11EdgeS004G033082E0AtanReduced - ((q11EdgeS004G033082E0AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G033082E0AtanReduced * ((q11EdgeS004G033082E0AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS004G033082E0AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS004G033082E0AtanDown_exact : rdn q11EdgeS004G033082E0AtanRatio = q11EdgeS004G033082E0AtanDown := by
  have hBridge1 : q11EdgeS004G033082E0AtanRatio = N3.frac (61869269737908422919) (1874343524461683154162) := rfl
  have hInt2 : 0 < (1874343524461683154162 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (36293230451 : Int) * 1874343524461683154162 ≤ (61869269737908422919 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1212684543944689611082 rfl
  have hInt4 : (61869269737908422919 : Int) * 1099511627776 < ((36293230451 : Int)+1) * 1874343524461683154162 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 661658980516993543079 rfl
  have hBridge5 : (rdn q11EdgeS004G033082E0AtanRatio) = N3.frac (36293230451) 1099511627776 := root129_rdn_cert (36293230451 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G033082E0AtanDown = N3.frac (36293230451) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (36293230451 : Int) * 1099511627776 = (36293230451 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS004G033082E0AtanRatio) = q11EdgeS004G033082E0AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS004G033082E0AtanUp_exact : rup q11EdgeS004G033082E0AtanRatio = q11EdgeS004G033082E0AtanUp := by
  have hBridge1 : q11EdgeS004G033082E0AtanRatio = N3.frac (61869269737908422919) (1874343524461683154162) := rfl
  have hInt2 : 0 < (1874343524461683154162 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((36293230452 : Int)-1) * 1874343524461683154162 < (61869269737908422919 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1212684543944689611081 rfl
  have hInt4 : (61869269737908422919 : Int) * 1099511627776 ≤ (36293230452 : Int) * 1874343524461683154162 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 661658980516993543080 rfl
  have hBridge5 : (rup q11EdgeS004G033082E0AtanRatio) = N3.frac (36293230452) 1099511627776 := root129_rup_cert (36293230452 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G033082E0AtanUp = N3.frac (9073307613) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (36293230452 : Int) * 274877906944 = (9073307613 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS004G033082E0AtanRatio) = q11EdgeS004G033082E0AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS004G033082E0AtanH0 : Rat := ((8944248335770224013644983722853480999978019300483615498805190085425042708237938206412852377917953403749622906714666987579053 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS004G033082E0AtanH1 : Rat := ((2465453469720753729168320739685541718567994402201149568101272694988541696424150346654478170278392987 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS004G033082E0AtanH2 : Rat := ((1223472904210593588531939241121689530381252442716011994072875522555892256093 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS004G033082E0AtanH3 : Rat := ((144566156958125439199529143926958078630616066050735 : Rat) / (693 * 2 ^ 160))
def q11EdgeS004G033082E0AtanH4 : Rat := ((13286329228571796378797327 : Rat) / (99 * 2 ^ 80))
def q11EdgeS004G033082E0AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G033082E0AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G033082E0AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G033082E0AtanP1 : Rat := ((1317198576569393663401 : Rat) / (1 * 2 ^ 80))
def q11EdgeS004G033082E0AtanP2 : Rat := ((1735012090116436821554650177873211286886801 : Rat) / (1 * 2 ^ 160))
def q11EdgeS004G033082E0AtanP3 : Rat := ((2285355455432059145582175226942511400540665795935953213783670201 : Rat) / (1 * 2 ^ 240))
def q11EdgeS004G033082E0AtanP4 : Rat := ((3010266952850206686250538842075093588011035739275801110022063858774057080058588013601 : Rat) / (1 * 2 ^ 320))
def q11EdgeS004G033082E0AtanP5 : Rat := ((3965119345388178316533233065498221087394249082876721546182868536102778288082012785639946404951661003917001 : Rat) / (1 * 2 ^ 400))
def q11EdgeS004G033082E0AtanP6 : Rat := ((5222849557673074475664401716599062088175453926754564870659253612195436674343683969363831251267897232874930244730750609935380401 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS004G033082E0AtanH6_exact : hsum (-q11EdgeS004G033082E0AtanDown ^ 2) 6 0 = q11EdgeS004G033082E0AtanH6 := by
  have hBridge1 : q11EdgeS004G033082E0AtanDown = N3.frac (36293230451) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (36293230451 : Int) * (36293230451 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1317198576569393663401 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G033082E0AtanDown * q11EdgeS004G033082E0AtanDown) = N3.frac (1317198576569393663401) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G033082E0AtanDown ^ 2) = (q11EdgeS004G033082E0AtanDown * q11EdgeS004G033082E0AtanDown) := pow_two q11EdgeS004G033082E0AtanDown
  have hBridge8 : (q11EdgeS004G033082E0AtanDown ^ 2) = N3.frac (1317198576569393663401) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G033082E0AtanDown ^ 2)) = N3.frac (-1317198576569393663401) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1317198576569393663401) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G033082E0AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS004G033082E0AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS004G033082E0AtanH5_exact : hsum (-q11EdgeS004G033082E0AtanDown ^ 2) 5 1 = q11EdgeS004G033082E0AtanH5 := by
  have hBridge1 : q11EdgeS004G033082E0AtanDown = N3.frac (36293230451) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (36293230451 : Int) * (36293230451 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1317198576569393663401 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G033082E0AtanDown * q11EdgeS004G033082E0AtanDown) = N3.frac (1317198576569393663401) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G033082E0AtanDown ^ 2) = (q11EdgeS004G033082E0AtanDown * q11EdgeS004G033082E0AtanDown) := pow_two q11EdgeS004G033082E0AtanDown
  have hBridge8 : (q11EdgeS004G033082E0AtanDown ^ 2) = N3.frac (1317198576569393663401) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G033082E0AtanDown ^ 2)) = N3.frac (-1317198576569393663401) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1317198576569393663401) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G033082E0AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G033082E0AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-1317198576569393663401 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS004G033082E0AtanDown ^ 2)) * q11EdgeS004G033082E0AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G033082E0AtanDown ^ 2)) * q11EdgeS004G033082E0AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G033082E0AtanDown ^ 2)) * q11EdgeS004G033082E0AtanH6)) = q11EdgeS004G033082E0AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G033082E0AtanDown ^ 2) 5 0 q11EdgeS004G033082E0AtanH6 q11EdgeS004G033082E0AtanH5 q11EdgeS004G033082E0AtanH6_exact hBridge33
private theorem root158SharedFracBridge_0e0449e6d63d0dd4 : q11EdgeS004G033082E0AtanH4 = N3.frac (13286329228571796378797327) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS004G033082E0AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G033082E0AtanH4_exact : hsum (-q11EdgeS004G033082E0AtanDown ^ 2) 4 2 = q11EdgeS004G033082E0AtanH4 := by
  have hBridge1 : q11EdgeS004G033082E0AtanDown = N3.frac (36293230451) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (36293230451 : Int) * (36293230451 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1317198576569393663401 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G033082E0AtanDown * q11EdgeS004G033082E0AtanDown) = N3.frac (1317198576569393663401) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G033082E0AtanDown ^ 2) = (q11EdgeS004G033082E0AtanDown * q11EdgeS004G033082E0AtanDown) := pow_two q11EdgeS004G033082E0AtanDown
  have hBridge8 : (q11EdgeS004G033082E0AtanDown ^ 2) = N3.frac (1317198576569393663401) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G033082E0AtanDown ^ 2)) = N3.frac (-1317198576569393663401) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1317198576569393663401) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G033082E0AtanH4 = N3.frac (13286329228571796378797327) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_0e0449e6d63d0dd4
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G033082E0AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-1317198576569393663401 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-1317198576569393663401 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS004G033082E0AtanDown ^ 2)) * q11EdgeS004G033082E0AtanH5) = N3.frac (-1317198576569393663401) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-1317198576569393663401 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13286329228571796378797327 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G033082E0AtanDown ^ 2)) * q11EdgeS004G033082E0AtanH5)) = N3.frac (13286329228571796378797327) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13286329228571796378797327 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13286329228571796378797327 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G033082E0AtanDown ^ 2)) * q11EdgeS004G033082E0AtanH5)) = q11EdgeS004G033082E0AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G033082E0AtanDown ^ 2) 4 1 q11EdgeS004G033082E0AtanH5 q11EdgeS004G033082E0AtanH4 q11EdgeS004G033082E0AtanH5_exact hBridge33
private theorem root158SharedFracBridge_6961bec81f9bdd9d : q11EdgeS004G033082E0AtanH3 = N3.frac (144566156958125439199529143926958078630616066050735) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS004G033082E0AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G033082E0AtanH3_exact : hsum (-q11EdgeS004G033082E0AtanDown ^ 2) 3 3 = q11EdgeS004G033082E0AtanH3 := by
  have hBridge1 : q11EdgeS004G033082E0AtanDown = N3.frac (36293230451) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (36293230451 : Int) * (36293230451 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1317198576569393663401 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G033082E0AtanDown * q11EdgeS004G033082E0AtanDown) = N3.frac (1317198576569393663401) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G033082E0AtanDown ^ 2) = (q11EdgeS004G033082E0AtanDown * q11EdgeS004G033082E0AtanDown) := pow_two q11EdgeS004G033082E0AtanDown
  have hBridge8 : (q11EdgeS004G033082E0AtanDown ^ 2) = N3.frac (1317198576569393663401) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G033082E0AtanDown ^ 2)) = N3.frac (-1317198576569393663401) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1317198576569393663401) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G033082E0AtanH3 = N3.frac (144566156958125439199529143926958078630616066050735) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_6961bec81f9bdd9d
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G033082E0AtanH4 = N3.frac (13286329228571796378797327) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_0e0449e6d63d0dd4
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-1317198576569393663401 : Int) * (13286329228571796378797327 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-17500733947707100376522073136277187903036529127 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G033082E0AtanDown ^ 2)) * q11EdgeS004G033082E0AtanH4) = N3.frac (-17500733947707100376522073136277187903036529127) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-17500733947707100376522073136277187903036529127 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144566156958125439199529143926958078630616066050735 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G033082E0AtanDown ^ 2)) * q11EdgeS004G033082E0AtanH4)) = N3.frac (144566156958125439199529143926958078630616066050735) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144566156958125439199529143926958078630616066050735 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144566156958125439199529143926958078630616066050735 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G033082E0AtanDown ^ 2)) * q11EdgeS004G033082E0AtanH4)) = q11EdgeS004G033082E0AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G033082E0AtanDown ^ 2) 3 2 q11EdgeS004G033082E0AtanH4 q11EdgeS004G033082E0AtanH3 q11EdgeS004G033082E0AtanH4_exact hBridge33
private theorem root158SharedFracBridge_8aa34876887817dc : q11EdgeS004G033082E0AtanH2 = N3.frac (1223472904210593588531939241121689530381252442716011994072875522555892256093) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS004G033082E0AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G033082E0AtanH2_exact : hsum (-q11EdgeS004G033082E0AtanDown ^ 2) 2 4 = q11EdgeS004G033082E0AtanH2 := by
  have hBridge1 : q11EdgeS004G033082E0AtanDown = N3.frac (36293230451) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (36293230451 : Int) * (36293230451 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1317198576569393663401 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G033082E0AtanDown * q11EdgeS004G033082E0AtanDown) = N3.frac (1317198576569393663401) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G033082E0AtanDown ^ 2) = (q11EdgeS004G033082E0AtanDown * q11EdgeS004G033082E0AtanDown) := pow_two q11EdgeS004G033082E0AtanDown
  have hBridge8 : (q11EdgeS004G033082E0AtanDown ^ 2) = N3.frac (1317198576569393663401) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G033082E0AtanDown ^ 2)) = N3.frac (-1317198576569393663401) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1317198576569393663401) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G033082E0AtanH2 = N3.frac (1223472904210593588531939241121689530381252442716011994072875522555892256093) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_8aa34876887817dc
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G033082E0AtanH3 = N3.frac (144566156958125439199529143926958078630616066050735) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_6961bec81f9bdd9d
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-1317198576569393663401 : Int) * (144566156958125439199529143926958078630616066050735 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-190422336165350373857185378630600217438779563758388781079514987978649735 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G033082E0AtanDown ^ 2)) * q11EdgeS004G033082E0AtanH3) = N3.frac (-190422336165350373857185378630600217438779563758388781079514987978649735) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-190422336165350373857185378630600217438779563758388781079514987978649735 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1223472904210593588531939241121689530381252442716011994072875522555892256093 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G033082E0AtanDown ^ 2)) * q11EdgeS004G033082E0AtanH3)) = N3.frac (1223472904210593588531939241121689530381252442716011994072875522555892256093) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1223472904210593588531939241121689530381252442716011994072875522555892256093 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1223472904210593588531939241121689530381252442716011994072875522555892256093 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G033082E0AtanDown ^ 2)) * q11EdgeS004G033082E0AtanH3)) = q11EdgeS004G033082E0AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G033082E0AtanDown ^ 2) 2 3 q11EdgeS004G033082E0AtanH3 q11EdgeS004G033082E0AtanH2 q11EdgeS004G033082E0AtanH3_exact hBridge33
private theorem root158SharedFracBridge_9129905744bd6701 : q11EdgeS004G033082E0AtanH1 = N3.frac (2465453469720753729168320739685541718567994402201149568101272694988541696424150346654478170278392987) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS004G033082E0AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G033082E0AtanH1_exact : hsum (-q11EdgeS004G033082E0AtanDown ^ 2) 1 5 = q11EdgeS004G033082E0AtanH1 := by
  have hBridge1 : q11EdgeS004G033082E0AtanDown = N3.frac (36293230451) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (36293230451 : Int) * (36293230451 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1317198576569393663401 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G033082E0AtanDown * q11EdgeS004G033082E0AtanDown) = N3.frac (1317198576569393663401) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G033082E0AtanDown ^ 2) = (q11EdgeS004G033082E0AtanDown * q11EdgeS004G033082E0AtanDown) := pow_two q11EdgeS004G033082E0AtanDown
  have hBridge8 : (q11EdgeS004G033082E0AtanDown ^ 2) = N3.frac (1317198576569393663401) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G033082E0AtanDown ^ 2)) = N3.frac (-1317198576569393663401) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1317198576569393663401) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G033082E0AtanH1 = N3.frac (2465453469720753729168320739685541718567994402201149568101272694988541696424150346654478170278392987) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_9129905744bd6701
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G033082E0AtanH2 = N3.frac (1223472904210593588531939241121689530381252442716011994072875522555892256093) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_8aa34876887817dc
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-1317198576569393663401 : Int) * (1223472904210593588531939241121689530381252442716011994072875522555892256093 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-1611556767897415997929330940290973798129321120784381187560362046122086852489488622043040133352293 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G033082E0AtanDown ^ 2)) * q11EdgeS004G033082E0AtanH2) = N3.frac (-1611556767897415997929330940290973798129321120784381187560362046122086852489488622043040133352293) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-1611556767897415997929330940290973798129321120784381187560362046122086852489488622043040133352293 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2465453469720753729168320739685541718567994402201149568101272694988541696424150346654478170278392987 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G033082E0AtanDown ^ 2)) * q11EdgeS004G033082E0AtanH2)) = N3.frac (2465453469720753729168320739685541718567994402201149568101272694988541696424150346654478170278392987) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2465453469720753729168320739685541718567994402201149568101272694988541696424150346654478170278392987 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2465453469720753729168320739685541718567994402201149568101272694988541696424150346654478170278392987 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G033082E0AtanDown ^ 2)) * q11EdgeS004G033082E0AtanH2)) = q11EdgeS004G033082E0AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G033082E0AtanDown ^ 2) 1 4 q11EdgeS004G033082E0AtanH2 q11EdgeS004G033082E0AtanH1 q11EdgeS004G033082E0AtanH2_exact hBridge33
private theorem root158SharedFracBridge_91cff22ada227c8f : q11EdgeS004G033082E0AtanH0 = N3.frac (8944248335770224013644983722853480999978019300483615498805190085425042708237938206412852377917953403749622906714666987579053) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS004G033082E0AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G033082E0AtanH0_exact : hsum (-q11EdgeS004G033082E0AtanDown ^ 2) 0 6 = q11EdgeS004G033082E0AtanH0 := by
  have hBridge1 : q11EdgeS004G033082E0AtanDown = N3.frac (36293230451) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (36293230451 : Int) * (36293230451 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1317198576569393663401 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G033082E0AtanDown * q11EdgeS004G033082E0AtanDown) = N3.frac (1317198576569393663401) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G033082E0AtanDown ^ 2) = (q11EdgeS004G033082E0AtanDown * q11EdgeS004G033082E0AtanDown) := pow_two q11EdgeS004G033082E0AtanDown
  have hBridge8 : (q11EdgeS004G033082E0AtanDown ^ 2) = N3.frac (1317198576569393663401) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G033082E0AtanDown ^ 2)) = N3.frac (-1317198576569393663401) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1317198576569393663401) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G033082E0AtanH0 = N3.frac (8944248335770224013644983722853480999978019300483615498805190085425042708237938206412852377917953403749622906714666987579053) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_91cff22ada227c8f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G033082E0AtanH1 = N3.frac (2465453469720753729168320739685541718567994402201149568101272694988541696424150346654478170278392987) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_9129905744bd6701
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-1317198576569393663401 : Int) * (2465453469720753729168320739685541718567994402201149568101272694988541696424150346654478170278392987 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-3247491800914249512776208136955144574411271669643973153044584988301302050416532978868771197724182175781584170903076968787 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G033082E0AtanDown ^ 2)) * q11EdgeS004G033082E0AtanH1) = N3.frac (-3247491800914249512776208136955144574411271669643973153044584988301302050416532978868771197724182175781584170903076968787) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-3247491800914249512776208136955144574411271669643973153044584988301302050416532978868771197724182175781584170903076968787 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8944248335770224013644983722853480999978019300483615498805190085425042708237938206412852377917953403749622906714666987579053 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G033082E0AtanDown ^ 2)) * q11EdgeS004G033082E0AtanH1)) = N3.frac (8944248335770224013644983722853480999978019300483615498805190085425042708237938206412852377917953403749622906714666987579053) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8944248335770224013644983722853480999978019300483615498805190085425042708237938206412852377917953403749622906714666987579053 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8944248335770224013644983722853480999978019300483615498805190085425042708237938206412852377917953403749622906714666987579053 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G033082E0AtanDown ^ 2)) * q11EdgeS004G033082E0AtanH1)) = q11EdgeS004G033082E0AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G033082E0AtanDown ^ 2) 0 5 q11EdgeS004G033082E0AtanH1 q11EdgeS004G033082E0AtanH0 q11EdgeS004G033082E0AtanH1_exact hBridge33
theorem q11EdgeS004G033082E0AtanP0_exact : (q11EdgeS004G033082E0AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS004G033082E0AtanP0 := by
  have hBridge1 : q11EdgeS004G033082E0AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G033082E0AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_f04b3563ff8120d8 : q11EdgeS004G033082E0AtanP1 = N3.frac (1317198576569393663401) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS004G033082E0AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G033082E0AtanP1_exact : (q11EdgeS004G033082E0AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS004G033082E0AtanP1 := by
  have hBridge1 : q11EdgeS004G033082E0AtanP1 = N3.frac (1317198576569393663401) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_f04b3563ff8120d8
  have hBridge2 : q11EdgeS004G033082E0AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G033082E0AtanDown = N3.frac (36293230451) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (36293230451 : Int) * (36293230451 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1317198576569393663401 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G033082E0AtanDown * q11EdgeS004G033082E0AtanDown) = N3.frac (1317198576569393663401) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G033082E0AtanDown ^ 2) = (q11EdgeS004G033082E0AtanDown * q11EdgeS004G033082E0AtanDown) := pow_two q11EdgeS004G033082E0AtanDown
  have hBridge10 : (q11EdgeS004G033082E0AtanDown ^ 2) = N3.frac (1317198576569393663401) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (1317198576569393663401 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1317198576569393663401 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G033082E0AtanP0 * (q11EdgeS004G033082E0AtanDown ^ 2)) = N3.frac (1317198576569393663401) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1317198576569393663401 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (1317198576569393663401 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G033082E0AtanP0 * (q11EdgeS004G033082E0AtanDown ^ 2)) = q11EdgeS004G033082E0AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G033082E0AtanDown ^ 2) 0 q11EdgeS004G033082E0AtanP0 q11EdgeS004G033082E0AtanP1 q11EdgeS004G033082E0AtanP0_exact hBridge19
private theorem root158SharedFracBridge_727d0c012737974f : q11EdgeS004G033082E0AtanP2 = N3.frac (1735012090116436821554650177873211286886801) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS004G033082E0AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G033082E0AtanP2_exact : (q11EdgeS004G033082E0AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS004G033082E0AtanP2 := by
  have hBridge1 : q11EdgeS004G033082E0AtanP2 = N3.frac (1735012090116436821554650177873211286886801) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_727d0c012737974f
  have hBridge2 : q11EdgeS004G033082E0AtanP1 = N3.frac (1317198576569393663401) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_f04b3563ff8120d8
  have hBridge3 : q11EdgeS004G033082E0AtanDown = N3.frac (36293230451) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (36293230451 : Int) * (36293230451 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1317198576569393663401 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G033082E0AtanDown * q11EdgeS004G033082E0AtanDown) = N3.frac (1317198576569393663401) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G033082E0AtanDown ^ 2) = (q11EdgeS004G033082E0AtanDown * q11EdgeS004G033082E0AtanDown) := pow_two q11EdgeS004G033082E0AtanDown
  have hBridge10 : (q11EdgeS004G033082E0AtanDown ^ 2) = N3.frac (1317198576569393663401) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1317198576569393663401 : Int) * (1317198576569393663401 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (1735012090116436821554650177873211286886801 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G033082E0AtanP1 * (q11EdgeS004G033082E0AtanDown ^ 2)) = N3.frac (1735012090116436821554650177873211286886801) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1735012090116436821554650177873211286886801 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (1735012090116436821554650177873211286886801 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G033082E0AtanP1 * (q11EdgeS004G033082E0AtanDown ^ 2)) = q11EdgeS004G033082E0AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G033082E0AtanDown ^ 2) 1 q11EdgeS004G033082E0AtanP1 q11EdgeS004G033082E0AtanP2 q11EdgeS004G033082E0AtanP1_exact hBridge19
private theorem root158SharedFracBridge_0011297d60918b2d : q11EdgeS004G033082E0AtanP3 = N3.frac (2285355455432059145582175226942511400540665795935953213783670201) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS004G033082E0AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G033082E0AtanP3_exact : (q11EdgeS004G033082E0AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS004G033082E0AtanP3 := by
  have hBridge1 : q11EdgeS004G033082E0AtanP3 = N3.frac (2285355455432059145582175226942511400540665795935953213783670201) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_0011297d60918b2d
  have hBridge2 : q11EdgeS004G033082E0AtanP2 = N3.frac (1735012090116436821554650177873211286886801) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_727d0c012737974f
  have hBridge3 : q11EdgeS004G033082E0AtanDown = N3.frac (36293230451) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (36293230451 : Int) * (36293230451 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1317198576569393663401 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G033082E0AtanDown * q11EdgeS004G033082E0AtanDown) = N3.frac (1317198576569393663401) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G033082E0AtanDown ^ 2) = (q11EdgeS004G033082E0AtanDown * q11EdgeS004G033082E0AtanDown) := pow_two q11EdgeS004G033082E0AtanDown
  have hBridge10 : (q11EdgeS004G033082E0AtanDown ^ 2) = N3.frac (1317198576569393663401) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1735012090116436821554650177873211286886801 : Int) * (1317198576569393663401 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (2285355455432059145582175226942511400540665795935953213783670201 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G033082E0AtanP2 * (q11EdgeS004G033082E0AtanDown ^ 2)) = N3.frac (2285355455432059145582175226942511400540665795935953213783670201) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2285355455432059145582175226942511400540665795935953213783670201 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (2285355455432059145582175226942511400540665795935953213783670201 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G033082E0AtanP2 * (q11EdgeS004G033082E0AtanDown ^ 2)) = q11EdgeS004G033082E0AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G033082E0AtanDown ^ 2) 2 q11EdgeS004G033082E0AtanP2 q11EdgeS004G033082E0AtanP3 q11EdgeS004G033082E0AtanP2_exact hBridge19
private theorem root158SharedFracBridge_a9e3fd637af87a62 : q11EdgeS004G033082E0AtanP4 = N3.frac (3010266952850206686250538842075093588011035739275801110022063858774057080058588013601) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS004G033082E0AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G033082E0AtanP4_exact : (q11EdgeS004G033082E0AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS004G033082E0AtanP4 := by
  have hBridge1 : q11EdgeS004G033082E0AtanP4 = N3.frac (3010266952850206686250538842075093588011035739275801110022063858774057080058588013601) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_a9e3fd637af87a62
  have hBridge2 : q11EdgeS004G033082E0AtanP3 = N3.frac (2285355455432059145582175226942511400540665795935953213783670201) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_0011297d60918b2d
  have hBridge3 : q11EdgeS004G033082E0AtanDown = N3.frac (36293230451) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (36293230451 : Int) * (36293230451 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1317198576569393663401 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G033082E0AtanDown * q11EdgeS004G033082E0AtanDown) = N3.frac (1317198576569393663401) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G033082E0AtanDown ^ 2) = (q11EdgeS004G033082E0AtanDown * q11EdgeS004G033082E0AtanDown) := pow_two q11EdgeS004G033082E0AtanDown
  have hBridge10 : (q11EdgeS004G033082E0AtanDown ^ 2) = N3.frac (1317198576569393663401) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2285355455432059145582175226942511400540665795935953213783670201 : Int) * (1317198576569393663401 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (3010266952850206686250538842075093588011035739275801110022063858774057080058588013601 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G033082E0AtanP3 * (q11EdgeS004G033082E0AtanDown ^ 2)) = N3.frac (3010266952850206686250538842075093588011035739275801110022063858774057080058588013601) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3010266952850206686250538842075093588011035739275801110022063858774057080058588013601 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (3010266952850206686250538842075093588011035739275801110022063858774057080058588013601 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G033082E0AtanP3 * (q11EdgeS004G033082E0AtanDown ^ 2)) = q11EdgeS004G033082E0AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G033082E0AtanDown ^ 2) 3 q11EdgeS004G033082E0AtanP3 q11EdgeS004G033082E0AtanP4 q11EdgeS004G033082E0AtanP3_exact hBridge19
private theorem root158SharedFracBridge_7546d4924bdbb2ab : q11EdgeS004G033082E0AtanP5 = N3.frac (3965119345388178316533233065498221087394249082876721546182868536102778288082012785639946404951661003917001) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS004G033082E0AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G033082E0AtanP5_exact : (q11EdgeS004G033082E0AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS004G033082E0AtanP5 := by
  have hBridge1 : q11EdgeS004G033082E0AtanP5 = N3.frac (3965119345388178316533233065498221087394249082876721546182868536102778288082012785639946404951661003917001) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_7546d4924bdbb2ab
  have hBridge2 : q11EdgeS004G033082E0AtanP4 = N3.frac (3010266952850206686250538842075093588011035739275801110022063858774057080058588013601) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_a9e3fd637af87a62
  have hBridge3 : q11EdgeS004G033082E0AtanDown = N3.frac (36293230451) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (36293230451 : Int) * (36293230451 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1317198576569393663401 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G033082E0AtanDown * q11EdgeS004G033082E0AtanDown) = N3.frac (1317198576569393663401) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G033082E0AtanDown ^ 2) = (q11EdgeS004G033082E0AtanDown * q11EdgeS004G033082E0AtanDown) := pow_two q11EdgeS004G033082E0AtanDown
  have hBridge10 : (q11EdgeS004G033082E0AtanDown ^ 2) = N3.frac (1317198576569393663401) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3010266952850206686250538842075093588011035739275801110022063858774057080058588013601 : Int) * (1317198576569393663401 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (3965119345388178316533233065498221087394249082876721546182868536102778288082012785639946404951661003917001 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G033082E0AtanP4 * (q11EdgeS004G033082E0AtanDown ^ 2)) = N3.frac (3965119345388178316533233065498221087394249082876721546182868536102778288082012785639946404951661003917001) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3965119345388178316533233065498221087394249082876721546182868536102778288082012785639946404951661003917001 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (3965119345388178316533233065498221087394249082876721546182868536102778288082012785639946404951661003917001 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G033082E0AtanP4 * (q11EdgeS004G033082E0AtanDown ^ 2)) = q11EdgeS004G033082E0AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G033082E0AtanDown ^ 2) 4 q11EdgeS004G033082E0AtanP4 q11EdgeS004G033082E0AtanP5 q11EdgeS004G033082E0AtanP4_exact hBridge19
private theorem root158SharedFracBridge_45acb85459b83a0e : q11EdgeS004G033082E0AtanP6 = N3.frac (5222849557673074475664401716599062088175453926754564870659253612195436674343683969363831251267897232874930244730750609935380401) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS004G033082E0AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G033082E0AtanP6_exact : (q11EdgeS004G033082E0AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS004G033082E0AtanP6 := by
  have hBridge1 : q11EdgeS004G033082E0AtanP6 = N3.frac (5222849557673074475664401716599062088175453926754564870659253612195436674343683969363831251267897232874930244730750609935380401) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_45acb85459b83a0e
  have hBridge2 : q11EdgeS004G033082E0AtanP5 = N3.frac (3965119345388178316533233065498221087394249082876721546182868536102778288082012785639946404951661003917001) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_7546d4924bdbb2ab
  have hBridge3 : q11EdgeS004G033082E0AtanDown = N3.frac (36293230451) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (36293230451 : Int) * (36293230451 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1317198576569393663401 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G033082E0AtanDown * q11EdgeS004G033082E0AtanDown) = N3.frac (1317198576569393663401) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G033082E0AtanDown ^ 2) = (q11EdgeS004G033082E0AtanDown * q11EdgeS004G033082E0AtanDown) := pow_two q11EdgeS004G033082E0AtanDown
  have hBridge10 : (q11EdgeS004G033082E0AtanDown ^ 2) = N3.frac (1317198576569393663401) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3965119345388178316533233065498221087394249082876721546182868536102778288082012785639946404951661003917001 : Int) * (1317198576569393663401 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (5222849557673074475664401716599062088175453926754564870659253612195436674343683969363831251267897232874930244730750609935380401 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G033082E0AtanP5 * (q11EdgeS004G033082E0AtanDown ^ 2)) = N3.frac (5222849557673074475664401716599062088175453926754564870659253612195436674343683969363831251267897232874930244730750609935380401) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (5222849557673074475664401716599062088175453926754564870659253612195436674343683969363831251267897232874930244730750609935380401 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (5222849557673074475664401716599062088175453926754564870659253612195436674343683969363831251267897232874930244730750609935380401 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G033082E0AtanP5 * (q11EdgeS004G033082E0AtanDown ^ 2)) = q11EdgeS004G033082E0AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G033082E0AtanDown ^ 2) 5 q11EdgeS004G033082E0AtanP5 q11EdgeS004G033082E0AtanP6 q11EdgeS004G033082E0AtanP5_exact hBridge19
def q11EdgeS004G033082E0AtanSeries : QI := ⟨((5101671381984349633625531434445237909221898275753428168200973261696799180150020656041775252665390794348983309475524680363742480902176329383721519013945120997349 : Rat) / (45045 * 2 ^ 520)), ((5101671382124968798388125096978020845770342123260232155230017475379937446150108052543339344222359247793179448979551542337747584694163098553068507630630572572699 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS004G033082E0AtanShifted : QI := ⟨((7323011724598707114491413653685744035277779059459477003418163746206728508989109371464692008787358457535643268924120200204225312644249042572402703190276488761977706994661632213 : Rat) / (4295825958251953125 * 2 ^ 520)), ((1464602344922423520617803415319536246666115727591932682974377436707597377634064057973683917350142936354962792445461408666266229138905758618135174514691975869873315037699314031 : Rat) / (859165191650390625 * 2 ^ 520))⟩
def q11EdgeS004G033082E0AtanPositive : QI := ⟨((3167672250769675865376790310253543444719770835194452628603179028626926053202876272548037272189834533942372572754109210215779613953040660463285579881031012958823668908729888401 : Rat) / (859165191650390625 * 2 ^ 520)), ((15838361253861789815555279914145995276919025819419249156375417900947893571916729710981859112342053176613392007728143070585434748158746024534006164448893159146550804500116100907 : Rat) / (4295825958251953125 * 2 ^ 520))⟩
def q11EdgeS004G033082E0AtanValue : QI := ⟨((295260707765 : Rat) / 274877906944), ((590521415531 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_d4f367af13e901d9 : q11EdgeS004G033082E0AtanSeries.lo = N3.frac (5101671381984349633625531434445237909221898275753428168200973261696799180150020656041775252665390794348983309475524680363742480902176329383721519013945120997349) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G033082E0AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_d83e72a755a65c46 : q11EdgeS004G033082E0AtanSeries.hi = N3.frac (5101671382124968798388125096978020845770342123260232155230017475379937446150108052543339344222359247793179448979551542337747584694163098553068507630630572572699) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G033082E0AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G033082E0AtanSeries_exact : atser q11EdgeS004G033082E0AtanRatio = q11EdgeS004G033082E0AtanSeries := by
  refine q11Atser082_exact q11EdgeS004G033082E0AtanRatio q11EdgeS004G033082E0AtanDown q11EdgeS004G033082E0AtanUp q11EdgeS004G033082E0AtanH0 q11EdgeS004G033082E0AtanP6 q11EdgeS004G033082E0AtanSeries
    q11EdgeS004G033082E0AtanDown_exact q11EdgeS004G033082E0AtanUp_exact q11EdgeS004G033082E0AtanH0_exact q11EdgeS004G033082E0AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G033082E0AtanDown = N3.frac (36293230451) (1099511627776) := rfl
  have hBridge5 : q11EdgeS004G033082E0AtanUp = N3.frac (9073307613) (274877906944) := rfl
  have hBridge6 : q11EdgeS004G033082E0AtanH0 = N3.frac (8944248335770224013644983722853480999978019300483615498805190085425042708237938206412852377917953403749622906714666987579053) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_91cff22ada227c8f
  have hBridge7 : q11EdgeS004G033082E0AtanP6 = N3.frac (5222849557673074475664401716599062088175453926754564870659253612195436674343683969363831251267897232874930244730750609935380401) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_45acb85459b83a0e
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (36293230451 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 36293230451 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS004G033082E0AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (36293230451 : Int) * (8944248335770224013644983722853480999978019300483615498805190085425042708237938206412852377917953403749622906714666987579053 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (324615666061081966711111562753665301239752180406977673047812078925191451296596647466439257400019626452564911657743884281928525109342903 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS004G033082E0AtanDown * q11EdgeS004G033082E0AtanH0) = N3.frac (324615666061081966711111562753665301239752180406977673047812078925191451296596647466439257400019626452564911657743884281928525109342903) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (36293230451 : Int) * (5222849557673074475664401716599062088175453926754564870659253612195436674343683969363831251267897232874930244730750609935380401 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (189554082607532307262974122837569752336609031485236297367065299643063167272532361476435951466541480210915056632562960332593571111841790851 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS004G033082E0AtanDown * q11EdgeS004G033082E0AtanP6) = N3.frac (189554082607532307262974122837569752336609031485236297367065299643063167272532361476435951466541480210915056632562960332593571111841790851) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (189554082607532307262974122837569752336609031485236297367065299643063167272532361476435951466541480210915056632562960332593571111841790851 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (189554082607532307262974122837569752336609031485236297367065299643063167272532361476435951466541480210915056632562960332593571111841790851 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS004G033082E0AtanDown * q11EdgeS004G033082E0AtanP6) / (13 : Rat)) = N3.frac (189554082607532307262974122837569752336609031485236297367065299643063167272532361476435951466541480210915056632562960332593571111841790851) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((324615666061081966711111562753665301239752180406977673047812078925191451296596647466439257400019626452564911657743884281928525109342903 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (189554082607532307262974122837569752336609031485236297367065299643063167272532361476435951466541480210915056632562960332593571111841790851 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (5101671381984349633625531434445237909221898275753428168200973261696799180150020656041775252665390794348983309475524680363742480902176329383721519013945120997349 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS004G033082E0AtanDown * q11EdgeS004G033082E0AtanH0) - ((q11EdgeS004G033082E0AtanDown * q11EdgeS004G033082E0AtanP6) / (13 : Rat))) = N3.frac (5101671381984349633625531434445237909221898275753428168200973261696799180150020656041775252665390794348983309475524680363742480902176329383721519013945120997349) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((324615666061081966711111562753665301239752180406977673047812078925191451296596647466439257400019626452564911657743884281928525109342903 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (189554082607532307262974122837569752336609031485236297367065299643063167272532361476435951466541480210915056632562960332593571111841790851 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (5101671381984349634939141226915436798554308947017786551893673849889486720903783182568203001864040059380684453138657138225383823365837644488594966819008731594779 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS004G033082E0AtanDown * q11EdgeS004G033082E0AtanH0) + ((q11EdgeS004G033082E0AtanDown * q11EdgeS004G033082E0AtanP6) / (13 : Rat))) = N3.frac (5101671381984349634939141226915436798554308947017786551893673849889486720903783182568203001864040059380684453138657138225383823365837644488594966819008731594779) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((9073307613 : Int) * 1099511627776 - (36293230451 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS004G033082E0AtanUp - q11EdgeS004G033082E0AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((5101671381984349634939141226915436798554308947017786551893673849889486720903783182568203001864040059380684453138657138225383823365837644488594966819008731594779 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (5101671382124968798388125096978020845770342123260232155230017475379937446150108052543339344222359247793179448979551542337747584694163098553068507630630572572699 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS004G033082E0AtanDown * q11EdgeS004G033082E0AtanH0) + ((q11EdgeS004G033082E0AtanDown * q11EdgeS004G033082E0AtanP6) / (13 : Rat))) + (q11EdgeS004G033082E0AtanUp - q11EdgeS004G033082E0AtanDown)) = N3.frac (5101671382124968798388125096978020845770342123260232155230017475379937446150108052543339344222359247793179448979551542337747584694163098553068507630630572572699) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS004G033082E0AtanSeries.lo = N3.frac (5101671381984349633625531434445237909221898275753428168200973261696799180150020656041775252665390794348983309475524680363742480902176329383721519013945120997349) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d4f367af13e901d9
  have hBridge52 : q11EdgeS004G033082E0AtanSeries.hi = N3.frac (5101671382124968798388125096978020845770342123260232155230017475379937446150108052543339344222359247793179448979551542337747584694163098553068507630630572572699) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d83e72a755a65c46
  have hInt53 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (5101671381984349633625531434445237909221898275753428168200973261696799180150020656041775252665390794348983309475524680363742480902176329383721519013945120997349 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (5101671381984349633625531434445237909221898275753428168200973261696799180150020656041775252665390794348983309475524680363742480902176329383721519013945120997349 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS004G033082E0AtanDown * q11EdgeS004G033082E0AtanH0) - ((q11EdgeS004G033082E0AtanDown * q11EdgeS004G033082E0AtanP6) / (13 : Rat))) = q11EdgeS004G033082E0AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (5101671382124968798388125096978020845770342123260232155230017475379937446150108052543339344222359247793179448979551542337747584694163098553068507630630572572699 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (5101671382124968798388125096978020845770342123260232155230017475379937446150108052543339344222359247793179448979551542337747584694163098553068507630630572572699 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS004G033082E0AtanDown * q11EdgeS004G033082E0AtanH0) + ((q11EdgeS004G033082E0AtanDown * q11EdgeS004G033082E0AtanP6) / (13 : Rat))) + (q11EdgeS004G033082E0AtanUp - q11EdgeS004G033082E0AtanDown)) = q11EdgeS004G033082E0AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_2e10e607670469de : q11EdgeS004G033082E0AtanShifted.lo = N3.frac (7323011724598707114491413653685744035277779059459477003418163746206728508989109371464692008787358457535643268924120200204225312644249042572402703190276488761977706994661632213) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G033082E0AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_5163cddbef0c7ff9 : q11EdgeS004G033082E0AtanShifted.hi = N3.frac (1464602344922423520617803415319536246666115727591932682974377436707597377634064057973683917350142936354962792445461408666266229138905758618135174514691975869873315037699314031) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G033082E0AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G033082E0AtanShifted_exact : atanS q11EdgeS004G033082E0AtanReduced = q11EdgeS004G033082E0AtanShifted := by
  refine q11AtanS082_exact q11EdgeS004G033082E0AtanReduced q11EdgeS004G033082E0AtanRatio q11EdgeS004G033082E0AtanIndex q11EdgeS004G033082E0AtanSeries q11EdgeS004G033082E0AtanShifted
    q11EdgeS004G033082E0AtanIndex_exact q11EdgeS004G033082E0AtanRatio_exact q11EdgeS004G033082E0AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 2).lo = N3.frac (463647609000806116214) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 2).hi = N3.frac (463647609000806116215) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS004G033082E0AtanSeries.lo = N3.frac (5101671381984349633625531434445237909221898275753428168200973261696799180150020656041775252665390794348983309475524680363742480902176329383721519013945120997349) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d4f367af13e901d9
  have hBridge9 : q11EdgeS004G033082E0AtanSeries.hi = N3.frac (5101671382124968798388125096978020845770342123260232155230017475379937446150108052543339344222359247793179448979551542337747584694163098553068507630630572572699) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d83e72a755a65c46
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt12 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((463647609000806116214 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (5101671381984349633625531434445237909221898275753428168200973261696799180150020656041775252665390794348983309475524680363742480902176329383721519013945120997349 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (7323011724598707114491413653685744035277779059459477003418163746206728508989109371464692008787358457535643268924120200204225312644249042572402703190276488761977706994661632213 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 2).lo + q11EdgeS004G033082E0AtanSeries.lo) = N3.frac (7323011724598707114491413653685744035277779059459477003418163746206728508989109371464692008787358457535643268924120200204225312644249042572402703190276488761977706994661632213) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt17 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt18 : ((463647609000806116215 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (5101671382124968798388125096978020845770342123260232155230017475379937446150108052543339344222359247793179448979551542337747584694163098553068507630630572572699 : Int) * 1000000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (1464602344922423520617803415319536246666115727591932682974377436707597377634064057973683917350142936354962792445461408666266229138905758618135174514691975869873315037699314031 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 2).hi + q11EdgeS004G033082E0AtanSeries.hi) = N3.frac (1464602344922423520617803415319536246666115727591932682974377436707597377634064057973683917350142936354962792445461408666266229138905758618135174514691975869873315037699314031) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS004G033082E0AtanShifted.lo = N3.frac (7323011724598707114491413653685744035277779059459477003418163746206728508989109371464692008787358457535643268924120200204225312644249042572402703190276488761977706994661632213) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2e10e607670469de
  have hBridge21 : q11EdgeS004G033082E0AtanShifted.hi = N3.frac (1464602344922423520617803415319536246666115727591932682974377436707597377634064057973683917350142936354962792445461408666266229138905758618135174514691975869873315037699314031) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_5163cddbef0c7ff9
  have hInt22 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (7323011724598707114491413653685744035277779059459477003418163746206728508989109371464692008787358457535643268924120200204225312644249042572402703190276488761977706994661632213 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (7323011724598707114491413653685744035277779059459477003418163746206728508989109371464692008787358457535643268924120200204225312644249042572402703190276488761977706994661632213 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 2).lo + q11EdgeS004G033082E0AtanSeries.lo) = q11EdgeS004G033082E0AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt27 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt28 : (1464602344922423520617803415319536246666115727591932682974377436707597377634064057973683917350142936354962792445461408666266229138905758618135174514691975869873315037699314031 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (1464602344922423520617803415319536246666115727591932682974377436707597377634064057973683917350142936354962792445461408666266229138905758618135174514691975869873315037699314031 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 2).hi + q11EdgeS004G033082E0AtanSeries.hi) = q11EdgeS004G033082E0AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS004G033082E0AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_1d557a2735d5ef55 : q11EdgeS004G033082E0AtanPositive.lo = N3.frac (3167672250769675865376790310253543444719770835194452628603179028626926053202876272548037272189834533942372572754109210215779613953040660463285579881031012958823668908729888401) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G033082E0AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_60094713b8a13d38 : q11EdgeS004G033082E0AtanPositive.hi = N3.frac (15838361253861789815555279914145995276919025819419249156375417900947893571916729710981859112342053176613392007728143070585434748158746024534006164448893159146550804500116100907) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G033082E0AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G033082E0AtanPositive_exact : atanP q11EdgeS004G033082E0AtanMagnitude = q11EdgeS004G033082E0AtanPositive := by
  refine q11AtanP082_exact q11EdgeS004G033082E0AtanMagnitude q11EdgeS004G033082E0AtanReduced q11EdgeS004G033082E0AtanShifted q11EdgeS004G033082E0AtanPositive
    q11EdgeS004G033082E0AtanReduced_exact q11EdgeS004G033082E0AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G033082E0AtanMagnitude = N3.frac (737363555837091577081) (399616412787500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (399616412787500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 399616412787499999999 rfl
  have hInt7 : (1 : Int) * 399616412787500000000 < (737363555837091577081 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 337747143049591577080 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS004G033082E0AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS004G033082E0AtanShifted.lo = N3.frac (7323011724598707114491413653685744035277779059459477003418163746206728508989109371464692008787358457535643268924120200204225312644249042572402703190276488761977706994661632213) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2e10e607670469de
  have hBridge24 : q11EdgeS004G033082E0AtanShifted.hi = N3.frac (1464602344922423520617803415319536246666115727591932682974377436707597377634064057973683917350142936354962792445461408666266229138905758618135174514691975869873315037699314031) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_5163cddbef0c7ff9
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt32 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) - (1464602344922423520617803415319536246666115727591932682974377436707597377634064057973683917350142936354962792445461408666266229138905758618135174514691975869873315037699314031 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (3167672250769675865376790310253543444719770835194452628603179028626926053202876272548037272189834533942372572754109210215779613953040660463285579881031012958823668908729888401 : Int) * 100000000000000000000 * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G033082E0AtanShifted.hi) = N3.frac (3167672250769675865376790310253543444719770835194452628603179028626926053202876272548037272189834533942372572754109210215779613953040660463285579881031012958823668908729888401) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt42 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt43 : ((314159265358979323847 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) - (7323011724598707114491413653685744035277779059459477003418163746206728508989109371464692008787358457535643268924120200204225312644249042572402703190276488761977706994661632213 : Int) * 200000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (15838361253861789815555279914145995276919025819419249156375417900947893571916729710981859112342053176613392007728143070585434748158746024534006164448893159146550804500116100907 : Int) * 200000000000000000000 * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G033082E0AtanShifted.lo) = N3.frac (15838361253861789815555279914145995276919025819419249156375417900947893571916729710981859112342053176613392007728143070585434748158746024534006164448893159146550804500116100907) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS004G033082E0AtanPositive.lo = N3.frac (3167672250769675865376790310253543444719770835194452628603179028626926053202876272548037272189834533942372572754109210215779613953040660463285579881031012958823668908729888401) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1d557a2735d5ef55
  have hBridge46 : q11EdgeS004G033082E0AtanPositive.hi = N3.frac (15838361253861789815555279914145995276919025819419249156375417900947893571916729710981859112342053176613392007728143070585434748158746024534006164448893159146550804500116100907) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_60094713b8a13d38
  have hInt47 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (3167672250769675865376790310253543444719770835194452628603179028626926053202876272548037272189834533942372572754109210215779613953040660463285579881031012958823668908729888401 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (3167672250769675865376790310253543444719770835194452628603179028626926053202876272548037272189834533942372572754109210215779613953040660463285579881031012958823668908729888401 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G033082E0AtanShifted.hi) = q11EdgeS004G033082E0AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt52 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt53 : (15838361253861789815555279914145995276919025819419249156375417900947893571916729710981859112342053176613392007728143070585434748158746024534006164448893159146550804500116100907 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (15838361253861789815555279914145995276919025819419249156375417900947893571916729710981859112342053176613392007728143070585434748158746024534006164448893159146550804500116100907 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G033082E0AtanShifted.lo) = q11EdgeS004G033082E0AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS004G033082E0AtanValue_exact : atanI q11EdgeS004G033082E0AtanArgument = q11EdgeS004G033082E0AtanValue := by
  refine q11AtanI082_exact q11EdgeS004G033082E0AtanArgument q11EdgeS004G033082E0AtanMagnitude q11EdgeS004G033082E0AtanPositive q11EdgeS004G033082E0AtanValue
    q11EdgeS004G033082E0AtanMagnitude_exact q11EdgeS004G033082E0AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G033082E0AtanArgument = N3.frac (737363555837091577081) (399616412787500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (399616412787500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 399616412787499999999 rfl
  have hInt7 : (0 : Int) * 399616412787500000000 ≤ (737363555837091577081 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 737363555837091577081 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS004G033082E0AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G033082E0AtanPositive.lo = N3.frac (3167672250769675865376790310253543444719770835194452628603179028626926053202876272548037272189834533942372572754109210215779613953040660463285579881031012958823668908729888401) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1d557a2735d5ef55
  have hBridge10 : q11EdgeS004G033082E0AtanPositive.hi = N3.frac (15838361253861789815555279914145995276919025819419249156375417900947893571916729710981859112342053176613392007728143070585434748158746024534006164448893159146550804500116100907) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_60094713b8a13d38
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1181042831060 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) ≤ (3167672250769675865376790310253543444719770835194452628603179028626926053202876272548037272189834533942372572754109210215779613953040660463285579881031012958823668908729888401 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1602187043583480352042011323521467402689941576803619768382581369555741411719938003367569069598536620474901364587642993358694424032267034161955933160721559994081172486331826176 rfl
  have hInt13 : (3167672250769675865376790310253543444719770835194452628603179028626926053202876272548037272189834533942372572754109210215779613953040660463285579881031012958823668908729888401 : Int) * 1099511627776 < ((1181042831060 : Int)+1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1346810555070153858652871274350516673542031242476577300462915823962065525461033303126768956577870434702332449142875874613509402389921116439787737344547278405918827513668173823 rfl
  have hBridge14 : (rdn q11EdgeS004G033082E0AtanPositive.lo) = N3.frac (1181042831060) 1099511627776 := root129_rdn_cert (1181042831060 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt16 : ((1181042831062 : Int)-1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) < (15838361253861789815555279914145995276919025819419249156375417900947893571916729710981859112342053176613392007728143070585434748158746024534006164448893159146550804500116100907 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 8010935452933086435228358586245861614402518897650863251463180595371733248881347805456772657870959042809671393363788159664820220898073056719493270540550279805000089241839992831 rfl
  have hInt17 : (15838361253861789815555279914145995276919025819419249156375417900947893571916729710981859112342053176613392007728143070585434748158746024534006164448893159146550804500116100907 : Int) * 1099511627776 ≤ (1181042831062 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 6734052540335084618246054403114058766757345198750122092764305372217301437023508727014917473011076233076497675288806180196198911212867696289225081985793912194999910758160007168 rfl
  have hBridge18 : (rup q11EdgeS004G033082E0AtanPositive.hi) = N3.frac (1181042831062) 1099511627776 := root129_rup_cert (1181042831062 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS004G033082E0AtanValue.lo = N3.frac (295260707765) (274877906944) := rfl
  have hBridge20 : q11EdgeS004G033082E0AtanValue.hi = N3.frac (590521415531) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1181042831060 : Int) * 274877906944 = (295260707765 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS004G033082E0AtanPositive.lo) = q11EdgeS004G033082E0AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1181042831062 : Int) * 549755813888 = (590521415531 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS004G033082E0AtanPositive.hi) = q11EdgeS004G033082E0AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS004G033082E0 : EV := ⟨⟨((294626767137 : Rat) / 549755813888), ((589253534279 : Rat) / 1099511627776)⟩, ⟨((1574089319817 : Rat) / 2199023255552), ((1574089319819 : Rat) / 2199023255552)⟩, ⟨((295260707765 : Rat) / 274877906944), ((590521415531 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS004G033082E0AtU_exact : edge q11EdgeS004G033082E0U q11EdgeS004G033082Y = q11EdgeS004G033082E0 := by
  refine q11Edge082_exact q11EdgeS004G033082E0U q11EdgeS004G033082Y q11EdgeS004G033082E0LogArgument q11EdgeS004G033082E0AtanArgument q11EdgeS004G033082E0LogValue q11EdgeS004G033082E0AtanValue q11EdgeS004G033082E0
    q11EdgeS004G033082E0LogArgument_exact q11EdgeS004G033082E0AtanArgument_exact q11EdgeS004G033082E0LogValue_exact q11EdgeS004G033082E0AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G033082E0U = N3.frac (737363555837091577081) (409946365931480845000) := rfl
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
  have hInt17 : 0 < (409946365931480845000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 409946365931480844999 rfl
  have hInt18 : (0 : Int) * 409946365931480845000 ≤ (737363555837091577081 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 737363555837091577081 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS004G033082E0U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (81989273186296169 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 81989273186296168 rfl
  have hInt22 : (0 : Int) * 81989273186296169 ≤ (79923282557500000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 79923282557500000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS004G033082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS004G033082E0LogValue.lo = N3.frac (1574089319817) (1099511627776) := rfl
  have hBridge25 : q11EdgeS004G033082E0LogValue.hi = N3.frac (1574089319819) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1574089319817 : Int) * (2199023255552 : Int) = (1574089319817 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G033082E0LogValue.lo) = N3.frac (1574089319817) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1574089319819 : Int) * (2199023255552 : Int) = (1574089319819 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G033082E0LogValue.hi) = N3.frac (1574089319819) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS004G033082E0AtanValue.lo = N3.frac (295260707765) (274877906944) := rfl
  have hBridge37 : q11EdgeS004G033082E0AtanValue.hi = N3.frac (590521415531) (549755813888) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1574089319817 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-624933935735 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G033082E0LogValue.lo) - (1 : Rat)) = N3.frac (-624933935735) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (409946365931480845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (180296318442471301747245580288000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (737363555837091577081 : Int) * (-624933935735 : Int) * (180296318442471301747245580288000 : Int) = (-92160701803365614352169490577907 : Int) * 409946365931480845000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS004G033082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G033082E0LogValue.lo) - (1 : Rat))) = N3.frac (-92160701803365614352169490577907) (180296318442471301747245580288000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (81989273186296169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (704282493915903522450178048 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (79923282557500000 : Int) * (295260707765 : Int) * (704282493915903522450178048 : Int) = (737443905463422790905859375 : Int) * 81989273186296169 * 274877906944 := rfl
  have hBridge52 : (q11EdgeS004G033082Y * q11EdgeS004G033082E0AtanValue.lo) = N3.frac (737443905463422790905859375) (704282493915903522450178048) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (180296318442471301747245580288000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (704282493915903522450178048 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (180296318442471301747245580288000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-92160701803365614352169490577907 : Int) * 704282493915903522450178048 + (737443905463422790905859375 : Int) * 180296318442471301747245580288000) * (180296318442471301747245580288000 : Int) = (96624937995270620119730509422093 : Int) * 180296318442471301747245580288000 * 704282493915903522450178048 := rfl
  have hBridge57 : ((q11EdgeS004G033082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G033082E0LogValue.lo) - (1 : Rat))) + (q11EdgeS004G033082Y * q11EdgeS004G033082E0AtanValue.lo)) = N3.frac (96624937995270620119730509422093) (180296318442471301747245580288000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1574089319819 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-624933935733 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G033082E0LogValue.hi) - (1 : Rat)) = N3.frac (-624933935733) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (409946365931480845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (901481592212356508736227901440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (737363555837091577081 : Int) * (-624933935733 : Int) * (901481592212356508736227901440000 : Int) = (-460803509015353344649173269735373 : Int) * 409946365931480845000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS004G033082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G033082E0LogValue.hi) - (1 : Rat))) = N3.frac (-460803509015353344649173269735373) (901481592212356508736227901440000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (81989273186296169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (1408564987831807044900356096 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (79923282557500000 : Int) * (590521415531 : Int) * (1408564987831807044900356096 : Int) = (1474887810929343184391640625 : Int) * 81989273186296169 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS004G033082Y * q11EdgeS004G033082E0AtanValue.hi) = N3.frac (1474887810929343184391640625) (1408564987831807044900356096) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (901481592212356508736227901440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1408564987831807044900356096 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (901481592212356508736227901440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-460803509015353344649173269735373 : Int) * 1408564987831807044900356096 + (1474887810929343184391640625 : Int) * 901481592212356508736227901440000) * (901481592212356508736227901440000 : Int) = (483124689979426293361476730264627 : Int) * 901481592212356508736227901440000 * 1408564987831807044900356096 := rfl
  have hBridge77 : ((q11EdgeS004G033082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G033082E0LogValue.hi) - (1 : Rat))) + (q11EdgeS004G033082Y * q11EdgeS004G033082E0AtanValue.hi)) = N3.frac (483124689979426293361476730264627) (901481592212356508736227901440000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (180296318442471301747245580288000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (589253534274 : Int) * 180296318442471301747245580288000 ≤ (96624937995270620119730509422093 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 118288216091858799805152695943168 rfl
  have hInt80 : (96624937995270620119730509422093 : Int) * 1099511627776 < ((589253534274 : Int)+1) * 180296318442471301747245580288000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 62008102350612501942092884344831 rfl
  have hBridge81 : (rdn ((q11EdgeS004G033082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G033082E0LogValue.lo) - (1 : Rat))) + (q11EdgeS004G033082Y * q11EdgeS004G033082E0AtanValue.lo))) = N3.frac (589253534274) 1099511627776 := root129_rdn_cert (589253534274 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (901481592212356508736227901440000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((589253534279 : Int)-1) * 901481592212356508736227901440000 < (483124689979426293361476730264627 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 364525888732108282811070443159551 rfl
  have hInt84 : (483124689979426293361476730264627 : Int) * 1099511627776 ≤ (589253534279 : Int) * 901481592212356508736227901440000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 536955703480248225925157458280448 rfl
  have hBridge85 : (rup ((q11EdgeS004G033082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G033082E0LogValue.hi) - (1 : Rat))) + (q11EdgeS004G033082Y * q11EdgeS004G033082E0AtanValue.hi))) = N3.frac (589253534279) 1099511627776 := root129_rup_cert (589253534279 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS004G033082E0.g.lo = N3.frac (294626767137) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (589253534274 : Int) * 549755813888 = (294626767137 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS004G033082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G033082E0LogValue.lo) - (1 : Rat))) + (q11EdgeS004G033082Y * q11EdgeS004G033082E0AtanValue.lo))) = q11EdgeS004G033082E0.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS004G033082E0.g.hi = N3.frac (589253534279) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (589253534279 : Int) * 1099511627776 = (589253534279 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS004G033082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G033082E0LogValue.hi) - (1 : Rat))) + (q11EdgeS004G033082Y * q11EdgeS004G033082E0AtanValue.hi))) = q11EdgeS004G033082E0.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS004G033082E0.l.lo = N3.frac (1574089319817) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1574089319817 : Int) * 2199023255552 = (1574089319817 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G033082E0LogValue.lo) = q11EdgeS004G033082E0.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS004G033082E0.l.hi = N3.frac (1574089319819) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1574089319819 : Int) * 2199023255552 = (1574089319819 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G033082E0LogValue.hi) = q11EdgeS004G033082E0.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS004G033082E0.a.lo = N3.frac (295260707765) (274877906944) := rfl
  have hInt107 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (295260707765 : Int) * 274877906944 = (295260707765 : Int) * 274877906944 := rfl
  have hBridge110 : q11EdgeS004G033082E0AtanValue.lo = q11EdgeS004G033082E0.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS004G033082E0.a.hi = N3.frac (590521415531) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (590521415531 : Int) * 549755813888 = (590521415531 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS004G033082E0AtanValue.hi = q11EdgeS004G033082E0.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS004G033082E0_exact : edge (q11EdgeS004G033082X) q11EdgeS004G033082Y = q11EdgeS004G033082E0 := by
  rw [q11EdgeS004G033082E0U_exact]
  exact q11EdgeS004G033082E0AtU_exact

end Li2Lean.P0.Q11Data
end
