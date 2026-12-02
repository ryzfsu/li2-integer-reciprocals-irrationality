/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S004G005.Coordinates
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
def q11EdgeS004G005082F01U : Rat := ((803465477236219995709 : Rat) / 216436121822655205000)
def q11EdgeS004G005082F01LogArgument : Rat := ((662795306400463984222439162758759978412681 : Rat) / 46844594829631244658081196313592025000000)
def q11EdgeS004G005082F01AtanArgument : Rat := ((803465477236219995709 : Rat) / 131295595090000000000)
theorem q11EdgeS004G005082F01U_exact : q11EdgeS004G005082X + frequencyEdge 1 = q11EdgeS004G005082F01U := by
  have hBridge1 : q11EdgeS004G005082X = N3.frac (478811294502237188209) (216436121822655205000) := rfl
  have hBridge2 : frequencyEdge 1 = N3.frac (3) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (216436121822655205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (216436121822655205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((478811294502237188209 : Int) * 2 + (3 : Int) * 216436121822655205000) * (216436121822655205000 : Int) = (803465477236219995709 : Int) * 216436121822655205000 * 2 := rfl
  have hBridge7 : (q11EdgeS004G005082X + frequencyEdge 1) = N3.frac (803465477236219995709) (216436121822655205000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS004G005082F01U = N3.frac (803465477236219995709) (216436121822655205000) := rfl
  have hInt9 : (216436121822655205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (216436121822655205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (803465477236219995709 : Int) * 216436121822655205000 = (803465477236219995709 : Int) * 216436121822655205000 := rfl
  have hBridge12 : (q11EdgeS004G005082X + frequencyEdge 1) = q11EdgeS004G005082F01U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS004G005082F01LogArgument_exact : q11EdgeS004G005082F01U ^ 2 + q11EdgeS004G005082Y ^ 2 = q11EdgeS004G005082F01LogArgument := by
  have hBridge1 : q11EdgeS004G005082F01U = N3.frac (803465477236219995709) (216436121822655205000) := rfl
  have hInt2 : (216436121822655205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (216436121822655205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (46844594829631244658081196313592025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (803465477236219995709 : Int) * (803465477236219995709 : Int) * (46844594829631244658081196313592025000000 : Int) = (645556773110426752114339162758759978412681 : Int) * 216436121822655205000 * 216436121822655205000 := rfl
  have hBridge6 : (q11EdgeS004G005082F01U * q11EdgeS004G005082F01U) = N3.frac (645556773110426752114339162758759978412681) (46844594829631244658081196313592025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G005082F01U ^ 2) = (q11EdgeS004G005082F01U * q11EdgeS004G005082F01U) := pow_two q11EdgeS004G005082F01U
  have hBridge8 : (q11EdgeS004G005082F01U ^ 2) = N3.frac (645556773110426752114339162758759978412681) (46844594829631244658081196313592025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G005082Y = N3.frac (26259119018000000) (43287224364531041) := rfl
  have hInt10 : (43287224364531041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (43287224364531041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1873783793185249786323247852543681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (26259119018000000 : Int) * (26259119018000000 : Int) * (1873783793185249786323247852543681 : Int) = (689541331601489284324000000000000 : Int) * 43287224364531041 * 43287224364531041 := rfl
  have hBridge14 : (q11EdgeS004G005082Y * q11EdgeS004G005082Y) = N3.frac (689541331601489284324000000000000) (1873783793185249786323247852543681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS004G005082Y ^ 2) = (q11EdgeS004G005082Y * q11EdgeS004G005082Y) := pow_two q11EdgeS004G005082Y
  have hBridge16 : (q11EdgeS004G005082Y ^ 2) = N3.frac (689541331601489284324000000000000) (1873783793185249786323247852543681) := hBridge15.trans hBridge14
  have hInt17 : (46844594829631244658081196313592025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1873783793185249786323247852543681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (46844594829631244658081196313592025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((645556773110426752114339162758759978412681 : Int) * 1873783793185249786323247852543681 + (689541331601489284324000000000000 : Int) * 46844594829631244658081196313592025000000) * (46844594829631244658081196313592025000000 : Int) = (662795306400463984222439162758759978412681 : Int) * 46844594829631244658081196313592025000000 * 1873783793185249786323247852543681 := rfl
  have hBridge21 : ((q11EdgeS004G005082F01U ^ 2) + (q11EdgeS004G005082Y ^ 2)) = N3.frac (662795306400463984222439162758759978412681) (46844594829631244658081196313592025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS004G005082F01LogArgument = N3.frac (662795306400463984222439162758759978412681) (46844594829631244658081196313592025000000) := rfl
  have hInt23 : (46844594829631244658081196313592025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (46844594829631244658081196313592025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (662795306400463984222439162758759978412681 : Int) * 46844594829631244658081196313592025000000 = (662795306400463984222439162758759978412681 : Int) * 46844594829631244658081196313592025000000 := rfl
  have hBridge26 : ((q11EdgeS004G005082F01U ^ 2) + (q11EdgeS004G005082Y ^ 2)) = q11EdgeS004G005082F01LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS004G005082F01AtanArgument_exact : q11EdgeS004G005082F01U / q11EdgeS004G005082Y = q11EdgeS004G005082F01AtanArgument := by
  have hBridge1 : q11EdgeS004G005082F01U = N3.frac (803465477236219995709) (216436121822655205000) := rfl
  have hBridge2 : q11EdgeS004G005082Y = N3.frac (26259119018000000) (43287224364531041) := rfl
  have hInt3 : (216436121822655205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (43287224364531041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (131295595090000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (26259119018000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (803465477236219995709 : Int) * 43287224364531041 * (131295595090000000000 : Int) = (803465477236219995709 : Int) * 216436121822655205000 * (26259119018000000 : Int) := rfl
  have hBridge8 : (q11EdgeS004G005082F01U / q11EdgeS004G005082Y) = N3.frac (803465477236219995709) (131295595090000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS004G005082F01AtanArgument = N3.frac (803465477236219995709) (131295595090000000000) := rfl
  have hInt10 : (131295595090000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (131295595090000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (803465477236219995709 : Int) * 131295595090000000000 = (803465477236219995709 : Int) * 131295595090000000000 := rfl
  have hBridge13 : (q11EdgeS004G005082F01U / q11EdgeS004G005082Y) = q11EdgeS004G005082F01AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS004G005082F01LogK : Int := 4
def q11EdgeS004G005082F01LogDown : Rat := ((243074717609 : Rat) / 274877906944)
def q11EdgeS004G005082F01LogUp : Rat := ((972298870437 : Rat) / 1099511627776)
def q11EdgeS004G005082F01LogY : Rat := ((-31803189335 : Rat) / 517952624553)
theorem q11EdgeS004G005082F01LogK_exact : logRed q11EdgeS004G005082F01LogArgument = q11EdgeS004G005082F01LogK := by
  have hBridge1 : q11EdgeS004G005082F01LogArgument = N3.frac (662795306400463984222439162758759978412681) (46844594829631244658081196313592025000000) := rfl
  have hInt2 : (46844594829631244658081196313592025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-22031507813483260247818310807642672502279 : Int) * 662795306400463984222439162758759978412681 + (311719634352888309090628170656159419053151 : Int) * 46844594829631244658081196313592025000000 = 1 := rfl
  have hBridge4 : q11EdgeS004G005082F01LogArgument.num = (662795306400463984222439162758759978412681 : Int) ∧ q11EdgeS004G005082F01LogArgument.den = (46844594829631244658081196313592025000000 : Nat) := N3.canonical hInt2 (-22031507813483260247818310807642672502279) (311719634352888309090628170656159419053151) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 138 ≤ 662795306400463984222439162758759978412681 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (662795306400463984222439162758759978412681 : Nat) < 2 ^ (138 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 662795306400463984222439162758759978412681 = 138 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 135 ≤ 46844594829631244658081196313592025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (46844594829631244658081196313592025000000 : Nat) < 2 ^ (135 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 46844594829631244658081196313592025000000 = 135 := N3.log2 hInt8 hInt9
  have hBridge11 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt12 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt13 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge14 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (3 : Int) = (8 : Rat) := hBridge14
  have hBridge16 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge15.trans hBridge11
  have hInt17 : (46844594829631244658081196313592025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (374756758637049957264649570508736200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (662795306400463984222439162758759978412681 : Int) * 1 * (374756758637049957264649570508736200000000 : Int) = (662795306400463984222439162758759978412681 : Int) * 46844594829631244658081196313592025000000 * (8 : Int) := rfl
  have hBridge22 : (q11EdgeS004G005082F01LogArgument / pow2z (3 : Int)) = N3.frac (662795306400463984222439162758759978412681) (374756758637049957264649570508736200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (374756758637049957264649570508736200000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 374756758637049957264649570508736199999999 rfl
  have hInt41 : (4 : Int) * 374756758637049957264649570508736200000000 < (662795306400463984222439162758759978412681 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 489358884653192123608719206241335135238042 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS004G005082F01LogArgument / pow2z (3 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (138 : Int) - 135 = 3 := rfl
  have he : (Nat.log2 q11EdgeS004G005082F01LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS004G005082F01LogArgument.den : Int) = 3 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 662795306400463984222439162758759978412681 : Int) - (Nat.log2 46844594829631244658081196313592025000000 : Int)) = 3
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS004G005082F01LogArgument (3) he hBridge42
theorem q11EdgeS004G005082F01LogDown_exact : rdn (q11EdgeS004G005082F01LogArgument / pow2z q11EdgeS004G005082F01LogK) = q11EdgeS004G005082F01LogDown := by
  have hBridge1 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt2 : 0 ≤ (4 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hInt3 : ((2 : Int) ^ 4) = 16 := rfl
  have hBridge4 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (4 : Int) = (16 : Rat) := hBridge4
  have hBridge6 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G005082F01LogK = pow2z (4 : Int) := by simp only [q11EdgeS004G005082F01LogK]
  have hBridge8 : pow2z q11EdgeS004G005082F01LogK = N3.frac (16) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G005082F01LogArgument = N3.frac (662795306400463984222439162758759978412681) (46844594829631244658081196313592025000000) := rfl
  have hInt10 : (46844594829631244658081196313592025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (749513517274099914529299141017472400000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (16 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (662795306400463984222439162758759978412681 : Int) * 1 * (749513517274099914529299141017472400000000 : Int) = (662795306400463984222439162758759978412681 : Int) * 46844594829631244658081196313592025000000 * (16 : Int) := rfl
  have hBridge15 : (q11EdgeS004G005082F01LogArgument / pow2z q11EdgeS004G005082F01LogK) = N3.frac (662795306400463984222439162758759978412681) (749513517274099914529299141017472400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (749513517274099914529299141017472400000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (972298870436 : Int) * 749513517274099914529299141017472400000000 ≤ (662795306400463984222439162758759978412681 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 546105918634766071981292408003540590227456 rfl
  have hInt18 : (662795306400463984222439162758759978412681 : Int) * 1099511627776 < ((972298870436 : Int)+1) * 749513517274099914529299141017472400000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 203407598639333842548006733013931809772543 rfl
  have hBridge19 : (rdn (q11EdgeS004G005082F01LogArgument / pow2z q11EdgeS004G005082F01LogK)) = N3.frac (972298870436) 1099511627776 := root129_rdn_cert (972298870436 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G005082F01LogDown = N3.frac (243074717609) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (972298870436 : Int) * 274877906944 = (243074717609 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS004G005082F01LogArgument / pow2z q11EdgeS004G005082F01LogK)) = q11EdgeS004G005082F01LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G005082F01LogUp_exact : rup (q11EdgeS004G005082F01LogArgument / pow2z q11EdgeS004G005082F01LogK) = q11EdgeS004G005082F01LogUp := by
  have hBridge1 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt2 : 0 ≤ (4 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hInt3 : ((2 : Int) ^ 4) = 16 := rfl
  have hBridge4 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (4 : Int) = (16 : Rat) := hBridge4
  have hBridge6 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G005082F01LogK = pow2z (4 : Int) := by simp only [q11EdgeS004G005082F01LogK]
  have hBridge8 : pow2z q11EdgeS004G005082F01LogK = N3.frac (16) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G005082F01LogArgument = N3.frac (662795306400463984222439162758759978412681) (46844594829631244658081196313592025000000) := rfl
  have hInt10 : (46844594829631244658081196313592025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (749513517274099914529299141017472400000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (16 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (662795306400463984222439162758759978412681 : Int) * 1 * (749513517274099914529299141017472400000000 : Int) = (662795306400463984222439162758759978412681 : Int) * 46844594829631244658081196313592025000000 * (16 : Int) := rfl
  have hBridge15 : (q11EdgeS004G005082F01LogArgument / pow2z q11EdgeS004G005082F01LogK) = N3.frac (662795306400463984222439162758759978412681) (749513517274099914529299141017472400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (749513517274099914529299141017472400000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((972298870437 : Int)-1) * 749513517274099914529299141017472400000000 < (662795306400463984222439162758759978412681 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 546105918634766071981292408003540590227455 rfl
  have hInt18 : (662795306400463984222439162758759978412681 : Int) * 1099511627776 ≤ (972298870437 : Int) * 749513517274099914529299141017472400000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 203407598639333842548006733013931809772544 rfl
  have hBridge19 : (rup (q11EdgeS004G005082F01LogArgument / pow2z q11EdgeS004G005082F01LogK)) = N3.frac (972298870437) 1099511627776 := root129_rup_cert (972298870437 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G005082F01LogUp = N3.frac (972298870437) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (972298870437 : Int) * 1099511627776 = (972298870437 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS004G005082F01LogArgument / pow2z q11EdgeS004G005082F01LogK)) = q11EdgeS004G005082F01LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G005082F01LogY_exact : logCoordinate q11EdgeS004G005082F01LogDown = q11EdgeS004G005082F01LogY := by
  have hBridge1 : q11EdgeS004G005082F01LogDown = N3.frac (243074717609) (274877906944) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((243074717609 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (-31803189335 : Int) * 274877906944 * 1 := rfl
  have hBridge7 : (q11EdgeS004G005082F01LogDown - (1 : Rat)) = N3.frac (-31803189335) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((243074717609 : Int) * 1 + (1 : Int) * 274877906944) * (274877906944 : Int) = (517952624553 : Int) * 274877906944 * 1 := rfl
  have hBridge13 : (q11EdgeS004G005082F01LogDown + (1 : Rat)) = N3.frac (517952624553) (274877906944) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (517952624553 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (517952624553 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-31803189335 : Int) * 274877906944 * (517952624553 : Int) = (-31803189335 : Int) * 274877906944 * (517952624553 : Int) := rfl
  have hBridge19 : ((q11EdgeS004G005082F01LogDown - (1 : Rat)) / (q11EdgeS004G005082F01LogDown + (1 : Rat))) = N3.frac (-31803189335) (517952624553) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS004G005082F01LogDown = ((q11EdgeS004G005082F01LogDown - (1 : Rat)) / (q11EdgeS004G005082F01LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS004G005082F01LogDown = N3.frac (-31803189335) (517952624553) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS004G005082F01LogY = N3.frac (-31803189335) (517952624553) := rfl
  have hInt23 : (517952624553 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (517952624553 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-31803189335 : Int) * 517952624553 = (-31803189335 : Int) * 517952624553 := rfl
  have hBridge26 : logCoordinate q11EdgeS004G005082F01LogDown = q11EdgeS004G005082F01LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS004G005082F01LogH0 : Rat := ((15305226035847857334493085878986594758628344287635643482371020216378443957395480191142719366327580945143741386511623364 : Rat) / 15285972209903290374195585014761041514278535598825986606760102410297171896726015667084241586274064879000603435230828539)
def q11EdgeS004G005082F01LogH1 : Rat := ((19035999818299235253592382478948887391345030064496404762787972945573050516404691186393968119737 : Rat) / 56978759463963575021415282594132991090475415609131723888998410182413078204854921788230921696971)
def q11EdgeS004G005082F01LogH2 : Rat := ((212963079911340052991476601409559651713640931036339708123169401137360544 : Rat) / 1061947184474424335642697117009651282327636593849385534066768959801017095)
def q11EdgeS004G005082F01LogH3 : Rat := ((113430633355142685062231229735019906395732281713 : Rat) / 791685767273606684759754870388012813636053501291)
def q11EdgeS004G005082F01LogH4 : Rat := ((328903013306850164736436 : Rat) / 2951024134094750762947899)
def q11EdgeS004G005082F01LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G005082F01LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G005082F01LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G005082F01LogP1 : Rat := ((1011442851877857742225 : Rat) / 268274921281340978449809)
def q11EdgeS004G005082F01LogP2 : Rat := ((1023016642614814076907588382534374547950625 : Rat) / 71971433388509698614523170035273892148732136481)
def q11EdgeS004G005082F01LogP3 : Rat := ((1034722870524838724926784863057289445742282021348315663277640625 : Rat) / 19308130626807715193503583945630023315047938069988827892123071996382129)
def q11EdgeS004G005082F01LogP4 : Rat := ((1046563051066886229202657972000784601645561462586224592993534476774934817387437890625 : Rat) / 5179887223996688638310480235830271917315946873557429444454400925673916200441356526202811063361)
def q11EdgeS004G005082F01LogP5 : Rat := ((1058538717041083476463059958607140940994792013543059440902107066348107086841855529942455071616478994140625 : Rat) / 1389633837263935488563235001341912864934412327165998782432736582754288354247819606098567416934005898090963948657348049)
def q11EdgeS004G005082F01LogP6 : Rat := ((1070651418787162163762222433933164366196261912554072714660864966703670116878198506492625924720095185757948975822303066650390625 : Rat) / 372803908301870092806196534676578476125668387781918431086659734818862746382810048078560004674347705202624896210246493207377618773664990572641)
theorem q11EdgeS004G005082F01LogH6_exact : hsum (q11EdgeS004G005082F01LogY ^ 2) 6 0 = q11EdgeS004G005082F01LogH6 := by
  have hBridge1 : q11EdgeS004G005082F01LogY = N3.frac (-31803189335) (517952624553) := rfl
  have hInt2 : (517952624553 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (517952624553 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (268274921281340978449809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-31803189335 : Int) * (-31803189335 : Int) * (268274921281340978449809 : Int) = (1011442851877857742225 : Int) * 517952624553 * 517952624553 := rfl
  have hBridge6 : (q11EdgeS004G005082F01LogY * q11EdgeS004G005082F01LogY) = N3.frac (1011442851877857742225) (268274921281340978449809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G005082F01LogY ^ 2) = (q11EdgeS004G005082F01LogY * q11EdgeS004G005082F01LogY) := pow_two q11EdgeS004G005082F01LogY
  have hBridge8 : (q11EdgeS004G005082F01LogY ^ 2) = N3.frac (1011442851877857742225) (268274921281340978449809) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G005082F01LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS004G005082F01LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS004G005082F01LogH5_exact : hsum (q11EdgeS004G005082F01LogY ^ 2) 5 1 = q11EdgeS004G005082F01LogH5 := by
  have hBridge1 : q11EdgeS004G005082F01LogY = N3.frac (-31803189335) (517952624553) := rfl
  have hInt2 : (517952624553 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (517952624553 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (268274921281340978449809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-31803189335 : Int) * (-31803189335 : Int) * (268274921281340978449809 : Int) = (1011442851877857742225 : Int) * 517952624553 * 517952624553 := rfl
  have hBridge6 : (q11EdgeS004G005082F01LogY * q11EdgeS004G005082F01LogY) = N3.frac (1011442851877857742225) (268274921281340978449809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G005082F01LogY ^ 2) = (q11EdgeS004G005082F01LogY * q11EdgeS004G005082F01LogY) := pow_two q11EdgeS004G005082F01LogY
  have hBridge8 : (q11EdgeS004G005082F01LogY ^ 2) = N3.frac (1011442851877857742225) (268274921281340978449809) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G005082F01LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G005082F01LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (268274921281340978449809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1011442851877857742225 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 268274921281340978449809 * 1 := rfl
  have hBridge23 : ((q11EdgeS004G005082F01LogY ^ 2) * q11EdgeS004G005082F01LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G005082F01LogY ^ 2) * q11EdgeS004G005082F01LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G005082F01LogY ^ 2) * q11EdgeS004G005082F01LogH6)) = q11EdgeS004G005082F01LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G005082F01LogY ^ 2) 5 0 q11EdgeS004G005082F01LogH6 q11EdgeS004G005082F01LogH5 q11EdgeS004G005082F01LogH6_exact hBridge32
theorem q11EdgeS004G005082F01LogH4_exact : hsum (q11EdgeS004G005082F01LogY ^ 2) 4 2 = q11EdgeS004G005082F01LogH4 := by
  have hBridge1 : q11EdgeS004G005082F01LogY = N3.frac (-31803189335) (517952624553) := rfl
  have hInt2 : (517952624553 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (517952624553 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (268274921281340978449809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-31803189335 : Int) * (-31803189335 : Int) * (268274921281340978449809 : Int) = (1011442851877857742225 : Int) * 517952624553 * 517952624553 := rfl
  have hBridge6 : (q11EdgeS004G005082F01LogY * q11EdgeS004G005082F01LogY) = N3.frac (1011442851877857742225) (268274921281340978449809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G005082F01LogY ^ 2) = (q11EdgeS004G005082F01LogY * q11EdgeS004G005082F01LogY) := pow_two q11EdgeS004G005082F01LogY
  have hBridge8 : (q11EdgeS004G005082F01LogY ^ 2) = N3.frac (1011442851877857742225) (268274921281340978449809) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G005082F01LogH4 = N3.frac (328903013306850164736436) (2951024134094750762947899) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G005082F01LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (268274921281340978449809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2951024134094750762947899 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1011442851877857742225 : Int) * (1 : Int) * (2951024134094750762947899 : Int) = (1011442851877857742225 : Int) * 268274921281340978449809 * 11 := rfl
  have hBridge23 : ((q11EdgeS004G005082F01LogY ^ 2) * q11EdgeS004G005082F01LogH5) = N3.frac (1011442851877857742225) (2951024134094750762947899) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2951024134094750762947899 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2951024134094750762947899 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2951024134094750762947899 + (1011442851877857742225 : Int) * 9) * (2951024134094750762947899 : Int) = (328903013306850164736436 : Int) * 9 * 2951024134094750762947899 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G005082F01LogY ^ 2) * q11EdgeS004G005082F01LogH5)) = N3.frac (328903013306850164736436) (2951024134094750762947899) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2951024134094750762947899 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2951024134094750762947899 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (328903013306850164736436 : Int) * 2951024134094750762947899 = (328903013306850164736436 : Int) * 2951024134094750762947899 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G005082F01LogY ^ 2) * q11EdgeS004G005082F01LogH5)) = q11EdgeS004G005082F01LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G005082F01LogY ^ 2) 4 1 q11EdgeS004G005082F01LogH5 q11EdgeS004G005082F01LogH4 q11EdgeS004G005082F01LogH5_exact hBridge32
theorem q11EdgeS004G005082F01LogH3_exact : hsum (q11EdgeS004G005082F01LogY ^ 2) 3 3 = q11EdgeS004G005082F01LogH3 := by
  have hBridge1 : q11EdgeS004G005082F01LogY = N3.frac (-31803189335) (517952624553) := rfl
  have hInt2 : (517952624553 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (517952624553 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (268274921281340978449809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-31803189335 : Int) * (-31803189335 : Int) * (268274921281340978449809 : Int) = (1011442851877857742225 : Int) * 517952624553 * 517952624553 := rfl
  have hBridge6 : (q11EdgeS004G005082F01LogY * q11EdgeS004G005082F01LogY) = N3.frac (1011442851877857742225) (268274921281340978449809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G005082F01LogY ^ 2) = (q11EdgeS004G005082F01LogY * q11EdgeS004G005082F01LogY) := pow_two q11EdgeS004G005082F01LogY
  have hBridge8 : (q11EdgeS004G005082F01LogY ^ 2) = N3.frac (1011442851877857742225) (268274921281340978449809) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G005082F01LogH3 = N3.frac (113430633355142685062231229735019906395732281713) (791685767273606684759754870388012813636053501291) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G005082F01LogH4 = N3.frac (328903013306850164736436) (2951024134094750762947899) := rfl
  have hInt19 : (268274921281340978449809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2951024134094750762947899 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (791685767273606684759754870388012813636053501291 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1011442851877857742225 : Int) * (328903013306850164736436 : Int) * (791685767273606684759754870388012813636053501291 : Int) = (332666601770301525123391108160933019153210100 : Int) * 268274921281340978449809 * 2951024134094750762947899 := rfl
  have hBridge23 : ((q11EdgeS004G005082F01LogY ^ 2) * q11EdgeS004G005082F01LogH4) = N3.frac (332666601770301525123391108160933019153210100) (791685767273606684759754870388012813636053501291) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (791685767273606684759754870388012813636053501291 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (791685767273606684759754870388012813636053501291 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 791685767273606684759754870388012813636053501291 + (332666601770301525123391108160933019153210100 : Int) * 7) * (791685767273606684759754870388012813636053501291 : Int) = (113430633355142685062231229735019906395732281713 : Int) * 7 * 791685767273606684759754870388012813636053501291 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G005082F01LogY ^ 2) * q11EdgeS004G005082F01LogH4)) = N3.frac (113430633355142685062231229735019906395732281713) (791685767273606684759754870388012813636053501291) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (791685767273606684759754870388012813636053501291 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (791685767273606684759754870388012813636053501291 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (113430633355142685062231229735019906395732281713 : Int) * 791685767273606684759754870388012813636053501291 = (113430633355142685062231229735019906395732281713 : Int) * 791685767273606684759754870388012813636053501291 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G005082F01LogY ^ 2) * q11EdgeS004G005082F01LogH4)) = q11EdgeS004G005082F01LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G005082F01LogY ^ 2) 3 2 q11EdgeS004G005082F01LogH4 q11EdgeS004G005082F01LogH3 q11EdgeS004G005082F01LogH4_exact hBridge32
theorem q11EdgeS004G005082F01LogH2_exact : hsum (q11EdgeS004G005082F01LogY ^ 2) 2 4 = q11EdgeS004G005082F01LogH2 := by
  have hBridge1 : q11EdgeS004G005082F01LogY = N3.frac (-31803189335) (517952624553) := rfl
  have hInt2 : (517952624553 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (517952624553 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (268274921281340978449809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-31803189335 : Int) * (-31803189335 : Int) * (268274921281340978449809 : Int) = (1011442851877857742225 : Int) * 517952624553 * 517952624553 := rfl
  have hBridge6 : (q11EdgeS004G005082F01LogY * q11EdgeS004G005082F01LogY) = N3.frac (1011442851877857742225) (268274921281340978449809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G005082F01LogY ^ 2) = (q11EdgeS004G005082F01LogY * q11EdgeS004G005082F01LogY) := pow_two q11EdgeS004G005082F01LogY
  have hBridge8 : (q11EdgeS004G005082F01LogY ^ 2) = N3.frac (1011442851877857742225) (268274921281340978449809) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G005082F01LogH2 = N3.frac (212963079911340052991476601409559651713640931036339708123169401137360544) (1061947184474424335642697117009651282327636593849385534066768959801017095) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G005082F01LogH3 = N3.frac (113430633355142685062231229735019906395732281713) (791685767273606684759754870388012813636053501291) := rfl
  have hInt19 : (268274921281340978449809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (791685767273606684759754870388012813636053501291 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (212389436894884867128539423401930256465527318769877106813353791960203419 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1011442851877857742225 : Int) * (113430633355142685062231229735019906395732281713 : Int) * (212389436894884867128539423401930256465527318769877106813353791960203419 : Int) = (114728603291037172587435601525879049622722453292520261963121835431425 : Int) * 268274921281340978449809 * 791685767273606684759754870388012813636053501291 := rfl
  have hBridge23 : ((q11EdgeS004G005082F01LogY ^ 2) * q11EdgeS004G005082F01LogH3) = N3.frac (114728603291037172587435601525879049622722453292520261963121835431425) (212389436894884867128539423401930256465527318769877106813353791960203419) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (212389436894884867128539423401930256465527318769877106813353791960203419 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1061947184474424335642697117009651282327636593849385534066768959801017095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 212389436894884867128539423401930256465527318769877106813353791960203419 + (114728603291037172587435601525879049622722453292520261963121835431425 : Int) * 5) * (1061947184474424335642697117009651282327636593849385534066768959801017095 : Int) = (212963079911340052991476601409559651713640931036339708123169401137360544 : Int) * 5 * 212389436894884867128539423401930256465527318769877106813353791960203419 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G005082F01LogY ^ 2) * q11EdgeS004G005082F01LogH3)) = N3.frac (212963079911340052991476601409559651713640931036339708123169401137360544) (1061947184474424335642697117009651282327636593849385534066768959801017095) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1061947184474424335642697117009651282327636593849385534066768959801017095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1061947184474424335642697117009651282327636593849385534066768959801017095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (212963079911340052991476601409559651713640931036339708123169401137360544 : Int) * 1061947184474424335642697117009651282327636593849385534066768959801017095 = (212963079911340052991476601409559651713640931036339708123169401137360544 : Int) * 1061947184474424335642697117009651282327636593849385534066768959801017095 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G005082F01LogY ^ 2) * q11EdgeS004G005082F01LogH3)) = q11EdgeS004G005082F01LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G005082F01LogY ^ 2) 2 3 q11EdgeS004G005082F01LogH3 q11EdgeS004G005082F01LogH2 q11EdgeS004G005082F01LogH3_exact hBridge32
theorem q11EdgeS004G005082F01LogH1_exact : hsum (q11EdgeS004G005082F01LogY ^ 2) 1 5 = q11EdgeS004G005082F01LogH1 := by
  have hBridge1 : q11EdgeS004G005082F01LogY = N3.frac (-31803189335) (517952624553) := rfl
  have hInt2 : (517952624553 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (517952624553 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (268274921281340978449809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-31803189335 : Int) * (-31803189335 : Int) * (268274921281340978449809 : Int) = (1011442851877857742225 : Int) * 517952624553 * 517952624553 := rfl
  have hBridge6 : (q11EdgeS004G005082F01LogY * q11EdgeS004G005082F01LogY) = N3.frac (1011442851877857742225) (268274921281340978449809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G005082F01LogY ^ 2) = (q11EdgeS004G005082F01LogY * q11EdgeS004G005082F01LogY) := pow_two q11EdgeS004G005082F01LogY
  have hBridge8 : (q11EdgeS004G005082F01LogY ^ 2) = N3.frac (1011442851877857742225) (268274921281340978449809) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G005082F01LogH1 = N3.frac (19035999818299235253592382478948887391345030064496404762787972945573050516404691186393968119737) (56978759463963575021415282594132991090475415609131723888998410182413078204854921788230921696971) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G005082F01LogH2 = N3.frac (212963079911340052991476601409559651713640931036339708123169401137360544) (1061947184474424335642697117009651282327636593849385534066768959801017095) := rfl
  have hInt19 : (268274921281340978449809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1061947184474424335642697117009651282327636593849385534066768959801017095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (56978759463963575021415282594132991090475415609131723888998410182413078204854921788230921696971 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1011442851877857742225 : Int) * (212963079911340052991476601409559651713640931036339708123169401137360544 : Int) * (56978759463963575021415282594132991090475415609131723888998410182413078204854921788230921696971 : Int) = (43079996978043579787288280904557027853224861452496799788502884768691114786383923650327554080 : Int) * 268274921281340978449809 * 1061947184474424335642697117009651282327636593849385534066768959801017095 := rfl
  have hBridge23 : ((q11EdgeS004G005082F01LogY ^ 2) * q11EdgeS004G005082F01LogH2) = N3.frac (43079996978043579787288280904557027853224861452496799788502884768691114786383923650327554080) (56978759463963575021415282594132991090475415609131723888998410182413078204854921788230921696971) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (56978759463963575021415282594132991090475415609131723888998410182413078204854921788230921696971 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (56978759463963575021415282594132991090475415609131723888998410182413078204854921788230921696971 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 56978759463963575021415282594132991090475415609131723888998410182413078204854921788230921696971 + (43079996978043579787288280904557027853224861452496799788502884768691114786383923650327554080 : Int) * 3) * (56978759463963575021415282594132991090475415609131723888998410182413078204854921788230921696971 : Int) = (19035999818299235253592382478948887391345030064496404762787972945573050516404691186393968119737 : Int) * 3 * 56978759463963575021415282594132991090475415609131723888998410182413078204854921788230921696971 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G005082F01LogY ^ 2) * q11EdgeS004G005082F01LogH2)) = N3.frac (19035999818299235253592382478948887391345030064496404762787972945573050516404691186393968119737) (56978759463963575021415282594132991090475415609131723888998410182413078204854921788230921696971) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (56978759463963575021415282594132991090475415609131723888998410182413078204854921788230921696971 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (56978759463963575021415282594132991090475415609131723888998410182413078204854921788230921696971 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (19035999818299235253592382478948887391345030064496404762787972945573050516404691186393968119737 : Int) * 56978759463963575021415282594132991090475415609131723888998410182413078204854921788230921696971 = (19035999818299235253592382478948887391345030064496404762787972945573050516404691186393968119737 : Int) * 56978759463963575021415282594132991090475415609131723888998410182413078204854921788230921696971 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G005082F01LogY ^ 2) * q11EdgeS004G005082F01LogH2)) = q11EdgeS004G005082F01LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G005082F01LogY ^ 2) 1 4 q11EdgeS004G005082F01LogH2 q11EdgeS004G005082F01LogH1 q11EdgeS004G005082F01LogH2_exact hBridge32
theorem q11EdgeS004G005082F01LogH0_exact : hsum (q11EdgeS004G005082F01LogY ^ 2) 0 6 = q11EdgeS004G005082F01LogH0 := by
  have hBridge1 : q11EdgeS004G005082F01LogY = N3.frac (-31803189335) (517952624553) := rfl
  have hInt2 : (517952624553 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (517952624553 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (268274921281340978449809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-31803189335 : Int) * (-31803189335 : Int) * (268274921281340978449809 : Int) = (1011442851877857742225 : Int) * 517952624553 * 517952624553 := rfl
  have hBridge6 : (q11EdgeS004G005082F01LogY * q11EdgeS004G005082F01LogY) = N3.frac (1011442851877857742225) (268274921281340978449809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G005082F01LogY ^ 2) = (q11EdgeS004G005082F01LogY * q11EdgeS004G005082F01LogY) := pow_two q11EdgeS004G005082F01LogY
  have hBridge8 : (q11EdgeS004G005082F01LogY ^ 2) = N3.frac (1011442851877857742225) (268274921281340978449809) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G005082F01LogH0 = N3.frac (15305226035847857334493085878986594758628344287635643482371020216378443957395480191142719366327580945143741386511623364) (15285972209903290374195585014761041514278535598825986606760102410297171896726015667084241586274064879000603435230828539) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G005082F01LogH1 = N3.frac (19035999818299235253592382478948887391345030064496404762787972945573050516404691186393968119737) (56978759463963575021415282594132991090475415609131723888998410182413078204854921788230921696971) := rfl
  have hInt19 : (268274921281340978449809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (56978759463963575021415282594132991090475415609131723888998410182413078204854921788230921696971 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (15285972209903290374195585014761041514278535598825986606760102410297171896726015667084241586274064879000603435230828539 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1011442851877857742225 : Int) * (19035999818299235253592382478948887391345030064496404762787972945573050516404691186393968119737 : Int) * (15285972209903290374195585014761041514278535598825986606760102410297171896726015667084241586274064879000603435230828539 : Int) = (19253825944566960297500864225553244349808688809656875610917806081272060669464524058477780053516066143137951280794825 : Int) * 268274921281340978449809 * 56978759463963575021415282594132991090475415609131723888998410182413078204854921788230921696971 := rfl
  have hBridge23 : ((q11EdgeS004G005082F01LogY ^ 2) * q11EdgeS004G005082F01LogH1) = N3.frac (19253825944566960297500864225553244349808688809656875610917806081272060669464524058477780053516066143137951280794825) (15285972209903290374195585014761041514278535598825986606760102410297171896726015667084241586274064879000603435230828539) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (15285972209903290374195585014761041514278535598825986606760102410297171896726015667084241586274064879000603435230828539 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (15285972209903290374195585014761041514278535598825986606760102410297171896726015667084241586274064879000603435230828539 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 15285972209903290374195585014761041514278535598825986606760102410297171896726015667084241586274064879000603435230828539 + (19253825944566960297500864225553244349808688809656875610917806081272060669464524058477780053516066143137951280794825 : Int) * 1) * (15285972209903290374195585014761041514278535598825986606760102410297171896726015667084241586274064879000603435230828539 : Int) = (15305226035847857334493085878986594758628344287635643482371020216378443957395480191142719366327580945143741386511623364 : Int) * 1 * 15285972209903290374195585014761041514278535598825986606760102410297171896726015667084241586274064879000603435230828539 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G005082F01LogY ^ 2) * q11EdgeS004G005082F01LogH1)) = N3.frac (15305226035847857334493085878986594758628344287635643482371020216378443957395480191142719366327580945143741386511623364) (15285972209903290374195585014761041514278535598825986606760102410297171896726015667084241586274064879000603435230828539) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (15285972209903290374195585014761041514278535598825986606760102410297171896726015667084241586274064879000603435230828539 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (15285972209903290374195585014761041514278535598825986606760102410297171896726015667084241586274064879000603435230828539 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (15305226035847857334493085878986594758628344287635643482371020216378443957395480191142719366327580945143741386511623364 : Int) * 15285972209903290374195585014761041514278535598825986606760102410297171896726015667084241586274064879000603435230828539 = (15305226035847857334493085878986594758628344287635643482371020216378443957395480191142719366327580945143741386511623364 : Int) * 15285972209903290374195585014761041514278535598825986606760102410297171896726015667084241586274064879000603435230828539 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G005082F01LogY ^ 2) * q11EdgeS004G005082F01LogH1)) = q11EdgeS004G005082F01LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G005082F01LogY ^ 2) 0 5 q11EdgeS004G005082F01LogH1 q11EdgeS004G005082F01LogH0 q11EdgeS004G005082F01LogH1_exact hBridge32
theorem q11EdgeS004G005082F01LogP0_exact : (q11EdgeS004G005082F01LogY ^ 2) ^ (0 : Nat) = q11EdgeS004G005082F01LogP0 := by
  have hBridge1 : q11EdgeS004G005082F01LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G005082F01LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS004G005082F01LogP1_exact : (q11EdgeS004G005082F01LogY ^ 2) ^ (1 : Nat) = q11EdgeS004G005082F01LogP1 := by
  have hBridge1 : q11EdgeS004G005082F01LogP1 = N3.frac (1011442851877857742225) (268274921281340978449809) := rfl
  have hBridge2 : q11EdgeS004G005082F01LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G005082F01LogY = N3.frac (-31803189335) (517952624553) := rfl
  have hInt4 : (517952624553 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (517952624553 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (268274921281340978449809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-31803189335 : Int) * (-31803189335 : Int) * (268274921281340978449809 : Int) = (1011442851877857742225 : Int) * 517952624553 * 517952624553 := rfl
  have hBridge8 : (q11EdgeS004G005082F01LogY * q11EdgeS004G005082F01LogY) = N3.frac (1011442851877857742225) (268274921281340978449809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G005082F01LogY ^ 2) = (q11EdgeS004G005082F01LogY * q11EdgeS004G005082F01LogY) := pow_two q11EdgeS004G005082F01LogY
  have hBridge10 : (q11EdgeS004G005082F01LogY ^ 2) = N3.frac (1011442851877857742225) (268274921281340978449809) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (268274921281340978449809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (268274921281340978449809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (1011442851877857742225 : Int) * (268274921281340978449809 : Int) = (1011442851877857742225 : Int) * 1 * 268274921281340978449809 := rfl
  have hBridge15 : (q11EdgeS004G005082F01LogP0 * (q11EdgeS004G005082F01LogY ^ 2)) = N3.frac (1011442851877857742225) (268274921281340978449809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (268274921281340978449809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (268274921281340978449809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1011442851877857742225 : Int) * 268274921281340978449809 = (1011442851877857742225 : Int) * 268274921281340978449809 := rfl
  have hBridge19 : (q11EdgeS004G005082F01LogP0 * (q11EdgeS004G005082F01LogY ^ 2)) = q11EdgeS004G005082F01LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G005082F01LogY ^ 2) 0 q11EdgeS004G005082F01LogP0 q11EdgeS004G005082F01LogP1 q11EdgeS004G005082F01LogP0_exact hBridge19
theorem q11EdgeS004G005082F01LogP2_exact : (q11EdgeS004G005082F01LogY ^ 2) ^ (2 : Nat) = q11EdgeS004G005082F01LogP2 := by
  have hBridge1 : q11EdgeS004G005082F01LogP2 = N3.frac (1023016642614814076907588382534374547950625) (71971433388509698614523170035273892148732136481) := rfl
  have hBridge2 : q11EdgeS004G005082F01LogP1 = N3.frac (1011442851877857742225) (268274921281340978449809) := rfl
  have hBridge3 : q11EdgeS004G005082F01LogY = N3.frac (-31803189335) (517952624553) := rfl
  have hInt4 : (517952624553 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (517952624553 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (268274921281340978449809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-31803189335 : Int) * (-31803189335 : Int) * (268274921281340978449809 : Int) = (1011442851877857742225 : Int) * 517952624553 * 517952624553 := rfl
  have hBridge8 : (q11EdgeS004G005082F01LogY * q11EdgeS004G005082F01LogY) = N3.frac (1011442851877857742225) (268274921281340978449809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G005082F01LogY ^ 2) = (q11EdgeS004G005082F01LogY * q11EdgeS004G005082F01LogY) := pow_two q11EdgeS004G005082F01LogY
  have hBridge10 : (q11EdgeS004G005082F01LogY ^ 2) = N3.frac (1011442851877857742225) (268274921281340978449809) := hBridge9.trans hBridge8
  have hInt11 : (268274921281340978449809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (268274921281340978449809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (71971433388509698614523170035273892148732136481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1011442851877857742225 : Int) * (1011442851877857742225 : Int) * (71971433388509698614523170035273892148732136481 : Int) = (1023016642614814076907588382534374547950625 : Int) * 268274921281340978449809 * 268274921281340978449809 := rfl
  have hBridge15 : (q11EdgeS004G005082F01LogP1 * (q11EdgeS004G005082F01LogY ^ 2)) = N3.frac (1023016642614814076907588382534374547950625) (71971433388509698614523170035273892148732136481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (71971433388509698614523170035273892148732136481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (71971433388509698614523170035273892148732136481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1023016642614814076907588382534374547950625 : Int) * 71971433388509698614523170035273892148732136481 = (1023016642614814076907588382534374547950625 : Int) * 71971433388509698614523170035273892148732136481 := rfl
  have hBridge19 : (q11EdgeS004G005082F01LogP1 * (q11EdgeS004G005082F01LogY ^ 2)) = q11EdgeS004G005082F01LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G005082F01LogY ^ 2) 1 q11EdgeS004G005082F01LogP1 q11EdgeS004G005082F01LogP2 q11EdgeS004G005082F01LogP1_exact hBridge19
theorem q11EdgeS004G005082F01LogP3_exact : (q11EdgeS004G005082F01LogY ^ 2) ^ (3 : Nat) = q11EdgeS004G005082F01LogP3 := by
  have hBridge1 : q11EdgeS004G005082F01LogP3 = N3.frac (1034722870524838724926784863057289445742282021348315663277640625) (19308130626807715193503583945630023315047938069988827892123071996382129) := rfl
  have hBridge2 : q11EdgeS004G005082F01LogP2 = N3.frac (1023016642614814076907588382534374547950625) (71971433388509698614523170035273892148732136481) := rfl
  have hBridge3 : q11EdgeS004G005082F01LogY = N3.frac (-31803189335) (517952624553) := rfl
  have hInt4 : (517952624553 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (517952624553 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (268274921281340978449809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-31803189335 : Int) * (-31803189335 : Int) * (268274921281340978449809 : Int) = (1011442851877857742225 : Int) * 517952624553 * 517952624553 := rfl
  have hBridge8 : (q11EdgeS004G005082F01LogY * q11EdgeS004G005082F01LogY) = N3.frac (1011442851877857742225) (268274921281340978449809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G005082F01LogY ^ 2) = (q11EdgeS004G005082F01LogY * q11EdgeS004G005082F01LogY) := pow_two q11EdgeS004G005082F01LogY
  have hBridge10 : (q11EdgeS004G005082F01LogY ^ 2) = N3.frac (1011442851877857742225) (268274921281340978449809) := hBridge9.trans hBridge8
  have hInt11 : (71971433388509698614523170035273892148732136481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (268274921281340978449809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (19308130626807715193503583945630023315047938069988827892123071996382129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1023016642614814076907588382534374547950625 : Int) * (1011442851877857742225 : Int) * (19308130626807715193503583945630023315047938069988827892123071996382129 : Int) = (1034722870524838724926784863057289445742282021348315663277640625 : Int) * 71971433388509698614523170035273892148732136481 * 268274921281340978449809 := rfl
  have hBridge15 : (q11EdgeS004G005082F01LogP2 * (q11EdgeS004G005082F01LogY ^ 2)) = N3.frac (1034722870524838724926784863057289445742282021348315663277640625) (19308130626807715193503583945630023315047938069988827892123071996382129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (19308130626807715193503583945630023315047938069988827892123071996382129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (19308130626807715193503583945630023315047938069988827892123071996382129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1034722870524838724926784863057289445742282021348315663277640625 : Int) * 19308130626807715193503583945630023315047938069988827892123071996382129 = (1034722870524838724926784863057289445742282021348315663277640625 : Int) * 19308130626807715193503583945630023315047938069988827892123071996382129 := rfl
  have hBridge19 : (q11EdgeS004G005082F01LogP2 * (q11EdgeS004G005082F01LogY ^ 2)) = q11EdgeS004G005082F01LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G005082F01LogY ^ 2) 2 q11EdgeS004G005082F01LogP2 q11EdgeS004G005082F01LogP3 q11EdgeS004G005082F01LogP2_exact hBridge19
theorem q11EdgeS004G005082F01LogP4_exact : (q11EdgeS004G005082F01LogY ^ 2) ^ (4 : Nat) = q11EdgeS004G005082F01LogP4 := by
  have hBridge1 : q11EdgeS004G005082F01LogP4 = N3.frac (1046563051066886229202657972000784601645561462586224592993534476774934817387437890625) (5179887223996688638310480235830271917315946873557429444454400925673916200441356526202811063361) := rfl
  have hBridge2 : q11EdgeS004G005082F01LogP3 = N3.frac (1034722870524838724926784863057289445742282021348315663277640625) (19308130626807715193503583945630023315047938069988827892123071996382129) := rfl
  have hBridge3 : q11EdgeS004G005082F01LogY = N3.frac (-31803189335) (517952624553) := rfl
  have hInt4 : (517952624553 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (517952624553 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (268274921281340978449809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-31803189335 : Int) * (-31803189335 : Int) * (268274921281340978449809 : Int) = (1011442851877857742225 : Int) * 517952624553 * 517952624553 := rfl
  have hBridge8 : (q11EdgeS004G005082F01LogY * q11EdgeS004G005082F01LogY) = N3.frac (1011442851877857742225) (268274921281340978449809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G005082F01LogY ^ 2) = (q11EdgeS004G005082F01LogY * q11EdgeS004G005082F01LogY) := pow_two q11EdgeS004G005082F01LogY
  have hBridge10 : (q11EdgeS004G005082F01LogY ^ 2) = N3.frac (1011442851877857742225) (268274921281340978449809) := hBridge9.trans hBridge8
  have hInt11 : (19308130626807715193503583945630023315047938069988827892123071996382129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (268274921281340978449809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5179887223996688638310480235830271917315946873557429444454400925673916200441356526202811063361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1034722870524838724926784863057289445742282021348315663277640625 : Int) * (1011442851877857742225 : Int) * (5179887223996688638310480235830271917315946873557429444454400925673916200441356526202811063361 : Int) = (1046563051066886229202657972000784601645561462586224592993534476774934817387437890625 : Int) * 19308130626807715193503583945630023315047938069988827892123071996382129 * 268274921281340978449809 := rfl
  have hBridge15 : (q11EdgeS004G005082F01LogP3 * (q11EdgeS004G005082F01LogY ^ 2)) = N3.frac (1046563051066886229202657972000784601645561462586224592993534476774934817387437890625) (5179887223996688638310480235830271917315946873557429444454400925673916200441356526202811063361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5179887223996688638310480235830271917315946873557429444454400925673916200441356526202811063361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5179887223996688638310480235830271917315946873557429444454400925673916200441356526202811063361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1046563051066886229202657972000784601645561462586224592993534476774934817387437890625 : Int) * 5179887223996688638310480235830271917315946873557429444454400925673916200441356526202811063361 = (1046563051066886229202657972000784601645561462586224592993534476774934817387437890625 : Int) * 5179887223996688638310480235830271917315946873557429444454400925673916200441356526202811063361 := rfl
  have hBridge19 : (q11EdgeS004G005082F01LogP3 * (q11EdgeS004G005082F01LogY ^ 2)) = q11EdgeS004G005082F01LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G005082F01LogY ^ 2) 3 q11EdgeS004G005082F01LogP3 q11EdgeS004G005082F01LogP4 q11EdgeS004G005082F01LogP3_exact hBridge19
theorem q11EdgeS004G005082F01LogP5_exact : (q11EdgeS004G005082F01LogY ^ 2) ^ (5 : Nat) = q11EdgeS004G005082F01LogP5 := by
  have hBridge1 : q11EdgeS004G005082F01LogP5 = N3.frac (1058538717041083476463059958607140940994792013543059440902107066348107086841855529942455071616478994140625) (1389633837263935488563235001341912864934412327165998782432736582754288354247819606098567416934005898090963948657348049) := rfl
  have hBridge2 : q11EdgeS004G005082F01LogP4 = N3.frac (1046563051066886229202657972000784601645561462586224592993534476774934817387437890625) (5179887223996688638310480235830271917315946873557429444454400925673916200441356526202811063361) := rfl
  have hBridge3 : q11EdgeS004G005082F01LogY = N3.frac (-31803189335) (517952624553) := rfl
  have hInt4 : (517952624553 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (517952624553 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (268274921281340978449809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-31803189335 : Int) * (-31803189335 : Int) * (268274921281340978449809 : Int) = (1011442851877857742225 : Int) * 517952624553 * 517952624553 := rfl
  have hBridge8 : (q11EdgeS004G005082F01LogY * q11EdgeS004G005082F01LogY) = N3.frac (1011442851877857742225) (268274921281340978449809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G005082F01LogY ^ 2) = (q11EdgeS004G005082F01LogY * q11EdgeS004G005082F01LogY) := pow_two q11EdgeS004G005082F01LogY
  have hBridge10 : (q11EdgeS004G005082F01LogY ^ 2) = N3.frac (1011442851877857742225) (268274921281340978449809) := hBridge9.trans hBridge8
  have hInt11 : (5179887223996688638310480235830271917315946873557429444454400925673916200441356526202811063361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (268274921281340978449809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1389633837263935488563235001341912864934412327165998782432736582754288354247819606098567416934005898090963948657348049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1046563051066886229202657972000784601645561462586224592993534476774934817387437890625 : Int) * (1011442851877857742225 : Int) * (1389633837263935488563235001341912864934412327165998782432736582754288354247819606098567416934005898090963948657348049 : Int) = (1058538717041083476463059958607140940994792013543059440902107066348107086841855529942455071616478994140625 : Int) * 5179887223996688638310480235830271917315946873557429444454400925673916200441356526202811063361 * 268274921281340978449809 := rfl
  have hBridge15 : (q11EdgeS004G005082F01LogP4 * (q11EdgeS004G005082F01LogY ^ 2)) = N3.frac (1058538717041083476463059958607140940994792013543059440902107066348107086841855529942455071616478994140625) (1389633837263935488563235001341912864934412327165998782432736582754288354247819606098567416934005898090963948657348049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1389633837263935488563235001341912864934412327165998782432736582754288354247819606098567416934005898090963948657348049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1389633837263935488563235001341912864934412327165998782432736582754288354247819606098567416934005898090963948657348049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1058538717041083476463059958607140940994792013543059440902107066348107086841855529942455071616478994140625 : Int) * 1389633837263935488563235001341912864934412327165998782432736582754288354247819606098567416934005898090963948657348049 = (1058538717041083476463059958607140940994792013543059440902107066348107086841855529942455071616478994140625 : Int) * 1389633837263935488563235001341912864934412327165998782432736582754288354247819606098567416934005898090963948657348049 := rfl
  have hBridge19 : (q11EdgeS004G005082F01LogP4 * (q11EdgeS004G005082F01LogY ^ 2)) = q11EdgeS004G005082F01LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G005082F01LogY ^ 2) 4 q11EdgeS004G005082F01LogP4 q11EdgeS004G005082F01LogP5 q11EdgeS004G005082F01LogP4_exact hBridge19
theorem q11EdgeS004G005082F01LogP6_exact : (q11EdgeS004G005082F01LogY ^ 2) ^ (6 : Nat) = q11EdgeS004G005082F01LogP6 := by
  have hBridge1 : q11EdgeS004G005082F01LogP6 = N3.frac (1070651418787162163762222433933164366196261912554072714660864966703670116878198506492625924720095185757948975822303066650390625) (372803908301870092806196534676578476125668387781918431086659734818862746382810048078560004674347705202624896210246493207377618773664990572641) := rfl
  have hBridge2 : q11EdgeS004G005082F01LogP5 = N3.frac (1058538717041083476463059958607140940994792013543059440902107066348107086841855529942455071616478994140625) (1389633837263935488563235001341912864934412327165998782432736582754288354247819606098567416934005898090963948657348049) := rfl
  have hBridge3 : q11EdgeS004G005082F01LogY = N3.frac (-31803189335) (517952624553) := rfl
  have hInt4 : (517952624553 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (517952624553 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (268274921281340978449809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-31803189335 : Int) * (-31803189335 : Int) * (268274921281340978449809 : Int) = (1011442851877857742225 : Int) * 517952624553 * 517952624553 := rfl
  have hBridge8 : (q11EdgeS004G005082F01LogY * q11EdgeS004G005082F01LogY) = N3.frac (1011442851877857742225) (268274921281340978449809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G005082F01LogY ^ 2) = (q11EdgeS004G005082F01LogY * q11EdgeS004G005082F01LogY) := pow_two q11EdgeS004G005082F01LogY
  have hBridge10 : (q11EdgeS004G005082F01LogY ^ 2) = N3.frac (1011442851877857742225) (268274921281340978449809) := hBridge9.trans hBridge8
  have hInt11 : (1389633837263935488563235001341912864934412327165998782432736582754288354247819606098567416934005898090963948657348049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (268274921281340978449809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (372803908301870092806196534676578476125668387781918431086659734818862746382810048078560004674347705202624896210246493207377618773664990572641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1058538717041083476463059958607140940994792013543059440902107066348107086841855529942455071616478994140625 : Int) * (1011442851877857742225 : Int) * (372803908301870092806196534676578476125668387781918431086659734818862746382810048078560004674347705202624896210246493207377618773664990572641 : Int) = (1070651418787162163762222433933164366196261912554072714660864966703670116878198506492625924720095185757948975822303066650390625 : Int) * 1389633837263935488563235001341912864934412327165998782432736582754288354247819606098567416934005898090963948657348049 * 268274921281340978449809 := rfl
  have hBridge15 : (q11EdgeS004G005082F01LogP5 * (q11EdgeS004G005082F01LogY ^ 2)) = N3.frac (1070651418787162163762222433933164366196261912554072714660864966703670116878198506492625924720095185757948975822303066650390625) (372803908301870092806196534676578476125668387781918431086659734818862746382810048078560004674347705202624896210246493207377618773664990572641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (372803908301870092806196534676578476125668387781918431086659734818862746382810048078560004674347705202624896210246493207377618773664990572641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (372803908301870092806196534676578476125668387781918431086659734818862746382810048078560004674347705202624896210246493207377618773664990572641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1070651418787162163762222433933164366196261912554072714660864966703670116878198506492625924720095185757948975822303066650390625 : Int) * 372803908301870092806196534676578476125668387781918431086659734818862746382810048078560004674347705202624896210246493207377618773664990572641 = (1070651418787162163762222433933164366196261912554072714660864966703670116878198506492625924720095185757948975822303066650390625 : Int) * 372803908301870092806196534676578476125668387781918431086659734818862746382810048078560004674347705202624896210246493207377618773664990572641 := rfl
  have hBridge19 : (q11EdgeS004G005082F01LogP5 * (q11EdgeS004G005082F01LogY ^ 2)) = q11EdgeS004G005082F01LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G005082F01LogY ^ 2) 5 q11EdgeS004G005082F01LogP5 q11EdgeS004G005082F01LogP6 q11EdgeS004G005082F01LogP5_exact hBridge19
def q11EdgeS004G005082F01LogPositive : QI := ⟨((728324906317 : Rat) / 274877906944), ((1456649812635 : Rat) / 549755813888)⟩
theorem q11EdgeS004G005082F01LogPositive_exact : logPos q11EdgeS004G005082F01LogArgument q11EdgeS004G005082F01LogK = q11EdgeS004G005082F01LogPositive := by
  refine q11LogPos082_exact q11EdgeS004G005082F01LogArgument q11EdgeS004G005082F01LogK q11EdgeS004G005082F01LogDown q11EdgeS004G005082F01LogUp q11EdgeS004G005082F01LogY q11EdgeS004G005082F01LogH0 q11EdgeS004G005082F01LogP6 q11EdgeS004G005082F01LogPositive
    q11EdgeS004G005082F01LogDown_exact q11EdgeS004G005082F01LogUp_exact q11EdgeS004G005082F01LogY_exact q11EdgeS004G005082F01LogH0_exact q11EdgeS004G005082F01LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G005082F01LogDown = N3.frac (243074717609) (274877906944) := rfl
  have hBridge5 : q11EdgeS004G005082F01LogUp = N3.frac (972298870437) (1099511627776) := rfl
  have hBridge6 : q11EdgeS004G005082F01LogY = N3.frac (-31803189335) (517952624553) := rfl
  have hBridge7 : q11EdgeS004G005082F01LogH0 = N3.frac (15305226035847857334493085878986594758628344287635643482371020216378443957395480191142719366327580945143741386511623364) (15285972209903290374195585014761041514278535598825986606760102410297171896726015667084241586274064879000603435230828539) := rfl
  have hBridge8 : q11EdgeS004G005082F01LogP6 = N3.frac (1070651418787162163762222433933164366196261912554072714660864966703670116878198506492625924720095185757948975822303066650390625) (372803908301870092806196534676578476125668387781918431086659734818862746382810048078560004674347705202624896210246493207377618773664990572641) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt11 : (0 : Int) * 274877906944 < (243074717609 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 243074717608 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS004G005082F01LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (517952624553 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 517952624552 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-31803189335 : Int) * 1 < (0 : Int) * 517952624553 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 31803189334 rfl
  have hBridge16 : q11EdgeS004G005082F01LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS004G005082F01LogY) = N3.frac (31803189335) (517952624553) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-31803189335) (517952624553))
  have hInt18 : (517952624553 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (15285972209903290374195585014761041514278535598825986606760102410297171896726015667084241586274064879000603435230828539 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (7917409424963630667625064724540718698456356937685361268511021775460481436582632882720880022558159884434162924948555387151784518067 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-31803189335 : Int) * (15305226035847857334493085878986594758628344287635643482371020216378443957395480191142719366327580945143741386511623364 : Int) * (7917409424963630667625064724540718698456356937685361268511021775460481436582632882720880022558159884434162924948555387151784518067 : Int) = (-486755001433040904062952036457825571035575858277242069164404290658596321189735129992153894014087280430944656105504573023501622940 : Int) * 517952624553 * 15285972209903290374195585014761041514278535598825986606760102410297171896726015667084241586274064879000603435230828539 := rfl
  have hBridge22 : (q11EdgeS004G005082F01LogY * q11EdgeS004G005082F01LogH0) = N3.frac (-486755001433040904062952036457825571035575858277242069164404290658596321189735129992153894014087280430944656105504573023501622940) (7917409424963630667625064724540718698456356937685361268511021775460481436582632882720880022558159884434162924948555387151784518067) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (7917409424963630667625064724540718698456356937685361268511021775460481436582632882720880022558159884434162924948555387151784518067 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (7917409424963630667625064724540718698456356937685361268511021775460481436582632882720880022558159884434162924948555387151784518067 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-486755001433040904062952036457825571035575858277242069164404290658596321189735129992153894014087280430944656105504573023501622940 : Int) * (7917409424963630667625064724540718698456356937685361268511021775460481436582632882720880022558159884434162924948555387151784518067 : Int) = (-973510002866081808125904072915651142071151716554484138328808581317192642379470259984307788028174560861889312211009146047003245880 : Int) * 1 * 7917409424963630667625064724540718698456356937685361268511021775460481436582632882720880022558159884434162924948555387151784518067 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS004G005082F01LogY * q11EdgeS004G005082F01LogH0)) = N3.frac (-973510002866081808125904072915651142071151716554484138328808581317192642379470259984307788028174560861889312211009146047003245880) (7917409424963630667625064724540718698456356937685361268511021775460481436582632882720880022558159884434162924948555387151784518067) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (517952624553 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (372803908301870092806196534676578476125668387781918431086659734818862746382810048078560004674347705202624896210246493207377618773664990572641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (193094762748569559967027179917267496727359192502988809578699473435496957539654071645550269149974341982992297656876394447825724546371267145871408346654473 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (31803189335 : Int) * (1070651418787162163762222433933164366196261912554072714660864966703670116878198506492625924720095185757948975822303066650390625 : Int) * (193094762748569559967027179917267496727359192502988809578699473435496957539654071645550269149974341982992297656876394447825724546371267145871408346654473 : Int) = (34050129783474494361478235986760955073814991374206387969716918850945291566458926235699209065202644071882046759346041744433497298583984375 : Int) * 517952624553 * 372803908301870092806196534676578476125668387781918431086659734818862746382810048078560004674347705202624896210246493207377618773664990572641 := rfl
  have hBridge32 : ((-q11EdgeS004G005082F01LogY) * q11EdgeS004G005082F01LogP6) = N3.frac (34050129783474494361478235986760955073814991374206387969716918850945291566458926235699209065202644071882046759346041744433497298583984375) (193094762748569559967027179917267496727359192502988809578699473435496957539654071645550269149974341982992297656876394447825724546371267145871408346654473) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (517952624553 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (517952624553 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (268274921281340978449809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-31803189335 : Int) * (-31803189335 : Int) * (268274921281340978449809 : Int) = (1011442851877857742225 : Int) * 517952624553 * 517952624553 := rfl
  have hBridge37 : (q11EdgeS004G005082F01LogY * q11EdgeS004G005082F01LogY) = N3.frac (1011442851877857742225) (268274921281340978449809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS004G005082F01LogY ^ 2) = (q11EdgeS004G005082F01LogY * q11EdgeS004G005082F01LogY) := pow_two q11EdgeS004G005082F01LogY
  have hBridge39 : (q11EdgeS004G005082F01LogY ^ 2) = N3.frac (1011442851877857742225) (268274921281340978449809) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (268274921281340978449809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (268274921281340978449809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 268274921281340978449809 - (1011442851877857742225 : Int) * 1) * (268274921281340978449809 : Int) = (267263478429463120707584 : Int) * 1 * 268274921281340978449809 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS004G005082F01LogY ^ 2)) = N3.frac (267263478429463120707584) (268274921281340978449809) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (193094762748569559967027179917267496727359192502988809578699473435496957539654071645550269149974341982992297656876394447825724546371267145871408346654473 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (268274921281340978449809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (192366762096908665027405067441388487372099145791458641466299205194578468562801047732494313681854654301329212786375630168183419940995651344105316861083648 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (267263478429463120707584 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (34050129783474494361478235986760955073814991374206387969716918850945291566458926235699209065202644071882046759346041744433497298583984375 : Int) * 268274921281340978449809 * (192366762096908665027405067441388487372099145791458641466299205194578468562801047732494313681854654301329212786375630168183419940995651344105316861083648 : Int) = (34050129783474494361478235986760955073814991374206387969716918850945291566458926235699209065202644071882046759346041744433497298583984375 : Int) * 193094762748569559967027179917267496727359192502988809578699473435496957539654071645550269149974341982992297656876394447825724546371267145871408346654473 * (267263478429463120707584 : Int) := rfl
  have hBridge50 : (((-q11EdgeS004G005082F01LogY) * q11EdgeS004G005082F01LogP6) / ((1 : Rat) - (q11EdgeS004G005082F01LogY ^ 2))) = N3.frac (34050129783474494361478235986760955073814991374206387969716918850945291566458926235699209065202644071882046759346041744433497298583984375) (192366762096908665027405067441388487372099145791458641466299205194578468562801047732494313681854654301329212786375630168183419940995651344105316861083648) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (192366762096908665027405067441388487372099145791458641466299205194578468562801047732494313681854654301329212786375630168183419940995651344105316861083648 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (96183381048454332513702533720694243686049572895729320733149602597289234281400523866247156840927327150664606393187815084091709970497825672052658430541824 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (34050129783474494361478235986760955073814991374206387969716918850945291566458926235699209065202644071882046759346041744433497298583984375 : Int) * (96183381048454332513702533720694243686049572895729320733149602597289234281400523866247156840927327150664606393187815084091709970497825672052658430541824 : Int) = (34050129783474494361478235986760955073814991374206387969716918850945291566458926235699209065202644071882046759346041744433497298583984375 : Int) * 1 * 192366762096908665027405067441388487372099145791458641466299205194578468562801047732494313681854654301329212786375630168183419940995651344105316861083648 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS004G005082F01LogY) * q11EdgeS004G005082F01LogP6) / ((1 : Rat) - (q11EdgeS004G005082F01LogY ^ 2)))) = N3.frac (34050129783474494361478235986760955073814991374206387969716918850945291566458926235699209065202644071882046759346041744433497298583984375) (96183381048454332513702533720694243686049572895729320733149602597289234281400523866247156840927327150664606393187815084091709970497825672052658430541824) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hBridge61 : (q11EdgeS004G005082F01LogK : Rat) = (4 : Rat) := by simp only [q11EdgeS004G005082F01LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS004G005082F01LogK : Rat) = N3.frac (4) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (4 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS004G005082F01LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((972298870437 : Int) * 274877906944 - (243074717609 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge71 : (q11EdgeS004G005082F01LogUp - q11EdgeS004G005082F01LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (972298870436 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (243074717609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 274877906944 * (972298870436 : Int) = (1 : Int) * 1099511627776 * (243074717609 : Int) := rfl
  have hBridge77 : ((q11EdgeS004G005082F01LogUp - q11EdgeS004G005082F01LogDown) / q11EdgeS004G005082F01LogDown) = N3.frac (1) (972298870436) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (7917409424963630667625064724540718698456356937685361268511021775460481436582632882720880022558159884434162924948555387151784518067 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (96183381048454332513702533720694243686049572895729320733149602597289234281400523866247156840927327150664606393187815084091709970497825672052658430541824 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (1058017191532997657650727870927636680546545301853022528064645628570181577095405762528718725250200598657310670325065965925008809675476082392579242735960064 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-973510002866081808125904072915651142071151716554484138328808581317192642379470259984307788028174560861889312211009146047003245880 : Int) * 96183381048454332513702533720694243686049572895729320733149602597289234281400523866247156840927327150664606393187815084091709970497825672052658430541824 - (34050129783474494361478235986760955073814991374206387969716918850945291566458926235699209065202644071882046759346041744433497298583984375 : Int) * 7917409424963630667625064724540718698456356937685361268511021775460481436582632882720880022558159884434162924948555387151784518067) * (1058017191532997657650727870927636680546545301853022528064645628570181577095405762528718725250200598657310670325065965925008809675476082392579242735960064 : Int) = (-130091834825933192623014779110832111740911291904210703565759472911651942160534545658730373706390469318642793193608248628526958942746362199607629590205085 : Int) * 7917409424963630667625064724540718698456356937685361268511021775460481436582632882720880022558159884434162924948555387151784518067 * 96183381048454332513702533720694243686049572895729320733149602597289234281400523866247156840927327150664606393187815084091709970497825672052658430541824 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS004G005082F01LogY * q11EdgeS004G005082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS004G005082F01LogY) * q11EdgeS004G005082F01LogP6) / ((1 : Rat) - (q11EdgeS004G005082F01LogY ^ 2))))) = N3.frac (-130091834825933192623014779110832111740911291904210703565759472911651942160534545658730373706390469318642793193608248628526958942746362199607629590205085) (1058017191532997657650727870927636680546545301853022528064645628570181577095405762528718725250200598657310670325065965925008809675476082392579242735960064) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (4 : Int) * (693147180559945309417 : Int) * (250000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS004G005082F01LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (1058017191532997657650727870927636680546545301853022528064645628570181577095405762528718725250200598657310670325065965925008809675476082392579242735960064 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (504501910940646008324970183814829197190544749189864410431216062817660130069449311508521425843334483460097632563145621263985066259134331890382405632000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-130091834825933192623014779110832111740911291904210703565759472911651942160534545658730373706390469318642793193608248628526958942746362199607629590205085 : Int) * 250000000000000000000 + (693147180559945309417 : Int) * 1058017191532997657650727870927636680546545301853022528064645628570181577095405762528718725250200598657310670325065965925008809675476082392579242735960064) * (504501910940646008324970183814829197190544749189864410431216062817660130069449311508521425843334483460097632563145621263985066259134331890382405632000000000000000000000 : Int) = (1336743687798625314470107040180130722526573317815423503169133128831225146064159845970932922023929506345274666171671969379480267385180297222418529402753260503193335855551 : Int) * 1058017191532997657650727870927636680546545301853022528064645628570181577095405762528718725250200598657310670325065965925008809675476082392579242735960064 * 250000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS004G005082F01LogY * q11EdgeS004G005082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS004G005082F01LogY) * q11EdgeS004G005082F01LogP6) / ((1 : Rat) - (q11EdgeS004G005082F01LogY ^ 2))))) + ((q11EdgeS004G005082F01LogK : Rat) * L2.lo)) = N3.frac (1336743687798625314470107040180130722526573317815423503169133128831225146064159845970932922023929506345274666171671969379480267385180297222418529402753260503193335855551) (504501910940646008324970183814829197190544749189864410431216062817660130069449311508521425843334483460097632563145621263985066259134331890382405632000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (7917409424963630667625064724540718698456356937685361268511021775460481436582632882720880022558159884434162924948555387151784518067 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (96183381048454332513702533720694243686049572895729320733149602597289234281400523866247156840927327150664606393187815084091709970497825672052658430541824 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (352672397177665885883575956975878893515515100617674176021548542856727192365135254176239575083400199552436890108355321975002936558492027464193080911986688 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-973510002866081808125904072915651142071151716554484138328808581317192642379470259984307788028174560861889312211009146047003245880 : Int) * 96183381048454332513702533720694243686049572895729320733149602597289234281400523866247156840927327150664606393187815084091709970497825672052658430541824 + (34050129783474494361478235986760955073814991374206387969716918850945291566458926235699209065202644071882046759346041744433497298583984375 : Int) * 7917409424963630667625064724540718698456356937685361268511021775460481436582632882720880022558159884434162924948555387151784518067) * (352672397177665885883575956975878893515515100617674176021548542856727192365135254176239575083400199552436890108355321975002936558492027464193080911986688 : Int) = (-43363944941977481173386514223985386406573194387733026545316413457038869462773274954105303870004427978681119578479555741166084443275994887555686914182945 : Int) * 7917409424963630667625064724540718698456356937685361268511021775460481436582632882720880022558159884434162924948555387151784518067 * 96183381048454332513702533720694243686049572895729320733149602597289234281400523866247156840927327150664606393187815084091709970497825672052658430541824 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS004G005082F01LogY * q11EdgeS004G005082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS004G005082F01LogY) * q11EdgeS004G005082F01LogP6) / ((1 : Rat) - (q11EdgeS004G005082F01LogY ^ 2))))) = N3.frac (-43363944941977481173386514223985386406573194387733026545316413457038869462773274954105303870004427978681119578479555741166084443275994887555686914182945) (352672397177665885883575956975878893515515100617674176021548542856727192365135254176239575083400199552436890108355321975002936558492027464193080911986688) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (352672397177665885883575956975878893515515100617674176021548542856727192365135254176239575083400199552436890108355321975002936558492027464193080911986688 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (972298870436 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (352672397177665885883575956975878893515515100617674176021548542856727192365135254176239575083400199552436890108355321975002936558492027464193080911986688 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-43363944941977481173386514223985386406573194387733026545316413457038869462773274954105303870004427978681119578479555741166084443275994887555686914182945 : Int) * 972298870436 + (1 : Int) * 352672397177665885883575956975878893515515100617674176021548542856727192365135254176239575083400199552436890108355321975002936558492027464193080911986688) * (352672397177665885883575956975878893515515100617674176021548542856727192365135254176239575083400199552436890108355321975002936558492027464193080911986688 : Int) = (-43363944941614761018194397320445415217434147609810831998856025866786070389267710974259570470187250557953364496222661136069660465993205201228893462056737 : Int) * 352672397177665885883575956975878893515515100617674176021548542856727192365135254176239575083400199552436890108355321975002936558492027464193080911986688 * 972298870436 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS004G005082F01LogY * q11EdgeS004G005082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS004G005082F01LogY) * q11EdgeS004G005082F01LogP6) / ((1 : Rat) - (q11EdgeS004G005082F01LogY ^ 2))))) + ((q11EdgeS004G005082F01LogUp - q11EdgeS004G005082F01LogDown) / q11EdgeS004G005082F01LogDown)) = N3.frac (-43363944941614761018194397320445415217434147609810831998856025866786070389267710974259570470187250557953364496222661136069660465993205201228893462056737) (352672397177665885883575956975878893515515100617674176021548542856727192365135254176239575083400199552436890108355321975002936558492027464193080911986688) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (125000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (4 : Int) * (693147180559945309418 : Int) * (125000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS004G005082F01LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (125000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (352672397177665885883575956975878893515515100617674176021548542856727192365135254176239575083400199552436890108355321975002936558492027464193080911986688 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (125000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (168167303646882002774990061271609732396848249729954803477072020939220043356483103836173808614444827820032544187715207087995022086378110630127468544000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-43363944941614761018194397320445415217434147609810831998856025866786070389267710974259570470187250557953364496222661136069660465993205201228893462056737 : Int) * 125000000000000000000 + (346573590279972654709 : Int) * 352672397177665885883575956975878893515515100617674176021548542856727192365135254176239575083400199552436890108355321975002936558492027464193080911986688) * (168167303646882002774990061271609732396848249729954803477072020939220043356483103836173808614444827820032544187715207087995022086378110630127468544000000000000000000000 : Int) = (445581229266381515672092052371258634206018455372133220801278981512922811289427271612146108610238735323890532067170982606103105852354787371986778293733530696290847086443 : Int) * 352672397177665885883575956975878893515515100617674176021548542856727192365135254176239575083400199552436890108355321975002936558492027464193080911986688 * 125000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS004G005082F01LogY * q11EdgeS004G005082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS004G005082F01LogY) * q11EdgeS004G005082F01LogP6) / ((1 : Rat) - (q11EdgeS004G005082F01LogY ^ 2))))) + ((q11EdgeS004G005082F01LogUp - q11EdgeS004G005082F01LogDown) / q11EdgeS004G005082F01LogDown)) + ((q11EdgeS004G005082F01LogK : Rat) * L2.hi)) = N3.frac (445581229266381515672092052371258634206018455372133220801278981512922811289427271612146108610238735323890532067170982606103105852354787371986778293733530696290847086443) (168167303646882002774990061271609732396848249729954803477072020939220043356483103836173808614444827820032544187715207087995022086378110630127468544000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (504501910940646008324970183814829197190544749189864410431216062817660130069449311508521425843334483460097632563145621263985066259134331890382405632000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (2913299625268 : Int) * 504501910940646008324970183814829197190544749189864410431216062817660130069449311508521425843334483460097632563145621263985066259134331890382405632000000000000000000000 ≤ (1336743687798625314470107040180130722526573317815423503169133128831225146064159845970932922023929506345274666171671969379480267385180297222418529402753260503193335855551 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 385744165171633766397988101020323879028242795310355023836671581436933944461822577703410405684291911323956536261231408467112099940284402239381842581473552572345615384576 rfl
  have hInt115 : (1336743687798625314470107040180130722526573317815423503169133128831225146064159845970932922023929506345274666171671969379480267385180297222418529402753260503193335855551 : Int) * 1099511627776 < ((2913299625268 : Int)+1) * 504501910940646008324970183814829197190544749189864410431216062817660130069449311508521425843334483460097632563145621263985066259134331890382405632000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 118757745769012241926982082794505318162301953879509386594544481380726185607626733805111020159042572136141096301914212796872966318849929651000563050526447427654384615423 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS004G005082F01LogY * q11EdgeS004G005082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS004G005082F01LogY) * q11EdgeS004G005082F01LogP6) / ((1 : Rat) - (q11EdgeS004G005082F01LogY ^ 2))))) + ((q11EdgeS004G005082F01LogK : Rat) * L2.lo))) = N3.frac (2913299625268) 1099511627776 := root129_rdn_cert (2913299625268 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (168167303646882002774990061271609732396848249729954803477072020939220043356483103836173808614444827820032544187715207087995022086378110630127468544000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((2913299625270 : Int)-1) * 168167303646882002774990061271609732396848249729954803477072020939220043356483103836173808614444827820032544187715207087995022086378110630127468544000000000000000000000 < (445581229266381515672092052371258634206018455372133220801278981512922811289427271612146108610238735323890532067170982606103105852354787371986778293733530696290847086443 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 150714825421223530255238553602530067175550018679419150414897684704089481382070607573040027362472340954496453801177995029115937844972253954193157934411965544849911840767 rfl
  have hInt119 : (445581229266381515672092052371258634206018455372133220801278981512922811289427271612146108610238735323890532067170982606103105852354787371986778293733530696290847086443 : Int) * 1099511627776 ≤ (2913299625270 : Int) * 168167303646882002774990061271609732396848249729954803477072020939220043356483103836173808614444827820032544187715207087995022086378110630127468544000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 17452478225658472519751507669079665221298231050535653062174336235130561974412496263133781251972486865536090386537212058879084241405856675934310609588034455150088159232 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS004G005082F01LogY * q11EdgeS004G005082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS004G005082F01LogY) * q11EdgeS004G005082F01LogP6) / ((1 : Rat) - (q11EdgeS004G005082F01LogY ^ 2))))) + ((q11EdgeS004G005082F01LogUp - q11EdgeS004G005082F01LogDown) / q11EdgeS004G005082F01LogDown)) + ((q11EdgeS004G005082F01LogK : Rat) * L2.hi))) = N3.frac (2913299625270) 1099511627776 := root129_rup_cert (2913299625270 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS004G005082F01LogPositive.lo = N3.frac (728324906317) (274877906944) := rfl
  have hBridge122 : q11EdgeS004G005082F01LogPositive.hi = N3.frac (1456649812635) (549755813888) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (2913299625268 : Int) * 274877906944 = (728324906317 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS004G005082F01LogY * q11EdgeS004G005082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS004G005082F01LogY) * q11EdgeS004G005082F01LogP6) / ((1 : Rat) - (q11EdgeS004G005082F01LogY ^ 2))))) + ((q11EdgeS004G005082F01LogK : Rat) * L2.lo))) = q11EdgeS004G005082F01LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (2913299625270 : Int) * 549755813888 = (1456649812635 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS004G005082F01LogY * q11EdgeS004G005082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS004G005082F01LogY) * q11EdgeS004G005082F01LogP6) / ((1 : Rat) - (q11EdgeS004G005082F01LogY ^ 2))))) + ((q11EdgeS004G005082F01LogUp - q11EdgeS004G005082F01LogDown) / q11EdgeS004G005082F01LogDown)) + ((q11EdgeS004G005082F01LogK : Rat) * L2.hi))) = q11EdgeS004G005082F01LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS004G005082F01LogValue : QI := ⟨((728324906317 : Rat) / 274877906944), ((1456649812635 : Rat) / 549755813888)⟩
theorem q11EdgeS004G005082F01LogValue_exact : logI q11EdgeS004G005082F01LogArgument = q11EdgeS004G005082F01LogValue := by
  refine q11LogI082_exact q11EdgeS004G005082F01LogArgument q11EdgeS004G005082F01LogK q11EdgeS004G005082F01LogPositive q11EdgeS004G005082F01LogValue q11EdgeS004G005082F01LogK_exact q11EdgeS004G005082F01LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G005082F01LogArgument = N3.frac (662795306400463984222439162758759978412681) (46844594829631244658081196313592025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (46844594829631244658081196313592025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 46844594829631244658081196313592024999999 rfl
  have hInt7 : (0 : Int) * 46844594829631244658081196313592025000000 < (662795306400463984222439162758759978412681 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 662795306400463984222439162758759978412680 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS004G005082F01LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G005082F01LogPositive.lo = N3.frac (728324906317) (274877906944) := rfl
  have hBridge10 : q11EdgeS004G005082F01LogPositive.hi = N3.frac (1456649812635) (549755813888) := rfl
  have hBridge11 : q11EdgeS004G005082F01LogValue.lo = N3.frac (728324906317) (274877906944) := rfl
  have hBridge12 : q11EdgeS004G005082F01LogValue.hi = N3.frac (1456649812635) (549755813888) := rfl
  have hInt13 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (728324906317 : Int) * 274877906944 = (728324906317 : Int) * 274877906944 := rfl
  have hBridge16 : q11EdgeS004G005082F01LogPositive.lo = q11EdgeS004G005082F01LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1456649812635 : Int) * 549755813888 = (1456649812635 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS004G005082F01LogPositive.hi = q11EdgeS004G005082F01LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS004G005082F01AtanMagnitude : Rat := ((803465477236219995709 : Rat) / 131295595090000000000)
def q11EdgeS004G005082F01AtanReduced : Rat := ((131295595090000000000 : Rat) / 803465477236219995709)
def q11EdgeS004G005082F01AtanRatio : Rat := ((-278283096876219995709 : Rat) / 3345157504034879982836)
def q11EdgeS004G005082F01AtanDown : Rat := ((-91468189603 : Rat) / 1099511627776)
def q11EdgeS004G005082F01AtanUp : Rat := ((-45734094801 : Rat) / 549755813888)
def q11EdgeS004G005082F01AtanIndex : Nat := 1
theorem q11EdgeS004G005082F01AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS004G005082F01AtanArgument = q11EdgeS004G005082F01AtanMagnitude := by
  have hBridge1 : q11EdgeS004G005082F01AtanArgument = N3.frac (803465477236219995709) (131295595090000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (131295595090000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 131295595089999999999 rfl
  have hInt5 : (0 : Int) * 131295595090000000000 ≤ (803465477236219995709 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 803465477236219995709 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS004G005082F01AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G005082F01AtanMagnitude = N3.frac (803465477236219995709) (131295595090000000000) := rfl
  have hInt8 : (131295595090000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (131295595090000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (803465477236219995709 : Int) * 131295595090000000000 = (803465477236219995709 : Int) * 131295595090000000000 := rfl
  have hBridge11 : q11EdgeS004G005082F01AtanArgument = q11EdgeS004G005082F01AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G005082F01AtanReduced_exact : q11AtanPArg082 q11EdgeS004G005082F01AtanMagnitude = q11EdgeS004G005082F01AtanReduced := by
  have hBridge1 : q11EdgeS004G005082F01AtanMagnitude = N3.frac (803465477236219995709) (131295595090000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (131295595090000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 131295595089999999999 rfl
  have hInt5 : (1 : Int) * 131295595090000000000 < (803465477236219995709 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 672169882146219995708 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS004G005082F01AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (131295595090000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (803465477236219995709 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (803465477236219995709 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 131295595090000000000 * (803465477236219995709 : Int) = (131295595090000000000 : Int) * 1 * (803465477236219995709 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS004G005082F01AtanMagnitude) = N3.frac (131295595090000000000) (803465477236219995709) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS004G005082F01AtanReduced = N3.frac (131295595090000000000) (803465477236219995709) := rfl
  have hInt14 : (803465477236219995709 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (803465477236219995709 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (131295595090000000000 : Int) * 803465477236219995709 = (131295595090000000000 : Int) * 803465477236219995709 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS004G005082F01AtanMagnitude) = q11EdgeS004G005082F01AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS004G005082F01AtanIndex_exact : atIdx q11EdgeS004G005082F01AtanReduced = q11EdgeS004G005082F01AtanIndex := by
  have hBridge1 : q11EdgeS004G005082F01AtanReduced = N3.frac (131295595090000000000) (803465477236219995709) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (803465477236219995709 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 803465477236219995708 rfl
  have hInt12 : (1 : Int) * 803465477236219995709 ≤ (131295595090000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 246899283483780004291 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS004G005082F01AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (803465477236219995709 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 803465477236219995708 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (131295595090000000000 : Int) * 8 < (3 : Int) * 803465477236219995709 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1360031670988659987126 rfl
  have hBridge25 : q11EdgeS004G005082F01AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS004G005082F01AtanIndex]
theorem q11EdgeS004G005082F01AtanRatio_exact : (q11EdgeS004G005082F01AtanReduced - (q11EdgeS004G005082F01AtanIndex : Rat) / 4) / (1 + q11EdgeS004G005082F01AtanReduced * ((q11EdgeS004G005082F01AtanIndex : Rat) / 4)) = q11EdgeS004G005082F01AtanRatio := by
  have hBridge1 : q11EdgeS004G005082F01AtanReduced = N3.frac (131295595090000000000) (803465477236219995709) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS004G005082F01AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS004G005082F01AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS004G005082F01AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS004G005082F01AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (803465477236219995709 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3213861908944879982836 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((131295595090000000000 : Int) * 4 - (1 : Int) * 803465477236219995709) * (3213861908944879982836 : Int) = (-278283096876219995709 : Int) * 803465477236219995709 * 4 := rfl
  have hBridge16 : (q11EdgeS004G005082F01AtanReduced - ((q11EdgeS004G005082F01AtanIndex : Rat) / (4 : Rat))) = N3.frac (-278283096876219995709) (3213861908944879982836) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (803465477236219995709 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (803465477236219995709 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (131295595090000000000 : Int) * (1 : Int) * (803465477236219995709 : Int) = (32823898772500000000 : Int) * 803465477236219995709 * 4 := rfl
  have hBridge22 : (q11EdgeS004G005082F01AtanReduced * ((q11EdgeS004G005082F01AtanIndex : Rat) / (4 : Rat))) = N3.frac (32823898772500000000) (803465477236219995709) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (803465477236219995709 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (803465477236219995709 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 803465477236219995709 + (32823898772500000000 : Int) * 1) * (803465477236219995709 : Int) = (836289376008719995709 : Int) * 1 * 803465477236219995709 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS004G005082F01AtanReduced * ((q11EdgeS004G005082F01AtanIndex : Rat) / (4 : Rat)))) = N3.frac (836289376008719995709) (803465477236219995709) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (3213861908944879982836 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (803465477236219995709 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3345157504034879982836 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (836289376008719995709 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-278283096876219995709 : Int) * 803465477236219995709 * (3345157504034879982836 : Int) = (-278283096876219995709 : Int) * 3213861908944879982836 * (836289376008719995709 : Int) := rfl
  have hBridge33 : ((q11EdgeS004G005082F01AtanReduced - ((q11EdgeS004G005082F01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G005082F01AtanReduced * ((q11EdgeS004G005082F01AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-278283096876219995709) (3345157504034879982836) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS004G005082F01AtanRatio = N3.frac (-278283096876219995709) (3345157504034879982836) := rfl
  have hInt35 : (3345157504034879982836 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (3345157504034879982836 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-278283096876219995709 : Int) * 3345157504034879982836 = (-278283096876219995709 : Int) * 3345157504034879982836 := rfl
  have hBridge38 : ((q11EdgeS004G005082F01AtanReduced - ((q11EdgeS004G005082F01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G005082F01AtanReduced * ((q11EdgeS004G005082F01AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS004G005082F01AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS004G005082F01AtanDown_exact : rdn q11EdgeS004G005082F01AtanRatio = q11EdgeS004G005082F01AtanDown := by
  have hBridge1 : q11EdgeS004G005082F01AtanRatio = N3.frac (-278283096876219995709) (3345157504034879982836) := rfl
  have hInt2 : 0 < (3345157504034879982836 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-91468189603 : Int) * 3345157504034879982836 ≤ (-278283096876219995709 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2041691527510308440924 rfl
  have hInt4 : (-278283096876219995709 : Int) * 1099511627776 < ((-91468189603 : Int)+1) * 3345157504034879982836 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1303465976524571541911 rfl
  have hBridge5 : (rdn q11EdgeS004G005082F01AtanRatio) = N3.frac (-91468189603) 1099511627776 := root129_rdn_cert (-91468189603 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G005082F01AtanDown = N3.frac (-91468189603) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-91468189603 : Int) * 1099511627776 = (-91468189603 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS004G005082F01AtanRatio) = q11EdgeS004G005082F01AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS004G005082F01AtanUp_exact : rup q11EdgeS004G005082F01AtanRatio = q11EdgeS004G005082F01AtanUp := by
  have hBridge1 : q11EdgeS004G005082F01AtanRatio = N3.frac (-278283096876219995709) (3345157504034879982836) := rfl
  have hInt2 : 0 < (3345157504034879982836 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-91468189602 : Int)-1) * 3345157504034879982836 < (-278283096876219995709 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2041691527510308440923 rfl
  have hInt4 : (-278283096876219995709 : Int) * 1099511627776 ≤ (-91468189602 : Int) * 3345157504034879982836 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1303465976524571541912 rfl
  have hBridge5 : (rup q11EdgeS004G005082F01AtanRatio) = N3.frac (-91468189602) 1099511627776 := root129_rup_cert (-91468189602 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G005082F01AtanUp = N3.frac (-45734094801) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-91468189602 : Int) * 549755813888 = (-45734094801 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS004G005082F01AtanRatio) = q11EdgeS004G005082F01AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS004G005082F01AtanH0 : Rat := ((1275277226613679092514439094920554659276351799698943900792648731148107898664384267984932855214746468275636955093215592051339 : Rat) / (495 * 2 ^ 400))
def q11EdgeS004G005082F01AtanH1 : Rat := ((350981618371090118693672246124965045113529248288043927594261519203004691781656638625587373759685709 : Rat) / (495 * 2 ^ 320))
def q11EdgeS004G005082F01AtanH2 : Rat := ((174057824719419782181054173927053029039413762838586948341798998840609525659 : Rat) / (495 * 2 ^ 240))
def q11EdgeS004G005082F01AtanH3 : Rat := ((143914263663162635271127406382841729558748240462959 : Rat) / (693 * 2 ^ 160))
def q11EdgeS004G005082F01AtanH4 : Rat := ((13222886148377667706089455 : Rat) / (99 * 2 ^ 80))
def q11EdgeS004G005082F01AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G005082F01AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G005082F01AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G005082F01AtanP1 : Rat := ((8366429709250357297609 : Rat) / (1 * 2 ^ 80))
def q11EdgeS004G005082F01AtanP2 : Rat := ((69997146079827018146224463308028081397116881 : Rat) / (1 * 2 ^ 160))
def q11EdgeS004G005082F01AtanP3 : Rat := ((585626202525001946532342356456139919847233187157084896491074837529 : Rat) / (1 * 2 ^ 240))
def q11EdgeS004G005082F01AtanP4 : Rat := ((4899600459320642894224199040005018921749936662950331492690426274108668731972539175168161 : Rat) / (1 * 2 ^ 320))
def q11EdgeS004G005082F01AtanP5 : Rat := ((40992162846316923397576414646053768722264004984822198168046655185077645832426506916230498905188135666098227049 : Rat) / (1 * 2 ^ 400))
def q11EdgeS004G005082F01AtanP6 : Rat := ((342958049083854596256312492613027264120225810819756437996084301033219740610560650176486721866905008318015445650074220022133746825841 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS004G005082F01AtanH6_exact : hsum (-q11EdgeS004G005082F01AtanDown ^ 2) 6 0 = q11EdgeS004G005082F01AtanH6 := by
  have hBridge1 : q11EdgeS004G005082F01AtanDown = N3.frac (-91468189603) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-91468189603 : Int) * (-91468189603 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8366429709250357297609 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G005082F01AtanDown * q11EdgeS004G005082F01AtanDown) = N3.frac (8366429709250357297609) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G005082F01AtanDown ^ 2) = (q11EdgeS004G005082F01AtanDown * q11EdgeS004G005082F01AtanDown) := pow_two q11EdgeS004G005082F01AtanDown
  have hBridge8 : (q11EdgeS004G005082F01AtanDown ^ 2) = N3.frac (8366429709250357297609) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G005082F01AtanDown ^ 2)) = N3.frac (-8366429709250357297609) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (8366429709250357297609) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G005082F01AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS004G005082F01AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS004G005082F01AtanH5_exact : hsum (-q11EdgeS004G005082F01AtanDown ^ 2) 5 1 = q11EdgeS004G005082F01AtanH5 := by
  have hBridge1 : q11EdgeS004G005082F01AtanDown = N3.frac (-91468189603) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-91468189603 : Int) * (-91468189603 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8366429709250357297609 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G005082F01AtanDown * q11EdgeS004G005082F01AtanDown) = N3.frac (8366429709250357297609) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G005082F01AtanDown ^ 2) = (q11EdgeS004G005082F01AtanDown * q11EdgeS004G005082F01AtanDown) := pow_two q11EdgeS004G005082F01AtanDown
  have hBridge8 : (q11EdgeS004G005082F01AtanDown ^ 2) = N3.frac (8366429709250357297609) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G005082F01AtanDown ^ 2)) = N3.frac (-8366429709250357297609) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (8366429709250357297609) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G005082F01AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G005082F01AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-8366429709250357297609 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS004G005082F01AtanDown ^ 2)) * q11EdgeS004G005082F01AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G005082F01AtanDown ^ 2)) * q11EdgeS004G005082F01AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G005082F01AtanDown ^ 2)) * q11EdgeS004G005082F01AtanH6)) = q11EdgeS004G005082F01AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G005082F01AtanDown ^ 2) 5 0 q11EdgeS004G005082F01AtanH6 q11EdgeS004G005082F01AtanH5 q11EdgeS004G005082F01AtanH6_exact hBridge33
private theorem root158SharedFracBridge_60f282ba7d6eaa85 : q11EdgeS004G005082F01AtanH4 = N3.frac (13222886148377667706089455) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS004G005082F01AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G005082F01AtanH4_exact : hsum (-q11EdgeS004G005082F01AtanDown ^ 2) 4 2 = q11EdgeS004G005082F01AtanH4 := by
  have hBridge1 : q11EdgeS004G005082F01AtanDown = N3.frac (-91468189603) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-91468189603 : Int) * (-91468189603 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8366429709250357297609 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G005082F01AtanDown * q11EdgeS004G005082F01AtanDown) = N3.frac (8366429709250357297609) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G005082F01AtanDown ^ 2) = (q11EdgeS004G005082F01AtanDown * q11EdgeS004G005082F01AtanDown) := pow_two q11EdgeS004G005082F01AtanDown
  have hBridge8 : (q11EdgeS004G005082F01AtanDown ^ 2) = N3.frac (8366429709250357297609) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G005082F01AtanDown ^ 2)) = N3.frac (-8366429709250357297609) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (8366429709250357297609) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G005082F01AtanH4 = N3.frac (13222886148377667706089455) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_60f282ba7d6eaa85
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G005082F01AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-8366429709250357297609 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-8366429709250357297609 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS004G005082F01AtanDown ^ 2)) * q11EdgeS004G005082F01AtanH5) = N3.frac (-8366429709250357297609) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-8366429709250357297609 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13222886148377667706089455 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G005082F01AtanDown ^ 2)) * q11EdgeS004G005082F01AtanH5)) = N3.frac (13222886148377667706089455) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13222886148377667706089455 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13222886148377667706089455 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G005082F01AtanDown ^ 2)) * q11EdgeS004G005082F01AtanH5)) = q11EdgeS004G005082F01AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G005082F01AtanDown ^ 2) 4 1 q11EdgeS004G005082F01AtanH5 q11EdgeS004G005082F01AtanH4 q11EdgeS004G005082F01AtanH5_exact hBridge33
private theorem root158SharedFracBridge_465ac9a5cb5386a9 : q11EdgeS004G005082F01AtanH3 = N3.frac (143914263663162635271127406382841729558748240462959) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS004G005082F01AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G005082F01AtanH3_exact : hsum (-q11EdgeS004G005082F01AtanDown ^ 2) 3 3 = q11EdgeS004G005082F01AtanH3 := by
  have hBridge1 : q11EdgeS004G005082F01AtanDown = N3.frac (-91468189603) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-91468189603 : Int) * (-91468189603 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8366429709250357297609 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G005082F01AtanDown * q11EdgeS004G005082F01AtanDown) = N3.frac (8366429709250357297609) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G005082F01AtanDown ^ 2) = (q11EdgeS004G005082F01AtanDown * q11EdgeS004G005082F01AtanDown) := pow_two q11EdgeS004G005082F01AtanDown
  have hBridge8 : (q11EdgeS004G005082F01AtanDown ^ 2) = N3.frac (8366429709250357297609) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G005082F01AtanDown ^ 2)) = N3.frac (-8366429709250357297609) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (8366429709250357297609) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G005082F01AtanH3 = N3.frac (143914263663162635271127406382841729558748240462959) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_465ac9a5cb5386a9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G005082F01AtanH4 = N3.frac (13222886148377667706089455) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_60f282ba7d6eaa85
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-8366429709250357297609 : Int) * (13222886148377667706089455 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-110628347513821947291056008010041341027011613095 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G005082F01AtanDown ^ 2)) * q11EdgeS004G005082F01AtanH4) = N3.frac (-110628347513821947291056008010041341027011613095) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-110628347513821947291056008010041341027011613095 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (143914263663162635271127406382841729558748240462959 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G005082F01AtanDown ^ 2)) * q11EdgeS004G005082F01AtanH4)) = N3.frac (143914263663162635271127406382841729558748240462959) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (143914263663162635271127406382841729558748240462959 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (143914263663162635271127406382841729558748240462959 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G005082F01AtanDown ^ 2)) * q11EdgeS004G005082F01AtanH4)) = q11EdgeS004G005082F01AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G005082F01AtanDown ^ 2) 3 2 q11EdgeS004G005082F01AtanH4 q11EdgeS004G005082F01AtanH3 q11EdgeS004G005082F01AtanH4_exact hBridge33
private theorem root158SharedFracBridge_432d071bd3cadcec : q11EdgeS004G005082F01AtanH2 = N3.frac (174057824719419782181054173927053029039413762838586948341798998840609525659) (((495 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS004G005082F01AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G005082F01AtanH2_exact : hsum (-q11EdgeS004G005082F01AtanDown ^ 2) 2 4 = q11EdgeS004G005082F01AtanH2 := by
  have hBridge1 : q11EdgeS004G005082F01AtanDown = N3.frac (-91468189603) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-91468189603 : Int) * (-91468189603 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8366429709250357297609 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G005082F01AtanDown * q11EdgeS004G005082F01AtanDown) = N3.frac (8366429709250357297609) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G005082F01AtanDown ^ 2) = (q11EdgeS004G005082F01AtanDown * q11EdgeS004G005082F01AtanDown) := pow_two q11EdgeS004G005082F01AtanDown
  have hBridge8 : (q11EdgeS004G005082F01AtanDown ^ 2) = N3.frac (8366429709250357297609) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G005082F01AtanDown ^ 2)) = N3.frac (-8366429709250357297609) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (8366429709250357297609) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G005082F01AtanH2 = N3.frac (174057824719419782181054173927053029039413762838586948341798998840609525659) (((495 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_432d071bd3cadcec
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G005082F01AtanH3 = N3.frac (143914263663162635271127406382841729558748240462959) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_465ac9a5cb5386a9
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((99 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-8366429709250357297609 : Int) * (143914263663162635271127406382841729558748240462959 : Int) * (((99 * 2 ^ 240 : Nat) : Int) : Int) = (-172006938728053289538455729299180805501428590419865702448003017471966433 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G005082F01AtanDown ^ 2)) * q11EdgeS004G005082F01AtanH3) = N3.frac (-172006938728053289538455729299180805501428590419865702448003017471966433) (((99 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((495 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 240 : Nat) : Int) + (-172006938728053289538455729299180805501428590419865702448003017471966433 : Int) * 5) * (((495 * 2 ^ 240 : Nat) : Int) : Int) = (174057824719419782181054173927053029039413762838586948341798998840609525659 : Int) * 5 * ((99 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G005082F01AtanDown ^ 2)) * q11EdgeS004G005082F01AtanH3)) = N3.frac (174057824719419782181054173927053029039413762838586948341798998840609525659) (((495 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (174057824719419782181054173927053029039413762838586948341798998840609525659 : Int) * ((495 * 2 ^ 240 : Nat) : Int) = (174057824719419782181054173927053029039413762838586948341798998840609525659 : Int) * ((495 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G005082F01AtanDown ^ 2)) * q11EdgeS004G005082F01AtanH3)) = q11EdgeS004G005082F01AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G005082F01AtanDown ^ 2) 2 3 q11EdgeS004G005082F01AtanH3 q11EdgeS004G005082F01AtanH2 q11EdgeS004G005082F01AtanH3_exact hBridge33
private theorem root158SharedFracBridge_353e61fc406d0dfd : q11EdgeS004G005082F01AtanH1 = N3.frac (350981618371090118693672246124965045113529248288043927594261519203004691781656638625587373759685709) (((495 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS004G005082F01AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G005082F01AtanH1_exact : hsum (-q11EdgeS004G005082F01AtanDown ^ 2) 1 5 = q11EdgeS004G005082F01AtanH1 := by
  have hBridge1 : q11EdgeS004G005082F01AtanDown = N3.frac (-91468189603) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-91468189603 : Int) * (-91468189603 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8366429709250357297609 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G005082F01AtanDown * q11EdgeS004G005082F01AtanDown) = N3.frac (8366429709250357297609) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G005082F01AtanDown ^ 2) = (q11EdgeS004G005082F01AtanDown * q11EdgeS004G005082F01AtanDown) := pow_two q11EdgeS004G005082F01AtanDown
  have hBridge8 : (q11EdgeS004G005082F01AtanDown ^ 2) = N3.frac (8366429709250357297609) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G005082F01AtanDown ^ 2)) = N3.frac (-8366429709250357297609) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (8366429709250357297609) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G005082F01AtanH1 = N3.frac (350981618371090118693672246124965045113529248288043927594261519203004691781656638625587373759685709) (((495 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_353e61fc406d0dfd
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G005082F01AtanH2 = N3.frac (174057824719419782181054173927053029039413762838586948341798998840609525659) (((495 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_432d071bd3cadcec
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((495 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt22 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt23 : (-8366429709250357297609 : Int) * (174057824719419782181054173927053029039413762838586948341798998840609525659 : Int) * (((495 * 2 ^ 320 : Nat) : Int) : Int) = (-1456242555860044901506335393011053795916997900803779447000346087661562972149052128201370584849331 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((495 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G005082F01AtanDown ^ 2)) * q11EdgeS004G005082F01AtanH2) = N3.frac (-1456242555860044901506335393011053795916997900803779447000346087661562972149052128201370584849331) (((495 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt27 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((495 * 2 ^ 320 : Nat) : Int) + (-1456242555860044901506335393011053795916997900803779447000346087661562972149052128201370584849331 : Int) * 3) * (((495 * 2 ^ 320 : Nat) : Int) : Int) = (350981618371090118693672246124965045113529248288043927594261519203004691781656638625587373759685709 : Int) * 3 * ((495 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G005082F01AtanDown ^ 2)) * q11EdgeS004G005082F01AtanH2)) = N3.frac (350981618371090118693672246124965045113529248288043927594261519203004691781656638625587373759685709) (((495 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (350981618371090118693672246124965045113529248288043927594261519203004691781656638625587373759685709 : Int) * ((495 * 2 ^ 320 : Nat) : Int) = (350981618371090118693672246124965045113529248288043927594261519203004691781656638625587373759685709 : Int) * ((495 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G005082F01AtanDown ^ 2)) * q11EdgeS004G005082F01AtanH2)) = q11EdgeS004G005082F01AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G005082F01AtanDown ^ 2) 1 4 q11EdgeS004G005082F01AtanH2 q11EdgeS004G005082F01AtanH1 q11EdgeS004G005082F01AtanH2_exact hBridge33
private theorem root158SharedFracBridge_39616704629bd9dd : q11EdgeS004G005082F01AtanH0 = N3.frac (1275277226613679092514439094920554659276351799698943900792648731148107898664384267984932855214746468275636955093215592051339) (((495 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS004G005082F01AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G005082F01AtanH0_exact : hsum (-q11EdgeS004G005082F01AtanDown ^ 2) 0 6 = q11EdgeS004G005082F01AtanH0 := by
  have hBridge1 : q11EdgeS004G005082F01AtanDown = N3.frac (-91468189603) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-91468189603 : Int) * (-91468189603 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8366429709250357297609 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G005082F01AtanDown * q11EdgeS004G005082F01AtanDown) = N3.frac (8366429709250357297609) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G005082F01AtanDown ^ 2) = (q11EdgeS004G005082F01AtanDown * q11EdgeS004G005082F01AtanDown) := pow_two q11EdgeS004G005082F01AtanDown
  have hBridge8 : (q11EdgeS004G005082F01AtanDown ^ 2) = N3.frac (8366429709250357297609) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G005082F01AtanDown ^ 2)) = N3.frac (-8366429709250357297609) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (8366429709250357297609) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G005082F01AtanH0 = N3.frac (1275277226613679092514439094920554659276351799698943900792648731148107898664384267984932855214746468275636955093215592051339) (((495 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_39616704629bd9dd
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G005082F01AtanH1 = N3.frac (350981618371090118693672246124965045113529248288043927594261519203004691781656638625587373759685709) (((495 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_353e61fc406d0dfd
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt22 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt23 : (-8366429709250357297609 : Int) * (350981618371090118693672246124965045113529248288043927594261519203004691781656638625587373759685709 : Int) * (((495 * 2 ^ 400 : Nat) : Int) : Int) = (-2936463039340659365240895220936218516852567751521738058527650339512674233952123356741594658921758285135115033294417169781 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((495 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G005082F01AtanDown ^ 2)) * q11EdgeS004G005082F01AtanH1) = N3.frac (-2936463039340659365240895220936218516852567751521738058527650339512674233952123356741594658921758285135115033294417169781) (((495 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt27 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((495 * 2 ^ 400 : Nat) : Int) + (-2936463039340659365240895220936218516852567751521738058527650339512674233952123356741594658921758285135115033294417169781 : Int) * 1) * (((495 * 2 ^ 400 : Nat) : Int) : Int) = (1275277226613679092514439094920554659276351799698943900792648731148107898664384267984932855214746468275636955093215592051339 : Int) * 1 * ((495 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G005082F01AtanDown ^ 2)) * q11EdgeS004G005082F01AtanH1)) = N3.frac (1275277226613679092514439094920554659276351799698943900792648731148107898664384267984932855214746468275636955093215592051339) (((495 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (1275277226613679092514439094920554659276351799698943900792648731148107898664384267984932855214746468275636955093215592051339 : Int) * ((495 * 2 ^ 400 : Nat) : Int) = (1275277226613679092514439094920554659276351799698943900792648731148107898664384267984932855214746468275636955093215592051339 : Int) * ((495 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G005082F01AtanDown ^ 2)) * q11EdgeS004G005082F01AtanH1)) = q11EdgeS004G005082F01AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G005082F01AtanDown ^ 2) 0 5 q11EdgeS004G005082F01AtanH1 q11EdgeS004G005082F01AtanH0 q11EdgeS004G005082F01AtanH1_exact hBridge33
theorem q11EdgeS004G005082F01AtanP0_exact : (q11EdgeS004G005082F01AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS004G005082F01AtanP0 := by
  have hBridge1 : q11EdgeS004G005082F01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G005082F01AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_0c5706a7e2d8af03 : q11EdgeS004G005082F01AtanP1 = N3.frac (8366429709250357297609) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS004G005082F01AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G005082F01AtanP1_exact : (q11EdgeS004G005082F01AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS004G005082F01AtanP1 := by
  have hBridge1 : q11EdgeS004G005082F01AtanP1 = N3.frac (8366429709250357297609) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_0c5706a7e2d8af03
  have hBridge2 : q11EdgeS004G005082F01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G005082F01AtanDown = N3.frac (-91468189603) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-91468189603 : Int) * (-91468189603 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8366429709250357297609 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G005082F01AtanDown * q11EdgeS004G005082F01AtanDown) = N3.frac (8366429709250357297609) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G005082F01AtanDown ^ 2) = (q11EdgeS004G005082F01AtanDown * q11EdgeS004G005082F01AtanDown) := pow_two q11EdgeS004G005082F01AtanDown
  have hBridge10 : (q11EdgeS004G005082F01AtanDown ^ 2) = N3.frac (8366429709250357297609) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (8366429709250357297609 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8366429709250357297609 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G005082F01AtanP0 * (q11EdgeS004G005082F01AtanDown ^ 2)) = N3.frac (8366429709250357297609) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (8366429709250357297609 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (8366429709250357297609 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G005082F01AtanP0 * (q11EdgeS004G005082F01AtanDown ^ 2)) = q11EdgeS004G005082F01AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G005082F01AtanDown ^ 2) 0 q11EdgeS004G005082F01AtanP0 q11EdgeS004G005082F01AtanP1 q11EdgeS004G005082F01AtanP0_exact hBridge19
private theorem root158SharedFracBridge_d4e4272008af68a8 : q11EdgeS004G005082F01AtanP2 = N3.frac (69997146079827018146224463308028081397116881) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS004G005082F01AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G005082F01AtanP2_exact : (q11EdgeS004G005082F01AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS004G005082F01AtanP2 := by
  have hBridge1 : q11EdgeS004G005082F01AtanP2 = N3.frac (69997146079827018146224463308028081397116881) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_d4e4272008af68a8
  have hBridge2 : q11EdgeS004G005082F01AtanP1 = N3.frac (8366429709250357297609) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_0c5706a7e2d8af03
  have hBridge3 : q11EdgeS004G005082F01AtanDown = N3.frac (-91468189603) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-91468189603 : Int) * (-91468189603 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8366429709250357297609 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G005082F01AtanDown * q11EdgeS004G005082F01AtanDown) = N3.frac (8366429709250357297609) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G005082F01AtanDown ^ 2) = (q11EdgeS004G005082F01AtanDown * q11EdgeS004G005082F01AtanDown) := pow_two q11EdgeS004G005082F01AtanDown
  have hBridge10 : (q11EdgeS004G005082F01AtanDown ^ 2) = N3.frac (8366429709250357297609) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (8366429709250357297609 : Int) * (8366429709250357297609 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (69997146079827018146224463308028081397116881 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G005082F01AtanP1 * (q11EdgeS004G005082F01AtanDown ^ 2)) = N3.frac (69997146079827018146224463308028081397116881) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (69997146079827018146224463308028081397116881 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (69997146079827018146224463308028081397116881 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G005082F01AtanP1 * (q11EdgeS004G005082F01AtanDown ^ 2)) = q11EdgeS004G005082F01AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G005082F01AtanDown ^ 2) 1 q11EdgeS004G005082F01AtanP1 q11EdgeS004G005082F01AtanP2 q11EdgeS004G005082F01AtanP1_exact hBridge19
private theorem root158SharedFracBridge_d31c8c239fcfd92b : q11EdgeS004G005082F01AtanP3 = N3.frac (585626202525001946532342356456139919847233187157084896491074837529) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS004G005082F01AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G005082F01AtanP3_exact : (q11EdgeS004G005082F01AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS004G005082F01AtanP3 := by
  have hBridge1 : q11EdgeS004G005082F01AtanP3 = N3.frac (585626202525001946532342356456139919847233187157084896491074837529) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_d31c8c239fcfd92b
  have hBridge2 : q11EdgeS004G005082F01AtanP2 = N3.frac (69997146079827018146224463308028081397116881) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_d4e4272008af68a8
  have hBridge3 : q11EdgeS004G005082F01AtanDown = N3.frac (-91468189603) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-91468189603 : Int) * (-91468189603 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8366429709250357297609 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G005082F01AtanDown * q11EdgeS004G005082F01AtanDown) = N3.frac (8366429709250357297609) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G005082F01AtanDown ^ 2) = (q11EdgeS004G005082F01AtanDown * q11EdgeS004G005082F01AtanDown) := pow_two q11EdgeS004G005082F01AtanDown
  have hBridge10 : (q11EdgeS004G005082F01AtanDown ^ 2) = N3.frac (8366429709250357297609) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (69997146079827018146224463308028081397116881 : Int) * (8366429709250357297609 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (585626202525001946532342356456139919847233187157084896491074837529 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G005082F01AtanP2 * (q11EdgeS004G005082F01AtanDown ^ 2)) = N3.frac (585626202525001946532342356456139919847233187157084896491074837529) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (585626202525001946532342356456139919847233187157084896491074837529 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (585626202525001946532342356456139919847233187157084896491074837529 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G005082F01AtanP2 * (q11EdgeS004G005082F01AtanDown ^ 2)) = q11EdgeS004G005082F01AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G005082F01AtanDown ^ 2) 2 q11EdgeS004G005082F01AtanP2 q11EdgeS004G005082F01AtanP3 q11EdgeS004G005082F01AtanP2_exact hBridge19
private theorem root158SharedFracBridge_5761a0d88fb1d430 : q11EdgeS004G005082F01AtanP4 = N3.frac (4899600459320642894224199040005018921749936662950331492690426274108668731972539175168161) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS004G005082F01AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G005082F01AtanP4_exact : (q11EdgeS004G005082F01AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS004G005082F01AtanP4 := by
  have hBridge1 : q11EdgeS004G005082F01AtanP4 = N3.frac (4899600459320642894224199040005018921749936662950331492690426274108668731972539175168161) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_5761a0d88fb1d430
  have hBridge2 : q11EdgeS004G005082F01AtanP3 = N3.frac (585626202525001946532342356456139919847233187157084896491074837529) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_d31c8c239fcfd92b
  have hBridge3 : q11EdgeS004G005082F01AtanDown = N3.frac (-91468189603) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-91468189603 : Int) * (-91468189603 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8366429709250357297609 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G005082F01AtanDown * q11EdgeS004G005082F01AtanDown) = N3.frac (8366429709250357297609) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G005082F01AtanDown ^ 2) = (q11EdgeS004G005082F01AtanDown * q11EdgeS004G005082F01AtanDown) := pow_two q11EdgeS004G005082F01AtanDown
  have hBridge10 : (q11EdgeS004G005082F01AtanDown ^ 2) = N3.frac (8366429709250357297609) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (585626202525001946532342356456139919847233187157084896491074837529 : Int) * (8366429709250357297609 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (4899600459320642894224199040005018921749936662950331492690426274108668731972539175168161 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G005082F01AtanP3 * (q11EdgeS004G005082F01AtanDown ^ 2)) = N3.frac (4899600459320642894224199040005018921749936662950331492690426274108668731972539175168161) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4899600459320642894224199040005018921749936662950331492690426274108668731972539175168161 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (4899600459320642894224199040005018921749936662950331492690426274108668731972539175168161 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G005082F01AtanP3 * (q11EdgeS004G005082F01AtanDown ^ 2)) = q11EdgeS004G005082F01AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G005082F01AtanDown ^ 2) 3 q11EdgeS004G005082F01AtanP3 q11EdgeS004G005082F01AtanP4 q11EdgeS004G005082F01AtanP3_exact hBridge19
private theorem root158SharedFracBridge_71956b16c0c3184f : q11EdgeS004G005082F01AtanP5 = N3.frac (40992162846316923397576414646053768722264004984822198168046655185077645832426506916230498905188135666098227049) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS004G005082F01AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G005082F01AtanP5_exact : (q11EdgeS004G005082F01AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS004G005082F01AtanP5 := by
  have hBridge1 : q11EdgeS004G005082F01AtanP5 = N3.frac (40992162846316923397576414646053768722264004984822198168046655185077645832426506916230498905188135666098227049) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_71956b16c0c3184f
  have hBridge2 : q11EdgeS004G005082F01AtanP4 = N3.frac (4899600459320642894224199040005018921749936662950331492690426274108668731972539175168161) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_5761a0d88fb1d430
  have hBridge3 : q11EdgeS004G005082F01AtanDown = N3.frac (-91468189603) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-91468189603 : Int) * (-91468189603 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8366429709250357297609 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G005082F01AtanDown * q11EdgeS004G005082F01AtanDown) = N3.frac (8366429709250357297609) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G005082F01AtanDown ^ 2) = (q11EdgeS004G005082F01AtanDown * q11EdgeS004G005082F01AtanDown) := pow_two q11EdgeS004G005082F01AtanDown
  have hBridge10 : (q11EdgeS004G005082F01AtanDown ^ 2) = N3.frac (8366429709250357297609) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (4899600459320642894224199040005018921749936662950331492690426274108668731972539175168161 : Int) * (8366429709250357297609 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (40992162846316923397576414646053768722264004984822198168046655185077645832426506916230498905188135666098227049 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G005082F01AtanP4 * (q11EdgeS004G005082F01AtanDown ^ 2)) = N3.frac (40992162846316923397576414646053768722264004984822198168046655185077645832426506916230498905188135666098227049) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (40992162846316923397576414646053768722264004984822198168046655185077645832426506916230498905188135666098227049 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (40992162846316923397576414646053768722264004984822198168046655185077645832426506916230498905188135666098227049 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G005082F01AtanP4 * (q11EdgeS004G005082F01AtanDown ^ 2)) = q11EdgeS004G005082F01AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G005082F01AtanDown ^ 2) 4 q11EdgeS004G005082F01AtanP4 q11EdgeS004G005082F01AtanP5 q11EdgeS004G005082F01AtanP4_exact hBridge19
private theorem root158SharedFracBridge_5cb98829f5b5b583 : q11EdgeS004G005082F01AtanP6 = N3.frac (342958049083854596256312492613027264120225810819756437996084301033219740610560650176486721866905008318015445650074220022133746825841) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS004G005082F01AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G005082F01AtanP6_exact : (q11EdgeS004G005082F01AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS004G005082F01AtanP6 := by
  have hBridge1 : q11EdgeS004G005082F01AtanP6 = N3.frac (342958049083854596256312492613027264120225810819756437996084301033219740610560650176486721866905008318015445650074220022133746825841) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_5cb98829f5b5b583
  have hBridge2 : q11EdgeS004G005082F01AtanP5 = N3.frac (40992162846316923397576414646053768722264004984822198168046655185077645832426506916230498905188135666098227049) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_71956b16c0c3184f
  have hBridge3 : q11EdgeS004G005082F01AtanDown = N3.frac (-91468189603) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-91468189603 : Int) * (-91468189603 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8366429709250357297609 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G005082F01AtanDown * q11EdgeS004G005082F01AtanDown) = N3.frac (8366429709250357297609) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G005082F01AtanDown ^ 2) = (q11EdgeS004G005082F01AtanDown * q11EdgeS004G005082F01AtanDown) := pow_two q11EdgeS004G005082F01AtanDown
  have hBridge10 : (q11EdgeS004G005082F01AtanDown ^ 2) = N3.frac (8366429709250357297609) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (40992162846316923397576414646053768722264004984822198168046655185077645832426506916230498905188135666098227049 : Int) * (8366429709250357297609 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (342958049083854596256312492613027264120225810819756437996084301033219740610560650176486721866905008318015445650074220022133746825841 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G005082F01AtanP5 * (q11EdgeS004G005082F01AtanDown ^ 2)) = N3.frac (342958049083854596256312492613027264120225810819756437996084301033219740610560650176486721866905008318015445650074220022133746825841) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (342958049083854596256312492613027264120225810819756437996084301033219740610560650176486721866905008318015445650074220022133746825841 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (342958049083854596256312492613027264120225810819756437996084301033219740610560650176486721866905008318015445650074220022133746825841 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G005082F01AtanP5 * (q11EdgeS004G005082F01AtanDown ^ 2)) = q11EdgeS004G005082F01AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G005082F01AtanDown ^ 2) 5 q11EdgeS004G005082F01AtanP5 q11EdgeS004G005082F01AtanP6 q11EdgeS004G005082F01AtanP5_exact hBridge19
def q11EdgeS004G005082F01AtanSeries : QI := ⟨((-1833233112661407685372844649925783193841583637350123281902333148113501706776120604804575248832268194762023540420760601678428400545344320267345825388697312149981 : Rat) / (6435 * 2 ^ 520)), ((-1833233112641288177397220357694112724816855265717075719252567335225901415046235044175954685118664895884350716932849809073047779431967585744122427356983483055651 : Rat) / (6435 * 2 ^ 520))⟩
def q11EdgeS004G005082F01AtanShifted : QI := ⟨((341198901648718724143296280062743984639126893326822363739381018037306575778402424878886288744436361235803377778502254556795728221145680433936943536140125852446048487310960307 : Rat) / (613689422607421875 * 2 ^ 520)), ((341198901650637469949017492943318300906201182961063117676424649499787355620716089600230238453257392384054100165393357601940717509206909552731602008629674125271662832103643469 : Rat) / (613689422607421875 * 2 ^ 520))⟩
def q11EdgeS004G005082F01AtanPositive : QI := ⟨((2967568666700862091475692311037452907226574933314926390593258540024872237834241289343856325503869372114042589262871370170949170413611961219711793988315317895226182843917215411 : Rat) / (613689422607421875 * 2 ^ 520)), ((2967568666702780837291945658198933059960416660798709944802559217270496578636717444042049585702622443642630233171821069841727137607853614866978608983741252420200881726228715853 : Rat) / (613689422607421875 * 2 ^ 520))⟩
def q11EdgeS004G005082F01AtanValue : QI := ⟨((1549009995617 : Rat) / 1099511627776), ((1549009995619 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_caadd2a203438b22 : q11EdgeS004G005082F01AtanSeries.lo = N3.frac (-1833233112661407685372844649925783193841583637350123281902333148113501706776120604804575248832268194762023540420760601678428400545344320267345825388697312149981) (((6435 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G005082F01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_9ba39460d8840723 : q11EdgeS004G005082F01AtanSeries.hi = N3.frac (-1833233112641288177397220357694112724816855265717075719252567335225901415046235044175954685118664895884350716932849809073047779431967585744122427356983483055651) (((6435 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G005082F01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G005082F01AtanSeries_exact : atser q11EdgeS004G005082F01AtanRatio = q11EdgeS004G005082F01AtanSeries := by
  refine q11Atser082_exact q11EdgeS004G005082F01AtanRatio q11EdgeS004G005082F01AtanDown q11EdgeS004G005082F01AtanUp q11EdgeS004G005082F01AtanH0 q11EdgeS004G005082F01AtanP6 q11EdgeS004G005082F01AtanSeries
    q11EdgeS004G005082F01AtanDown_exact q11EdgeS004G005082F01AtanUp_exact q11EdgeS004G005082F01AtanH0_exact q11EdgeS004G005082F01AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G005082F01AtanDown = N3.frac (-91468189603) (1099511627776) := rfl
  have hBridge5 : q11EdgeS004G005082F01AtanUp = N3.frac (-45734094801) (549755813888) := rfl
  have hBridge6 : q11EdgeS004G005082F01AtanH0 = N3.frac (1275277226613679092514439094920554659276351799698943900792648731148107898664384267984932855214746468275636955093215592051339) (((495 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_39616704629bd9dd
  have hBridge7 : q11EdgeS004G005082F01AtanP6 = N3.frac (342958049083854596256312492613027264120225810819756437996084301033219740610560650176486721866905008318015445650074220022133746825841) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_5cb98829f5b5b583
  have hInt8 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-91468189603 : Int) * 1 < (0 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 91468189602 rfl
  have hBridge11 : q11EdgeS004G005082F01AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt14 : (((495 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt15 : (-91468189603 : Int) * (1275277226613679092514439094920554659276351799698943900792648731148107898664384267984932855214746468275636955093215592051339 : Int) * (((495 * 2 ^ 440 : Nat) : Int) : Int) = (-116647299160287996867507693149389007796614409188993279036562416129232505149735810687296201148006577241810585474059840312707775362028417 : Int) * 1099511627776 * ((495 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS004G005082F01AtanDown * q11EdgeS004G005082F01AtanH0) = N3.frac (-116647299160287996867507693149389007796614409188993279036562416129232505149735810687296201148006577241810585474059840312707775362028417) (((495 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS004G005082F01AtanDown) = N3.frac (91468189603) (1099511627776) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-91468189603) (1099511627776))
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (91468189603 : Int) * (342958049083854596256312492613027264120225810819756437996084301033219740610560650176486721866905008318015445650074220022133746825841 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (31369751859476992656455405059945914702357173451235890728905752218478272035729240534473842888133993431622528903403530348006868411290824007931123 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS004G005082F01AtanDown) * q11EdgeS004G005082F01AtanP6) = N3.frac (31369751859476992656455405059945914702357173451235890728905752218478272035729240534473842888133993431622528903403530348006868411290824007931123) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (31369751859476992656455405059945914702357173451235890728905752218478272035729240534473842888133993431622528903403530348006868411290824007931123 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (31369751859476992656455405059945914702357173451235890728905752218478272035729240534473842888133993431622528903403530348006868411290824007931123 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS004G005082F01AtanDown) * q11EdgeS004G005082F01AtanP6) / (13 : Rat)) = N3.frac (31369751859476992656455405059945914702357173451235890728905752218478272035729240534473842888133993431622528903403530348006868411290824007931123) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((495 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt33 : ((-116647299160287996867507693149389007796614409188993279036562416129232505149735810687296201148006577241810585474059840312707775362028417 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (31369751859476992656455405059945914702357173451235890728905752218478272035729240534473842888133993431622528903403530348006868411290824007931123 : Int) * ((495 * 2 ^ 440 : Nat) : Int)) * (((6435 * 2 ^ 520 : Nat) : Int) : Int) = (-1833233112661407685372844649925783193841583637350123281902333148113501706776120604804575248832268194762023540420760601678428400545344320267345825388697312149981 : Int) * ((495 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS004G005082F01AtanDown * q11EdgeS004G005082F01AtanH0) - (((-q11EdgeS004G005082F01AtanDown) * q11EdgeS004G005082F01AtanP6) / (13 : Rat))) = N3.frac (-1833233112661407685372844649925783193841583637350123281902333148113501706776120604804575248832268194762023540420760601678428400545344320267345825388697312149981) (((6435 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((495 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt36 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt38 : ((-116647299160287996867507693149389007796614409188993279036562416129232505149735810687296201148006577241810585474059840312707775362028417 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (31369751859476992656455405059945914702357173451235890728905752218478272035729240534473842888133993431622528903403530348006868411290824007931123 : Int) * ((495 * 2 ^ 440 : Nat) : Int)) * (((6435 * 2 ^ 520 : Nat) : Int) : Int) = (-1833233112661376629318503767703053302990574290894567948300616424581680090081424311315259876884139065657564287767263295374814031050299793467618647472929460338211 : Int) * ((495 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS004G005082F01AtanDown * q11EdgeS004G005082F01AtanH0) + (((-q11EdgeS004G005082F01AtanDown) * q11EdgeS004G005082F01AtanP6) / (13 : Rat))) = N3.frac (-1833233112661376629318503767703053302990574290894567948300616424581680090081424311315259876884139065657564287767263295374814031050299793467618647472929460338211) (((6435 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-45734094801 : Int) * 1099511627776 - (-91468189603 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge44 : (q11EdgeS004G005082F01AtanUp - q11EdgeS004G005082F01AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt48 : ((-1833233112661376629318503767703053302990574290894567948300616424581680090081424311315259876884139065657564287767263295374814031050299793467618647472929460338211 : Int) * 1099511627776 + (1 : Int) * ((6435 * 2 ^ 520 : Nat) : Int)) * (((6435 * 2 ^ 520 : Nat) : Int) : Int) = (-1833233112641288177397220357694112724816855265717075719252567335225901415046235044175954685118664895884350716932849809073047779431967585744122427356983483055651 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS004G005082F01AtanDown * q11EdgeS004G005082F01AtanH0) + (((-q11EdgeS004G005082F01AtanDown) * q11EdgeS004G005082F01AtanP6) / (13 : Rat))) + (q11EdgeS004G005082F01AtanUp - q11EdgeS004G005082F01AtanDown)) = N3.frac (-1833233112641288177397220357694112724816855265717075719252567335225901415046235044175954685118664895884350716932849809073047779431967585744122427356983483055651) (((6435 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS004G005082F01AtanSeries.lo = N3.frac (-1833233112661407685372844649925783193841583637350123281902333148113501706776120604804575248832268194762023540420760601678428400545344320267345825388697312149981) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_caadd2a203438b22
  have hBridge53 : q11EdgeS004G005082F01AtanSeries.hi = N3.frac (-1833233112641288177397220357694112724816855265717075719252567335225901415046235044175954685118664895884350716932849809073047779431967585744122427356983483055651) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_9ba39460d8840723
  have hInt54 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt55 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt56 : (-1833233112661407685372844649925783193841583637350123281902333148113501706776120604804575248832268194762023540420760601678428400545344320267345825388697312149981 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) = (-1833233112661407685372844649925783193841583637350123281902333148113501706776120604804575248832268194762023540420760601678428400545344320267345825388697312149981 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS004G005082F01AtanDown * q11EdgeS004G005082F01AtanH0) - (((-q11EdgeS004G005082F01AtanDown) * q11EdgeS004G005082F01AtanP6) / (13 : Rat))) = q11EdgeS004G005082F01AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt59 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt60 : (-1833233112641288177397220357694112724816855265717075719252567335225901415046235044175954685118664895884350716932849809073047779431967585744122427356983483055651 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) = (-1833233112641288177397220357694112724816855265717075719252567335225901415046235044175954685118664895884350716932849809073047779431967585744122427356983483055651 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS004G005082F01AtanDown * q11EdgeS004G005082F01AtanH0) + (((-q11EdgeS004G005082F01AtanDown) * q11EdgeS004G005082F01AtanP6) / (13 : Rat))) + (q11EdgeS004G005082F01AtanUp - q11EdgeS004G005082F01AtanDown)) = q11EdgeS004G005082F01AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_2a8a38b3ea2612cf : q11EdgeS004G005082F01AtanShifted.lo = N3.frac (341198901648718724143296280062743984639126893326822363739381018037306575778402424878886288744436361235803377778502254556795728221145680433936943536140125852446048487310960307) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G005082F01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_f6ac5eafad7ca883 : q11EdgeS004G005082F01AtanShifted.hi = N3.frac (341198901650637469949017492943318300906201182961063117676424649499787355620716089600230238453257392384054100165393357601940717509206909552731602008629674125271662832103643469) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G005082F01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G005082F01AtanShifted_exact : atanS q11EdgeS004G005082F01AtanReduced = q11EdgeS004G005082F01AtanShifted := by
  refine q11AtanS082_exact q11EdgeS004G005082F01AtanReduced q11EdgeS004G005082F01AtanRatio q11EdgeS004G005082F01AtanIndex q11EdgeS004G005082F01AtanSeries q11EdgeS004G005082F01AtanShifted
    q11EdgeS004G005082F01AtanIndex_exact q11EdgeS004G005082F01AtanRatio_exact q11EdgeS004G005082F01AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS004G005082F01AtanSeries.lo = N3.frac (-1833233112661407685372844649925783193841583637350123281902333148113501706776120604804575248832268194762023540420760601678428400545344320267345825388697312149981) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_caadd2a203438b22
  have hBridge9 : q11EdgeS004G005082F01AtanSeries.hi = N3.frac (-1833233112641288177397220357694112724816855265717075719252567335225901415046235044175954685118664895884350716932849809073047779431967585744122427356983483055651) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_9ba39460d8840723
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt12 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt13 : ((244978663126864154172 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) + (-1833233112661407685372844649925783193841583637350123281902333148113501706776120604804575248832268194762023540420760601678428400545344320267345825388697312149981 : Int) * 1000000000000000000000) * (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) = (341198901648718724143296280062743984639126893326822363739381018037306575778402424878886288744436361235803377778502254556795728221145680433936943536140125852446048487310960307 : Int) * 1000000000000000000000 * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS004G005082F01AtanSeries.lo) = N3.frac (341198901648718724143296280062743984639126893326822363739381018037306575778402424878886288744436361235803377778502254556795728221145680433936943536140125852446048487310960307) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt17 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt18 : ((244978663126864154174 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) + (-1833233112641288177397220357694112724816855265717075719252567335225901415046235044175954685118664895884350716932849809073047779431967585744122427356983483055651 : Int) * 1000000000000000000000) * (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) = (341198901650637469949017492943318300906201182961063117676424649499787355620716089600230238453257392384054100165393357601940717509206909552731602008629674125271662832103643469 : Int) * 1000000000000000000000 * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS004G005082F01AtanSeries.hi) = N3.frac (341198901650637469949017492943318300906201182961063117676424649499787355620716089600230238453257392384054100165393357601940717509206909552731602008629674125271662832103643469) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS004G005082F01AtanShifted.lo = N3.frac (341198901648718724143296280062743984639126893326822363739381018037306575778402424878886288744436361235803377778502254556795728221145680433936943536140125852446048487310960307) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2a8a38b3ea2612cf
  have hBridge21 : q11EdgeS004G005082F01AtanShifted.hi = N3.frac (341198901650637469949017492943318300906201182961063117676424649499787355620716089600230238453257392384054100165393357601940717509206909552731602008629674125271662832103643469) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f6ac5eafad7ca883
  have hInt22 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt23 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt24 : (341198901648718724143296280062743984639126893326822363739381018037306575778402424878886288744436361235803377778502254556795728221145680433936943536140125852446048487310960307 : Int) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) = (341198901648718724143296280062743984639126893326822363739381018037306575778402424878886288744436361235803377778502254556795728221145680433936943536140125852446048487310960307 : Int) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS004G005082F01AtanSeries.lo) = q11EdgeS004G005082F01AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt27 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt28 : (341198901650637469949017492943318300906201182961063117676424649499787355620716089600230238453257392384054100165393357601940717509206909552731602008629674125271662832103643469 : Int) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) = (341198901650637469949017492943318300906201182961063117676424649499787355620716089600230238453257392384054100165393357601940717509206909552731602008629674125271662832103643469 : Int) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS004G005082F01AtanSeries.hi) = q11EdgeS004G005082F01AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS004G005082F01AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_b5cd1552628ee75d : q11EdgeS004G005082F01AtanPositive.lo = N3.frac (2967568666700862091475692311037452907226574933314926390593258540024872237834241289343856325503869372114042589262871370170949170413611961219711793988315317895226182843917215411) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G005082F01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_ccbe776ea0190b4b : q11EdgeS004G005082F01AtanPositive.hi = N3.frac (2967568666702780837291945658198933059960416660798709944802559217270496578636717444042049585702622443642630233171821069841727137607853614866978608983741252420200881726228715853) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G005082F01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G005082F01AtanPositive_exact : atanP q11EdgeS004G005082F01AtanMagnitude = q11EdgeS004G005082F01AtanPositive := by
  refine q11AtanP082_exact q11EdgeS004G005082F01AtanMagnitude q11EdgeS004G005082F01AtanReduced q11EdgeS004G005082F01AtanShifted q11EdgeS004G005082F01AtanPositive
    q11EdgeS004G005082F01AtanReduced_exact q11EdgeS004G005082F01AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G005082F01AtanMagnitude = N3.frac (803465477236219995709) (131295595090000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (131295595090000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 131295595089999999999 rfl
  have hInt7 : (1 : Int) * 131295595090000000000 < (803465477236219995709 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 672169882146219995708 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS004G005082F01AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS004G005082F01AtanShifted.lo = N3.frac (341198901648718724143296280062743984639126893326822363739381018037306575778402424878886288744436361235803377778502254556795728221145680433936943536140125852446048487310960307) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2a8a38b3ea2612cf
  have hBridge24 : q11EdgeS004G005082F01AtanShifted.hi = N3.frac (341198901650637469949017492943318300906201182961063117676424649499787355620716089600230238453257392384054100165393357601940717509206909552731602008629674125271662832103643469) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f6ac5eafad7ca883
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt32 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt33 : ((157079632679489661923 : Int) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) - (341198901650637469949017492943318300906201182961063117676424649499787355620716089600230238453257392384054100165393357601940717509206909552731602008629674125271662832103643469 : Int) * 100000000000000000000) * (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) = (2967568666700862091475692311037452907226574933314926390593258540024872237834241289343856325503869372114042589262871370170949170413611961219711793988315317895226182843917215411 : Int) * 100000000000000000000 * ((613689422607421875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G005082F01AtanShifted.hi) = N3.frac (2967568666700862091475692311037452907226574933314926390593258540024872237834241289343856325503869372114042589262871370170949170413611961219711793988315317895226182843917215411) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt42 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt43 : ((314159265358979323847 : Int) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) - (341198901648718724143296280062743984639126893326822363739381018037306575778402424878886288744436361235803377778502254556795728221145680433936943536140125852446048487310960307 : Int) * 200000000000000000000) * (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) = (2967568666702780837291945658198933059960416660798709944802559217270496578636717444042049585702622443642630233171821069841727137607853614866978608983741252420200881726228715853 : Int) * 200000000000000000000 * ((613689422607421875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G005082F01AtanShifted.lo) = N3.frac (2967568666702780837291945658198933059960416660798709944802559217270496578636717444042049585702622443642630233171821069841727137607853614866978608983741252420200881726228715853) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS004G005082F01AtanPositive.lo = N3.frac (2967568666700862091475692311037452907226574933314926390593258540024872237834241289343856325503869372114042589262871370170949170413611961219711793988315317895226182843917215411) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b5cd1552628ee75d
  have hBridge46 : q11EdgeS004G005082F01AtanPositive.hi = N3.frac (2967568666702780837291945658198933059960416660798709944802559217270496578636717444042049585702622443642630233171821069841727137607853614866978608983741252420200881726228715853) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ccbe776ea0190b4b
  have hInt47 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt48 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt49 : (2967568666700862091475692311037452907226574933314926390593258540024872237834241289343856325503869372114042589262871370170949170413611961219711793988315317895226182843917215411 : Int) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) = (2967568666700862091475692311037452907226574933314926390593258540024872237834241289343856325503869372114042589262871370170949170413611961219711793988315317895226182843917215411 : Int) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G005082F01AtanShifted.hi) = q11EdgeS004G005082F01AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt52 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt53 : (2967568666702780837291945658198933059960416660798709944802559217270496578636717444042049585702622443642630233171821069841727137607853614866978608983741252420200881726228715853 : Int) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) = (2967568666702780837291945658198933059960416660798709944802559217270496578636717444042049585702622443642630233171821069841727137607853614866978608983741252420200881726228715853 : Int) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G005082F01AtanShifted.lo) = q11EdgeS004G005082F01AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS004G005082F01AtanValue_exact : atanI q11EdgeS004G005082F01AtanArgument = q11EdgeS004G005082F01AtanValue := by
  refine q11AtanI082_exact q11EdgeS004G005082F01AtanArgument q11EdgeS004G005082F01AtanMagnitude q11EdgeS004G005082F01AtanPositive q11EdgeS004G005082F01AtanValue
    q11EdgeS004G005082F01AtanMagnitude_exact q11EdgeS004G005082F01AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G005082F01AtanArgument = N3.frac (803465477236219995709) (131295595090000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (131295595090000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 131295595089999999999 rfl
  have hInt7 : (0 : Int) * 131295595090000000000 ≤ (803465477236219995709 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 803465477236219995709 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS004G005082F01AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G005082F01AtanPositive.lo = N3.frac (2967568666700862091475692311037452907226574933314926390593258540024872237834241289343856325503869372114042589262871370170949170413611961219711793988315317895226182843917215411) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b5cd1552628ee75d
  have hBridge10 : q11EdgeS004G005082F01AtanPositive.hi = N3.frac (2967568666702780837291945658198933059960416660798709944802559217270496578636717444042049585702622443642630233171821069841727137607853614866978608983741252420200881726228715853) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ccbe776ea0190b4b
  have hInt11 : 0 < ((613689422607421875 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt12 : (1549009995617 : Int) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) ≤ (2967568666700862091475692311037452907226574933314926390593258540024872237834241289343856325503869372114042589262871370170949170413611961219711793988315317895226182843917215411 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 597847425500732949594546289076339525418228282199889545329147051738054481700107466381571141800010367570032964396880288381380986054601727160620913370270166410422456737842855936 rfl
  have hInt13 : (2967568666700862091475692311037452907226574933314926390593258540024872237834241289343856325503869372114042589262871370170949170413611961219711793988315317895226182843917215411 : Int) * 1099511627776 < ((1549009995617 : Int)+1) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1508579430680434343758941280832220529033180874428822646703350943631807616286300609685813162611708957556562616839204617313050318532675523269195994133493289589577543262157144063 rfl
  have hBridge14 : (rdn q11EdgeS004G005082F01AtanPositive.lo) = N3.frac (1549009995617) 1099511627776 := root129_rdn_cert (1549009995617 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((613689422607421875 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt16 : ((1549009995619 : Int)-1) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) < (2967568666702780837291945658198933059960416660798709944802559217270496578636717444042049585702622443642630233171821069841727137607853614866978608983741252420200881726228715853 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 601103905036673191368530577071193738613471457498101590252272185505723327349360917677489799265451915053373202684209392703917857075667565738619269867435203716188161206206332927 rfl
  have hInt17 : (2967568666702780837291945658198933059960416660798709944802559217270496578636717444042049585702622443642630233171821069841727137607853614866978608983741252420200881726228715853 : Int) * 1099511627776 ≤ (1549009995619 : Int) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1505322951144494101984956992837366315837937699130610601780225809864138770637047158389894505146267410073222378551875512990513447511609684691197637636328252283811838793793667072 rfl
  have hBridge18 : (rup q11EdgeS004G005082F01AtanPositive.hi) = N3.frac (1549009995619) 1099511627776 := root129_rup_cert (1549009995619 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS004G005082F01AtanValue.lo = N3.frac (1549009995617) (1099511627776) := rfl
  have hBridge20 : q11EdgeS004G005082F01AtanValue.hi = N3.frac (1549009995619) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1549009995617 : Int) * 1099511627776 = (1549009995617 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS004G005082F01AtanPositive.lo) = q11EdgeS004G005082F01AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1549009995619 : Int) * 1099511627776 = (1549009995619 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS004G005082F01AtanPositive.hi) = q11EdgeS004G005082F01AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS004G005082F01 : EV := ⟨⟨((2265455447925 : Rat) / 1099511627776), ((2265455447931 : Rat) / 1099511627776)⟩, ⟨((728324906317 : Rat) / 549755813888), ((1456649812635 : Rat) / 1099511627776)⟩, ⟨((1549009995617 : Rat) / 1099511627776), ((1549009995619 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS004G005082F01AtU_exact : edge q11EdgeS004G005082F01U q11EdgeS004G005082Y = q11EdgeS004G005082F01 := by
  refine q11Edge082_exact q11EdgeS004G005082F01U q11EdgeS004G005082Y q11EdgeS004G005082F01LogArgument q11EdgeS004G005082F01AtanArgument q11EdgeS004G005082F01LogValue q11EdgeS004G005082F01AtanValue q11EdgeS004G005082F01
    q11EdgeS004G005082F01LogArgument_exact q11EdgeS004G005082F01AtanArgument_exact q11EdgeS004G005082F01LogValue_exact q11EdgeS004G005082F01AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G005082F01U = N3.frac (803465477236219995709) (216436121822655205000) := rfl
  have hBridge5 : q11EdgeS004G005082Y = N3.frac (26259119018000000) (43287224364531041) := rfl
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
  have hInt17 : 0 < (216436121822655205000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 216436121822655204999 rfl
  have hInt18 : (0 : Int) * 216436121822655205000 ≤ (803465477236219995709 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 803465477236219995709 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS004G005082F01U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (43287224364531041 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 43287224364531040 rfl
  have hInt22 : (0 : Int) * 43287224364531041 ≤ (26259119018000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 26259119018000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS004G005082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS004G005082F01LogValue.lo = N3.frac (728324906317) (274877906944) := rfl
  have hBridge25 : q11EdgeS004G005082F01LogValue.hi = N3.frac (1456649812635) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (728324906317 : Int) * (549755813888 : Int) = (728324906317 : Int) * 2 * 274877906944 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G005082F01LogValue.lo) = N3.frac (728324906317) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1456649812635 : Int) * (1099511627776 : Int) = (1456649812635 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G005082F01LogValue.hi) = N3.frac (1456649812635) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS004G005082F01AtanValue.lo = N3.frac (1549009995617) (1099511627776) := rfl
  have hBridge37 : q11EdgeS004G005082F01AtanValue.hi = N3.frac (1549009995619) (1099511627776) := rfl
  have hInt38 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((728324906317 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (178569092429 : Int) * 549755813888 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G005082F01LogValue.lo) - (1 : Rat)) = N3.frac (178569092429) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (216436121822655205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (118987016307376130221974487040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (803465477236219995709 : Int) * (178569092429 : Int) * (118987016307376130221974487040000 : Int) = (143474101068105163880338404387161 : Int) * 216436121822655205000 * 549755813888 := rfl
  have hBridge47 : (q11EdgeS004G005082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G005082F01LogValue.lo) - (1 : Rat))) = N3.frac (143474101068105163880338404387161) (118987016307376130221974487040000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (43287224364531041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (371834425960550406943670272 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (26259119018000000 : Int) * (1549009995617 : Int) * (371834425960550406943670272 : Int) = (317778420585769229250828125 : Int) * 43287224364531041 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS004G005082Y * q11EdgeS004G005082F01AtanValue.lo) = N3.frac (317778420585769229250828125) (371834425960550406943670272) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (118987016307376130221974487040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (371834425960550406943670272 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (118987016307376130221974487040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((143474101068105163880338404387161 : Int) * 371834425960550406943670272 + (317778420585769229250828125 : Int) * 118987016307376130221974487040000) * (118987016307376130221974487040000 : Int) = (245163195655551317240603404387161 : Int) * 118987016307376130221974487040000 * 371834425960550406943670272 := rfl
  have hBridge57 : ((q11EdgeS004G005082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G005082F01LogValue.lo) - (1 : Rat))) + (q11EdgeS004G005082Y * q11EdgeS004G005082F01AtanValue.lo)) = N3.frac (245163195655551317240603404387161) (118987016307376130221974487040000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1456649812635 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (357138184859 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G005082F01LogValue.hi) - (1 : Rat)) = N3.frac (357138184859) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (216436121822655205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (237974032614752260443948974080000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (803465477236219995709 : Int) * (357138184859 : Int) * (237974032614752260443948974080000 : Int) = (286948202137013793237913028770031 : Int) * 216436121822655205000 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS004G005082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G005082F01LogValue.hi) - (1 : Rat))) = N3.frac (286948202137013793237913028770031) (237974032614752260443948974080000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (43287224364531041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (371834425960550406943670272 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (26259119018000000 : Int) * (1549009995619 : Int) * (371834425960550406943670272 : Int) = (317778420586179527985484375 : Int) * 43287224364531041 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS004G005082Y * q11EdgeS004G005082F01AtanValue.hi) = N3.frac (317778420586179527985484375) (371834425960550406943670272) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (237974032614752260443948974080000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (371834425960550406943670272 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (237974032614752260443948974080000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((286948202137013793237913028770031 : Int) * 371834425960550406943670272 + (317778420586179527985484375 : Int) * 237974032614752260443948974080000) * (237974032614752260443948974080000 : Int) = (490326391312168691148623028770031 : Int) * 237974032614752260443948974080000 * 371834425960550406943670272 := rfl
  have hBridge77 : ((q11EdgeS004G005082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G005082F01LogValue.hi) - (1 : Rat))) + (q11EdgeS004G005082Y * q11EdgeS004G005082F01AtanValue.hi)) = N3.frac (490326391312168691148623028770031) (237974032614752260443948974080000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (118987016307376130221974487040000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (2265455447925 : Int) * 118987016307376130221974487040000 ≤ (245163195655551317240603404387161 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 115129656440480583049263433383936 rfl
  have hInt80 : (245163195655551317240603404387161 : Int) * 1099511627776 < ((2265455447925 : Int)+1) * 118987016307376130221974487040000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3857359866895547172711053656063 rfl
  have hBridge81 : (rdn ((q11EdgeS004G005082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G005082F01LogValue.lo) - (1 : Rat))) + (q11EdgeS004G005082Y * q11EdgeS004G005082F01AtanValue.lo))) = N3.frac (2265455447925) 1099511627776 := root129_rdn_cert (2265455447925 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (237974032614752260443948974080000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((2265455447931 : Int)-1) * 237974032614752260443948974080000 < (490326391312168691148623028770031 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 212530851499465771465704321581055 rfl
  have hInt84 : (490326391312168691148623028770031 : Int) * 1099511627776 ≤ (2265455447931 : Int) * 237974032614752260443948974080000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 25443181115286488978244652498944 rfl
  have hBridge85 : (rup ((q11EdgeS004G005082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G005082F01LogValue.hi) - (1 : Rat))) + (q11EdgeS004G005082Y * q11EdgeS004G005082F01AtanValue.hi))) = N3.frac (2265455447931) 1099511627776 := root129_rup_cert (2265455447931 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS004G005082F01.g.lo = N3.frac (2265455447925) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (2265455447925 : Int) * 1099511627776 = (2265455447925 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS004G005082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G005082F01LogValue.lo) - (1 : Rat))) + (q11EdgeS004G005082Y * q11EdgeS004G005082F01AtanValue.lo))) = q11EdgeS004G005082F01.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS004G005082F01.g.hi = N3.frac (2265455447931) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (2265455447931 : Int) * 1099511627776 = (2265455447931 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS004G005082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G005082F01LogValue.hi) - (1 : Rat))) + (q11EdgeS004G005082Y * q11EdgeS004G005082F01AtanValue.hi))) = q11EdgeS004G005082F01.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS004G005082F01.l.lo = N3.frac (728324906317) (549755813888) := rfl
  have hInt97 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (728324906317 : Int) * 549755813888 = (728324906317 : Int) * 549755813888 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G005082F01LogValue.lo) = q11EdgeS004G005082F01.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS004G005082F01.l.hi = N3.frac (1456649812635) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1456649812635 : Int) * 1099511627776 = (1456649812635 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G005082F01LogValue.hi) = q11EdgeS004G005082F01.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS004G005082F01.a.lo = N3.frac (1549009995617) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1549009995617 : Int) * 1099511627776 = (1549009995617 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS004G005082F01AtanValue.lo = q11EdgeS004G005082F01.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS004G005082F01.a.hi = N3.frac (1549009995619) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1549009995619 : Int) * 1099511627776 = (1549009995619 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS004G005082F01AtanValue.hi = q11EdgeS004G005082F01.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS004G005082F01_exact : edge (q11EdgeS004G005082X + frequencyEdge 1) q11EdgeS004G005082Y = q11EdgeS004G005082F01 := by
  rw [q11EdgeS004G005082F01U_exact]
  exact q11EdgeS004G005082F01AtU_exact

end Li2Lean.P0.Q11Data
end
