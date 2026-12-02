/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S002G035.Coordinates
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
def q11EdgeS002G035082P03U : Rat := ((2219105590979422064919 : Rat) / 1259861208746875561250)
def q11EdgeS002G035082P03LogArgument : Rat := ((4989071079902992722860365425670197850476561 : Rat) / 1587250265305138358202029083992502501562500)
def q11EdgeS002G035082P03AtanArgument : Rat := ((739701863659807354973 : Rat) / 84748946887500000000)
theorem q11EdgeS002G035082P03U_exact : q11EdgeS002G035082X - pinnedEdge 3 = q11EdgeS002G035082P03U := by
  have hBridge1 : q11EdgeS002G035082X = N3.frac (12026075385784877162801) (5039444834987502245000) := rfl
  have hBridge2 : pinnedEdge 3 = N3.frac (20) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5039444834987502245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1259861208746875561250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12026075385784877162801 : Int) * 32 - (20 : Int) * 5039444834987502245000) * (1259861208746875561250 : Int) = (2219105590979422064919 : Int) * 5039444834987502245000 * 32 := rfl
  have hBridge7 : (q11EdgeS002G035082X - pinnedEdge 3) = N3.frac (2219105590979422064919) (1259861208746875561250) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS002G035082P03U = N3.frac (2219105590979422064919) (1259861208746875561250) := rfl
  have hInt9 : (1259861208746875561250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1259861208746875561250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (2219105590979422064919 : Int) * 1259861208746875561250 = (2219105590979422064919 : Int) * 1259861208746875561250 := rfl
  have hBridge12 : (q11EdgeS002G035082X - pinnedEdge 3) = q11EdgeS002G035082P03U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS002G035082P03LogArgument_exact : q11EdgeS002G035082P03U ^ 2 + q11EdgeS002G035082Y ^ 2 = q11EdgeS002G035082P03LogArgument := by
  have hBridge1 : q11EdgeS002G035082P03U = N3.frac (2219105590979422064919) (1259861208746875561250) := rfl
  have hInt2 : (1259861208746875561250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1259861208746875561250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1587250265305138358202029083992502501562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2219105590979422064919 : Int) * (2219105590979422064919 : Int) * (1587250265305138358202029083992502501562500 : Int) = (4924429623916130059421459175670197850476561 : Int) * 1259861208746875561250 * 1259861208746875561250 := rfl
  have hBridge6 : (q11EdgeS002G035082P03U * q11EdgeS002G035082P03U) = N3.frac (4924429623916130059421459175670197850476561) (1587250265305138358202029083992502501562500) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G035082P03U ^ 2) = (q11EdgeS002G035082P03U * q11EdgeS002G035082P03U) := pow_two q11EdgeS002G035082P03U
  have hBridge8 : (q11EdgeS002G035082P03U ^ 2) = N3.frac (4924429623916130059421459175670197850476561) (1587250265305138358202029083992502501562500) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G035082Y = N3.frac (203397472530000000) (1007888966997500449) := rfl
  have hInt10 : (1007888966997500449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1007888966997500449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1015840169795288549249298613755201601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (203397472530000000 : Int) * (203397472530000000 : Int) * (1015840169795288549249298613755201601 : Int) = (41370531831592104600900000000000000 : Int) * 1007888966997500449 * 1007888966997500449 := rfl
  have hBridge14 : (q11EdgeS002G035082Y * q11EdgeS002G035082Y) = N3.frac (41370531831592104600900000000000000) (1015840169795288549249298613755201601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS002G035082Y ^ 2) = (q11EdgeS002G035082Y * q11EdgeS002G035082Y) := pow_two q11EdgeS002G035082Y
  have hBridge16 : (q11EdgeS002G035082Y ^ 2) = N3.frac (41370531831592104600900000000000000) (1015840169795288549249298613755201601) := hBridge15.trans hBridge14
  have hInt17 : (1587250265305138358202029083992502501562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1015840169795288549249298613755201601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1587250265305138358202029083992502501562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((4924429623916130059421459175670197850476561 : Int) * 1015840169795288549249298613755201601 + (41370531831592104600900000000000000 : Int) * 1587250265305138358202029083992502501562500) * (1587250265305138358202029083992502501562500 : Int) = (4989071079902992722860365425670197850476561 : Int) * 1587250265305138358202029083992502501562500 * 1015840169795288549249298613755201601 := rfl
  have hBridge21 : ((q11EdgeS002G035082P03U ^ 2) + (q11EdgeS002G035082Y ^ 2)) = N3.frac (4989071079902992722860365425670197850476561) (1587250265305138358202029083992502501562500) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS002G035082P03LogArgument = N3.frac (4989071079902992722860365425670197850476561) (1587250265305138358202029083992502501562500) := rfl
  have hInt23 : (1587250265305138358202029083992502501562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1587250265305138358202029083992502501562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4989071079902992722860365425670197850476561 : Int) * 1587250265305138358202029083992502501562500 = (4989071079902992722860365425670197850476561 : Int) * 1587250265305138358202029083992502501562500 := rfl
  have hBridge26 : ((q11EdgeS002G035082P03U ^ 2) + (q11EdgeS002G035082Y ^ 2)) = q11EdgeS002G035082P03LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS002G035082P03AtanArgument_exact : q11EdgeS002G035082P03U / q11EdgeS002G035082Y = q11EdgeS002G035082P03AtanArgument := by
  have hBridge1 : q11EdgeS002G035082P03U = N3.frac (2219105590979422064919) (1259861208746875561250) := rfl
  have hBridge2 : q11EdgeS002G035082Y = N3.frac (203397472530000000) (1007888966997500449) := rfl
  have hInt3 : (1259861208746875561250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1007888966997500449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (84748946887500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (203397472530000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (2219105590979422064919 : Int) * 1007888966997500449 * (84748946887500000000 : Int) = (739701863659807354973 : Int) * 1259861208746875561250 * (203397472530000000 : Int) := rfl
  have hBridge8 : (q11EdgeS002G035082P03U / q11EdgeS002G035082Y) = N3.frac (739701863659807354973) (84748946887500000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS002G035082P03AtanArgument = N3.frac (739701863659807354973) (84748946887500000000) := rfl
  have hInt10 : (84748946887500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (84748946887500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (739701863659807354973 : Int) * 84748946887500000000 = (739701863659807354973 : Int) * 84748946887500000000 := rfl
  have hBridge13 : (q11EdgeS002G035082P03U / q11EdgeS002G035082Y) = q11EdgeS002G035082P03AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS002G035082P03LogK : Int := 2
def q11EdgeS002G035082P03LogDown : Rat := ((864000747717 : Rat) / 1099511627776)
def q11EdgeS002G035082P03LogUp : Rat := ((432000373859 : Rat) / 549755813888)
def q11EdgeS002G035082P03LogY : Rat := ((-235510880059 : Rat) / 1963512375493)
theorem q11EdgeS002G035082P03LogK_exact : logRed q11EdgeS002G035082P03LogArgument = q11EdgeS002G035082P03LogK := by
  have hBridge1 : q11EdgeS002G035082P03LogArgument = N3.frac (4989071079902992722860365425670197850476561) (1587250265305138358202029083992502501562500) := rfl
  have hInt2 : (1587250265305138358202029083992502501562500 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (681798932607093287691256137540169603651041 : Int) * 4989071079902992722860365425670197850476561 + (-2143041592955635432349730266109405246155132 : Int) * 1587250265305138358202029083992502501562500 = 1 := rfl
  have hBridge4 : q11EdgeS002G035082P03LogArgument.num = (4989071079902992722860365425670197850476561 : Int) ∧ q11EdgeS002G035082P03LogArgument.den = (1587250265305138358202029083992502501562500 : Nat) := N3.canonical hInt2 (681798932607093287691256137540169603651041) (-2143041592955635432349730266109405246155132) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 141 ≤ 4989071079902992722860365425670197850476561 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (4989071079902992722860365425670197850476561 : Nat) < 2 ^ (141 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 4989071079902992722860365425670197850476561 = 141 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 140 ≤ 1587250265305138358202029083992502501562500 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (1587250265305138358202029083992502501562500 : Nat) < 2 ^ (140 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 1587250265305138358202029083992502501562500 = 140 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (1587250265305138358202029083992502501562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (3174500530610276716404058167985005003125000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (4989071079902992722860365425670197850476561 : Int) * 1 * (3174500530610276716404058167985005003125000 : Int) = (4989071079902992722860365425670197850476561 : Int) * 1587250265305138358202029083992502501562500 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS002G035082P03LogArgument / pow2z (1 : Int)) = N3.frac (4989071079902992722860365425670197850476561) (3174500530610276716404058167985005003125000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (3174500530610276716404058167985005003125000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3174500530610276716404058167985005003124999 rfl
  have hInt41 : (4 : Int) * 3174500530610276716404058167985005003125000 < (4989071079902992722860365425670197850476561 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2269211117267871302964863605070573538929682 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS002G035082P03LogArgument / pow2z (1 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (141 : Int) - 140 = 1 := rfl
  have he : (Nat.log2 q11EdgeS002G035082P03LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS002G035082P03LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 4989071079902992722860365425670197850476561 : Int) - (Nat.log2 1587250265305138358202029083992502501562500 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS002G035082P03LogArgument (1) he hBridge42
theorem q11EdgeS002G035082P03LogDown_exact : rdn (q11EdgeS002G035082P03LogArgument / pow2z q11EdgeS002G035082P03LogK) = q11EdgeS002G035082P03LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G035082P03LogK = pow2z (2 : Int) := by simp only [q11EdgeS002G035082P03LogK]
  have hBridge8 : pow2z q11EdgeS002G035082P03LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G035082P03LogArgument = N3.frac (4989071079902992722860365425670197850476561) (1587250265305138358202029083992502501562500) := rfl
  have hInt10 : (1587250265305138358202029083992502501562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6349001061220553432808116335970010006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (4989071079902992722860365425670197850476561 : Int) * 1 * (6349001061220553432808116335970010006250000 : Int) = (4989071079902992722860365425670197850476561 : Int) * 1587250265305138358202029083992502501562500 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS002G035082P03LogArgument / pow2z q11EdgeS002G035082P03LogK) = N3.frac (4989071079902992722860365425670197850476561) (6349001061220553432808116335970010006250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (6349001061220553432808116335970010006250000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (864000747717 : Int) * 6349001061220553432808116335970010006250000 ≤ (4989071079902992722860365425670197850476561 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3721030291319202668419346421487999213308336 rfl
  have hInt18 : (4989071079902992722860365425670197850476561 : Int) * 1099511627776 < ((864000747717 : Int)+1) * 6349001061220553432808116335970010006250000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2627970769901350764388769914482010792941663 rfl
  have hBridge19 : (rdn (q11EdgeS002G035082P03LogArgument / pow2z q11EdgeS002G035082P03LogK)) = N3.frac (864000747717) 1099511627776 := root129_rdn_cert (864000747717 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G035082P03LogDown = N3.frac (864000747717) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (864000747717 : Int) * 1099511627776 = (864000747717 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS002G035082P03LogArgument / pow2z q11EdgeS002G035082P03LogK)) = q11EdgeS002G035082P03LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G035082P03LogUp_exact : rup (q11EdgeS002G035082P03LogArgument / pow2z q11EdgeS002G035082P03LogK) = q11EdgeS002G035082P03LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G035082P03LogK = pow2z (2 : Int) := by simp only [q11EdgeS002G035082P03LogK]
  have hBridge8 : pow2z q11EdgeS002G035082P03LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G035082P03LogArgument = N3.frac (4989071079902992722860365425670197850476561) (1587250265305138358202029083992502501562500) := rfl
  have hInt10 : (1587250265305138358202029083992502501562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6349001061220553432808116335970010006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (4989071079902992722860365425670197850476561 : Int) * 1 * (6349001061220553432808116335970010006250000 : Int) = (4989071079902992722860365425670197850476561 : Int) * 1587250265305138358202029083992502501562500 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS002G035082P03LogArgument / pow2z q11EdgeS002G035082P03LogK) = N3.frac (4989071079902992722860365425670197850476561) (6349001061220553432808116335970010006250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (6349001061220553432808116335970010006250000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((864000747718 : Int)-1) * 6349001061220553432808116335970010006250000 < (4989071079902992722860365425670197850476561 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3721030291319202668419346421487999213308335 rfl
  have hInt18 : (4989071079902992722860365425670197850476561 : Int) * 1099511627776 ≤ (864000747718 : Int) * 6349001061220553432808116335970010006250000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2627970769901350764388769914482010792941664 rfl
  have hBridge19 : (rup (q11EdgeS002G035082P03LogArgument / pow2z q11EdgeS002G035082P03LogK)) = N3.frac (864000747718) 1099511627776 := root129_rup_cert (864000747718 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G035082P03LogUp = N3.frac (432000373859) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (864000747718 : Int) * 549755813888 = (432000373859 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS002G035082P03LogArgument / pow2z q11EdgeS002G035082P03LogK)) = q11EdgeS002G035082P03LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G035082P03LogY_exact : logCoordinate q11EdgeS002G035082P03LogDown = q11EdgeS002G035082P03LogY := by
  have hBridge1 : q11EdgeS002G035082P03LogDown = N3.frac (864000747717) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((864000747717 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-235510880059 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS002G035082P03LogDown - (1 : Rat)) = N3.frac (-235510880059) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((864000747717 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1963512375493 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS002G035082P03LogDown + (1 : Rat)) = N3.frac (1963512375493) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1963512375493 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1963512375493 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-235510880059 : Int) * 1099511627776 * (1963512375493 : Int) = (-235510880059 : Int) * 1099511627776 * (1963512375493 : Int) := rfl
  have hBridge19 : ((q11EdgeS002G035082P03LogDown - (1 : Rat)) / (q11EdgeS002G035082P03LogDown + (1 : Rat))) = N3.frac (-235510880059) (1963512375493) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS002G035082P03LogDown = ((q11EdgeS002G035082P03LogDown - (1 : Rat)) / (q11EdgeS002G035082P03LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS002G035082P03LogDown = N3.frac (-235510880059) (1963512375493) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS002G035082P03LogY = N3.frac (-235510880059) (1963512375493) := rfl
  have hInt23 : (1963512375493 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1963512375493 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-235510880059 : Int) * 1963512375493 = (-235510880059 : Int) * 1963512375493 := rfl
  have hBridge26 : logCoordinate q11EdgeS002G035082P03LogDown = q11EdgeS002G035082P03LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS002G035082P03LogH0 : Rat := ((423679434361468852753281738989141290320109991427407886360714331303768388262647257375017152427019906952105689073170662652305556 : Rat) / 421639828005118556574605488556562929185224034721956127861846708420532538819855269286739280145010459072229122632501511422923255)
def q11EdgeS002G035082P03LogH1 : Rat := ((36772605794104788647231836437001907024859356273635169555827767277250096446041225010776154106557133221 : Rat) / 109363988812089142740208712993611633868382207228002516371946373917650121209336534817472128061308436495)
def q11EdgeS002G035082P03LogH2 : Rat := ((5732276377553895904637291066920726787649022543309826009909169876566182396576 : Rat) / 28366585067351756941078446119365170261140570645583983134736328383296679841255)
def q11EdgeS002G035082P03LogH3 : Rat := ((1488191692083591514558713214865610213383544331952255 : Rat) / 10300725311621938707145264520050867905069626361265893)
def q11EdgeS002G035082P03LogH4 : Rat := ((42908377707491284251514868 : Rat) / 381682704022702218872311851)
def q11EdgeS002G035082P03LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G035082P03LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G035082P03LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G035082P03LogP1 : Rat := ((55465374626164683843481 : Rat) / 3855380848714163826993049)
def q11EdgeS002G035082P03LogP2 : Rat := ((3076407782420793142023073546594515674506197361 : Rat) / 14863961488631946186356803059236461623477094316401)
def q11EdgeS002G035082P03LogP3 : Rat := ((170634110154817823452085313998896084451153236966470941734163419253641 : Rat) / 57306232459296478668845345695687212648768829587038349767144097744033696649)
def q11EdgeS002G035082P03LogP4 : Rat := ((9464284843739222117641096232977065783481400827056400061894924955421783018760108396283364321 : Rat) / 220937351135533621697391339381033603774509509551520235094841159429596204463306130944388137497592801)
def q11EdgeS002G035082P03LogP5 : Rat := ((524940104426728440208654396573392628608006953188098957913009180238377967510041520041224301493727242437963663841401 : Rat) / 851797632333572841564859572841541271081260676205971975478478198829358664282535897548968242717192846610563884106063659440249)
def q11EdgeS002G035082P03LogP6 : Rat := ((29115999548326503057735968854985406157156905656169593925387449883635675160781002481371735427027033198418386711235796062559448581491756881 : Rat) / 3284004278678925337713060422715613271764651702583049656613029427254397849808241361962343478915103954241482157040306507899111262324203655176153829201)
theorem q11EdgeS002G035082P03LogH6_exact : hsum (q11EdgeS002G035082P03LogY ^ 2) 6 0 = q11EdgeS002G035082P03LogH6 := by
  have hBridge1 : q11EdgeS002G035082P03LogY = N3.frac (-235510880059) (1963512375493) := rfl
  have hInt2 : (1963512375493 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1963512375493 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3855380848714163826993049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-235510880059 : Int) * (-235510880059 : Int) * (3855380848714163826993049 : Int) = (55465374626164683843481 : Int) * 1963512375493 * 1963512375493 := rfl
  have hBridge6 : (q11EdgeS002G035082P03LogY * q11EdgeS002G035082P03LogY) = N3.frac (55465374626164683843481) (3855380848714163826993049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G035082P03LogY ^ 2) = (q11EdgeS002G035082P03LogY * q11EdgeS002G035082P03LogY) := pow_two q11EdgeS002G035082P03LogY
  have hBridge8 : (q11EdgeS002G035082P03LogY ^ 2) = N3.frac (55465374626164683843481) (3855380848714163826993049) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G035082P03LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS002G035082P03LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS002G035082P03LogH5_exact : hsum (q11EdgeS002G035082P03LogY ^ 2) 5 1 = q11EdgeS002G035082P03LogH5 := by
  have hBridge1 : q11EdgeS002G035082P03LogY = N3.frac (-235510880059) (1963512375493) := rfl
  have hInt2 : (1963512375493 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1963512375493 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3855380848714163826993049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-235510880059 : Int) * (-235510880059 : Int) * (3855380848714163826993049 : Int) = (55465374626164683843481 : Int) * 1963512375493 * 1963512375493 := rfl
  have hBridge6 : (q11EdgeS002G035082P03LogY * q11EdgeS002G035082P03LogY) = N3.frac (55465374626164683843481) (3855380848714163826993049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G035082P03LogY ^ 2) = (q11EdgeS002G035082P03LogY * q11EdgeS002G035082P03LogY) := pow_two q11EdgeS002G035082P03LogY
  have hBridge8 : (q11EdgeS002G035082P03LogY ^ 2) = N3.frac (55465374626164683843481) (3855380848714163826993049) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G035082P03LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G035082P03LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (3855380848714163826993049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (55465374626164683843481 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3855380848714163826993049 * 1 := rfl
  have hBridge23 : ((q11EdgeS002G035082P03LogY ^ 2) * q11EdgeS002G035082P03LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G035082P03LogY ^ 2) * q11EdgeS002G035082P03LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G035082P03LogY ^ 2) * q11EdgeS002G035082P03LogH6)) = q11EdgeS002G035082P03LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G035082P03LogY ^ 2) 5 0 q11EdgeS002G035082P03LogH6 q11EdgeS002G035082P03LogH5 q11EdgeS002G035082P03LogH6_exact hBridge32
theorem q11EdgeS002G035082P03LogH4_exact : hsum (q11EdgeS002G035082P03LogY ^ 2) 4 2 = q11EdgeS002G035082P03LogH4 := by
  have hBridge1 : q11EdgeS002G035082P03LogY = N3.frac (-235510880059) (1963512375493) := rfl
  have hInt2 : (1963512375493 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1963512375493 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3855380848714163826993049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-235510880059 : Int) * (-235510880059 : Int) * (3855380848714163826993049 : Int) = (55465374626164683843481 : Int) * 1963512375493 * 1963512375493 := rfl
  have hBridge6 : (q11EdgeS002G035082P03LogY * q11EdgeS002G035082P03LogY) = N3.frac (55465374626164683843481) (3855380848714163826993049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G035082P03LogY ^ 2) = (q11EdgeS002G035082P03LogY * q11EdgeS002G035082P03LogY) := pow_two q11EdgeS002G035082P03LogY
  have hBridge8 : (q11EdgeS002G035082P03LogY ^ 2) = N3.frac (55465374626164683843481) (3855380848714163826993049) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G035082P03LogH4 = N3.frac (42908377707491284251514868) (381682704022702218872311851) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G035082P03LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (3855380848714163826993049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (42409189335855802096923539 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (55465374626164683843481 : Int) * (1 : Int) * (42409189335855802096923539 : Int) = (55465374626164683843481 : Int) * 3855380848714163826993049 * 11 := rfl
  have hBridge23 : ((q11EdgeS002G035082P03LogY ^ 2) * q11EdgeS002G035082P03LogH5) = N3.frac (55465374626164683843481) (42409189335855802096923539) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (42409189335855802096923539 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (381682704022702218872311851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 42409189335855802096923539 + (55465374626164683843481 : Int) * 9) * (381682704022702218872311851 : Int) = (42908377707491284251514868 : Int) * 9 * 42409189335855802096923539 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G035082P03LogY ^ 2) * q11EdgeS002G035082P03LogH5)) = N3.frac (42908377707491284251514868) (381682704022702218872311851) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (381682704022702218872311851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (381682704022702218872311851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (42908377707491284251514868 : Int) * 381682704022702218872311851 = (42908377707491284251514868 : Int) * 381682704022702218872311851 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G035082P03LogY ^ 2) * q11EdgeS002G035082P03LogH5)) = q11EdgeS002G035082P03LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G035082P03LogY ^ 2) 4 1 q11EdgeS002G035082P03LogH5 q11EdgeS002G035082P03LogH4 q11EdgeS002G035082P03LogH5_exact hBridge32
theorem q11EdgeS002G035082P03LogH3_exact : hsum (q11EdgeS002G035082P03LogY ^ 2) 3 3 = q11EdgeS002G035082P03LogH3 := by
  have hBridge1 : q11EdgeS002G035082P03LogY = N3.frac (-235510880059) (1963512375493) := rfl
  have hInt2 : (1963512375493 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1963512375493 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3855380848714163826993049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-235510880059 : Int) * (-235510880059 : Int) * (3855380848714163826993049 : Int) = (55465374626164683843481 : Int) * 1963512375493 * 1963512375493 := rfl
  have hBridge6 : (q11EdgeS002G035082P03LogY * q11EdgeS002G035082P03LogY) = N3.frac (55465374626164683843481) (3855380848714163826993049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G035082P03LogY ^ 2) = (q11EdgeS002G035082P03LogY * q11EdgeS002G035082P03LogY) := pow_two q11EdgeS002G035082P03LogY
  have hBridge8 : (q11EdgeS002G035082P03LogY ^ 2) = N3.frac (55465374626164683843481) (3855380848714163826993049) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G035082P03LogH3 = N3.frac (1488191692083591514558713214865610213383544331952255) (10300725311621938707145264520050867905069626361265893) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G035082P03LogH4 = N3.frac (42908377707491284251514868) (381682704022702218872311851) := rfl
  have hInt19 : (3855380848714163826993049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (381682704022702218872311851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1471532187374562672449323502864409700724232337323699 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (55465374626164683843481 : Int) * (42908377707491284251514868 : Int) * (1471532187374562672449323502864409700724232337323699 : Int) = (2379929244146977444198530285885787522758856375508 : Int) * 3855380848714163826993049 * 381682704022702218872311851 := rfl
  have hBridge23 : ((q11EdgeS002G035082P03LogY ^ 2) * q11EdgeS002G035082P03LogH4) = N3.frac (2379929244146977444198530285885787522758856375508) (1471532187374562672449323502864409700724232337323699) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1471532187374562672449323502864409700724232337323699 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (10300725311621938707145264520050867905069626361265893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1471532187374562672449323502864409700724232337323699 + (2379929244146977444198530285885787522758856375508 : Int) * 7) * (10300725311621938707145264520050867905069626361265893 : Int) = (1488191692083591514558713214865610213383544331952255 : Int) * 7 * 1471532187374562672449323502864409700724232337323699 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G035082P03LogY ^ 2) * q11EdgeS002G035082P03LogH4)) = N3.frac (1488191692083591514558713214865610213383544331952255) (10300725311621938707145264520050867905069626361265893) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (10300725311621938707145264520050867905069626361265893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (10300725311621938707145264520050867905069626361265893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1488191692083591514558713214865610213383544331952255 : Int) * 10300725311621938707145264520050867905069626361265893 = (1488191692083591514558713214865610213383544331952255 : Int) * 10300725311621938707145264520050867905069626361265893 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G035082P03LogY ^ 2) * q11EdgeS002G035082P03LogH4)) = q11EdgeS002G035082P03LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G035082P03LogY ^ 2) 3 2 q11EdgeS002G035082P03LogH4 q11EdgeS002G035082P03LogH3 q11EdgeS002G035082P03LogH4_exact hBridge32
theorem q11EdgeS002G035082P03LogH2_exact : hsum (q11EdgeS002G035082P03LogY ^ 2) 2 4 = q11EdgeS002G035082P03LogH2 := by
  have hBridge1 : q11EdgeS002G035082P03LogY = N3.frac (-235510880059) (1963512375493) := rfl
  have hInt2 : (1963512375493 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1963512375493 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3855380848714163826993049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-235510880059 : Int) * (-235510880059 : Int) * (3855380848714163826993049 : Int) = (55465374626164683843481 : Int) * 1963512375493 * 1963512375493 := rfl
  have hBridge6 : (q11EdgeS002G035082P03LogY * q11EdgeS002G035082P03LogY) = N3.frac (55465374626164683843481) (3855380848714163826993049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G035082P03LogY ^ 2) = (q11EdgeS002G035082P03LogY * q11EdgeS002G035082P03LogY) := pow_two q11EdgeS002G035082P03LogY
  have hBridge8 : (q11EdgeS002G035082P03LogY ^ 2) = N3.frac (55465374626164683843481) (3855380848714163826993049) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G035082P03LogH2 = N3.frac (5732276377553895904637291066920726787649022543309826009909169876566182396576) (28366585067351756941078446119365170261140570645583983134736328383296679841255) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G035082P03LogH3 = N3.frac (1488191692083591514558713214865610213383544331952255) (10300725311621938707145264520050867905069626361265893) := rfl
  have hInt19 : (3855380848714163826993049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (10300725311621938707145264520050867905069626361265893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (5673317013470351388215689223873034052228114129116796626947265676659335968251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (55465374626164683843481 : Int) * (1488191692083591514558713214865610213383544331952255 : Int) * (5673317013470351388215689223873034052228114129116796626947265676659335968251 : Int) = (11791872816708903284320368609538547084181682838605876592380839981369285665 : Int) * 3855380848714163826993049 * 10300725311621938707145264520050867905069626361265893 := rfl
  have hBridge23 : ((q11EdgeS002G035082P03LogY ^ 2) * q11EdgeS002G035082P03LogH3) = N3.frac (11791872816708903284320368609538547084181682838605876592380839981369285665) (5673317013470351388215689223873034052228114129116796626947265676659335968251) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (5673317013470351388215689223873034052228114129116796626947265676659335968251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (28366585067351756941078446119365170261140570645583983134736328383296679841255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 5673317013470351388215689223873034052228114129116796626947265676659335968251 + (11791872816708903284320368609538547084181682838605876592380839981369285665 : Int) * 5) * (28366585067351756941078446119365170261140570645583983134736328383296679841255 : Int) = (5732276377553895904637291066920726787649022543309826009909169876566182396576 : Int) * 5 * 5673317013470351388215689223873034052228114129116796626947265676659335968251 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G035082P03LogY ^ 2) * q11EdgeS002G035082P03LogH3)) = N3.frac (5732276377553895904637291066920726787649022543309826009909169876566182396576) (28366585067351756941078446119365170261140570645583983134736328383296679841255) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (28366585067351756941078446119365170261140570645583983134736328383296679841255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (28366585067351756941078446119365170261140570645583983134736328383296679841255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (5732276377553895904637291066920726787649022543309826009909169876566182396576 : Int) * 28366585067351756941078446119365170261140570645583983134736328383296679841255 = (5732276377553895904637291066920726787649022543309826009909169876566182396576 : Int) * 28366585067351756941078446119365170261140570645583983134736328383296679841255 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G035082P03LogY ^ 2) * q11EdgeS002G035082P03LogH3)) = q11EdgeS002G035082P03LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G035082P03LogY ^ 2) 2 3 q11EdgeS002G035082P03LogH3 q11EdgeS002G035082P03LogH2 q11EdgeS002G035082P03LogH3_exact hBridge32
theorem q11EdgeS002G035082P03LogH1_exact : hsum (q11EdgeS002G035082P03LogY ^ 2) 1 5 = q11EdgeS002G035082P03LogH1 := by
  have hBridge1 : q11EdgeS002G035082P03LogY = N3.frac (-235510880059) (1963512375493) := rfl
  have hInt2 : (1963512375493 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1963512375493 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3855380848714163826993049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-235510880059 : Int) * (-235510880059 : Int) * (3855380848714163826993049 : Int) = (55465374626164683843481 : Int) * 1963512375493 * 1963512375493 := rfl
  have hBridge6 : (q11EdgeS002G035082P03LogY * q11EdgeS002G035082P03LogY) = N3.frac (55465374626164683843481) (3855380848714163826993049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G035082P03LogY ^ 2) = (q11EdgeS002G035082P03LogY * q11EdgeS002G035082P03LogY) := pow_two q11EdgeS002G035082P03LogY
  have hBridge8 : (q11EdgeS002G035082P03LogY ^ 2) = N3.frac (55465374626164683843481) (3855380848714163826993049) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G035082P03LogH1 = N3.frac (36772605794104788647231836437001907024859356273635169555827767277250096446041225010776154106557133221) (109363988812089142740208712993611633868382207228002516371946373917650121209336534817472128061308436495) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G035082P03LogH2 = N3.frac (5732276377553895904637291066920726787649022543309826009909169876566182396576) (28366585067351756941078446119365170261140570645583983134736328383296679841255) := rfl
  have hInt19 : (3855380848714163826993049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (28366585067351756941078446119365170261140570645583983134736328383296679841255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (109363988812089142740208712993611633868382207228002516371946373917650121209336534817472128061308436495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (55465374626164683843481 : Int) * (5732276377553895904637291066920726787649022543309826009909169876566182396576 : Int) * (109363988812089142740208712993611633868382207228002516371946373917650121209336534817472128061308436495 : Int) = (317942856741741067162265439131362402065287197634330765178975971366722709595713404952111419454321056 : Int) * 3855380848714163826993049 * 28366585067351756941078446119365170261140570645583983134736328383296679841255 := rfl
  have hBridge23 : ((q11EdgeS002G035082P03LogY ^ 2) * q11EdgeS002G035082P03LogH2) = N3.frac (317942856741741067162265439131362402065287197634330765178975971366722709595713404952111419454321056) (109363988812089142740208712993611633868382207228002516371946373917650121209336534817472128061308436495) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (109363988812089142740208712993611633868382207228002516371946373917650121209336534817472128061308436495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (109363988812089142740208712993611633868382207228002516371946373917650121209336534817472128061308436495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 109363988812089142740208712993611633868382207228002516371946373917650121209336534817472128061308436495 + (317942856741741067162265439131362402065287197634330765178975971366722709595713404952111419454321056 : Int) * 3) * (109363988812089142740208712993611633868382207228002516371946373917650121209336534817472128061308436495 : Int) = (36772605794104788647231836437001907024859356273635169555827767277250096446041225010776154106557133221 : Int) * 3 * 109363988812089142740208712993611633868382207228002516371946373917650121209336534817472128061308436495 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G035082P03LogY ^ 2) * q11EdgeS002G035082P03LogH2)) = N3.frac (36772605794104788647231836437001907024859356273635169555827767277250096446041225010776154106557133221) (109363988812089142740208712993611633868382207228002516371946373917650121209336534817472128061308436495) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (109363988812089142740208712993611633868382207228002516371946373917650121209336534817472128061308436495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (109363988812089142740208712993611633868382207228002516371946373917650121209336534817472128061308436495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (36772605794104788647231836437001907024859356273635169555827767277250096446041225010776154106557133221 : Int) * 109363988812089142740208712993611633868382207228002516371946373917650121209336534817472128061308436495 = (36772605794104788647231836437001907024859356273635169555827767277250096446041225010776154106557133221 : Int) * 109363988812089142740208712993611633868382207228002516371946373917650121209336534817472128061308436495 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G035082P03LogY ^ 2) * q11EdgeS002G035082P03LogH2)) = q11EdgeS002G035082P03LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G035082P03LogY ^ 2) 1 4 q11EdgeS002G035082P03LogH2 q11EdgeS002G035082P03LogH1 q11EdgeS002G035082P03LogH2_exact hBridge32
theorem q11EdgeS002G035082P03LogH0_exact : hsum (q11EdgeS002G035082P03LogY ^ 2) 0 6 = q11EdgeS002G035082P03LogH0 := by
  have hBridge1 : q11EdgeS002G035082P03LogY = N3.frac (-235510880059) (1963512375493) := rfl
  have hInt2 : (1963512375493 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1963512375493 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3855380848714163826993049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-235510880059 : Int) * (-235510880059 : Int) * (3855380848714163826993049 : Int) = (55465374626164683843481 : Int) * 1963512375493 * 1963512375493 := rfl
  have hBridge6 : (q11EdgeS002G035082P03LogY * q11EdgeS002G035082P03LogY) = N3.frac (55465374626164683843481) (3855380848714163826993049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G035082P03LogY ^ 2) = (q11EdgeS002G035082P03LogY * q11EdgeS002G035082P03LogY) := pow_two q11EdgeS002G035082P03LogY
  have hBridge8 : (q11EdgeS002G035082P03LogY ^ 2) = N3.frac (55465374626164683843481) (3855380848714163826993049) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G035082P03LogH0 = N3.frac (423679434361468852753281738989141290320109991427407886360714331303768388262647257375017152427019906952105689073170662652305556) (421639828005118556574605488556562929185224034721956127861846708420532538819855269286739280145010459072229122632501511422923255) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G035082P03LogH1 = N3.frac (36772605794104788647231836437001907024859356273635169555827767277250096446041225010776154106557133221) (109363988812089142740208712993611633868382207228002516371946373917650121209336534817472128061308436495) := rfl
  have hInt19 : (3855380848714163826993049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (109363988812089142740208712993611633868382207228002516371946373917650121209336534817472128061308436495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (421639828005118556574605488556562929185224034721956127861846708420532538819855269286739280145010459072229122632501511422923255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (55465374626164683843481 : Int) * (36772605794104788647231836437001907024859356273635169555827767277250096446041225010776154106557133221 : Int) * (421639828005118556574605488556562929185224034721956127861846708420532538819855269286739280145010459072229122632501511422923255 : Int) = (2039606356350296178676250432578361134885956705451758498867622883235849442791988088277872282009447879876566440669151229382301 : Int) * 3855380848714163826993049 * 109363988812089142740208712993611633868382207228002516371946373917650121209336534817472128061308436495 := rfl
  have hBridge23 : ((q11EdgeS002G035082P03LogY ^ 2) * q11EdgeS002G035082P03LogH1) = N3.frac (2039606356350296178676250432578361134885956705451758498867622883235849442791988088277872282009447879876566440669151229382301) (421639828005118556574605488556562929185224034721956127861846708420532538819855269286739280145010459072229122632501511422923255) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (421639828005118556574605488556562929185224034721956127861846708420532538819855269286739280145010459072229122632501511422923255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (421639828005118556574605488556562929185224034721956127861846708420532538819855269286739280145010459072229122632501511422923255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 421639828005118556574605488556562929185224034721956127861846708420532538819855269286739280145010459072229122632501511422923255 + (2039606356350296178676250432578361134885956705451758498867622883235849442791988088277872282009447879876566440669151229382301 : Int) * 1) * (421639828005118556574605488556562929185224034721956127861846708420532538819855269286739280145010459072229122632501511422923255 : Int) = (423679434361468852753281738989141290320109991427407886360714331303768388262647257375017152427019906952105689073170662652305556 : Int) * 1 * 421639828005118556574605488556562929185224034721956127861846708420532538819855269286739280145010459072229122632501511422923255 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G035082P03LogY ^ 2) * q11EdgeS002G035082P03LogH1)) = N3.frac (423679434361468852753281738989141290320109991427407886360714331303768388262647257375017152427019906952105689073170662652305556) (421639828005118556574605488556562929185224034721956127861846708420532538819855269286739280145010459072229122632501511422923255) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (421639828005118556574605488556562929185224034721956127861846708420532538819855269286739280145010459072229122632501511422923255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (421639828005118556574605488556562929185224034721956127861846708420532538819855269286739280145010459072229122632501511422923255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (423679434361468852753281738989141290320109991427407886360714331303768388262647257375017152427019906952105689073170662652305556 : Int) * 421639828005118556574605488556562929185224034721956127861846708420532538819855269286739280145010459072229122632501511422923255 = (423679434361468852753281738989141290320109991427407886360714331303768388262647257375017152427019906952105689073170662652305556 : Int) * 421639828005118556574605488556562929185224034721956127861846708420532538819855269286739280145010459072229122632501511422923255 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G035082P03LogY ^ 2) * q11EdgeS002G035082P03LogH1)) = q11EdgeS002G035082P03LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G035082P03LogY ^ 2) 0 5 q11EdgeS002G035082P03LogH1 q11EdgeS002G035082P03LogH0 q11EdgeS002G035082P03LogH1_exact hBridge32
theorem q11EdgeS002G035082P03LogP0_exact : (q11EdgeS002G035082P03LogY ^ 2) ^ (0 : Nat) = q11EdgeS002G035082P03LogP0 := by
  have hBridge1 : q11EdgeS002G035082P03LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G035082P03LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS002G035082P03LogP1_exact : (q11EdgeS002G035082P03LogY ^ 2) ^ (1 : Nat) = q11EdgeS002G035082P03LogP1 := by
  have hBridge1 : q11EdgeS002G035082P03LogP1 = N3.frac (55465374626164683843481) (3855380848714163826993049) := rfl
  have hBridge2 : q11EdgeS002G035082P03LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G035082P03LogY = N3.frac (-235510880059) (1963512375493) := rfl
  have hInt4 : (1963512375493 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1963512375493 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3855380848714163826993049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-235510880059 : Int) * (-235510880059 : Int) * (3855380848714163826993049 : Int) = (55465374626164683843481 : Int) * 1963512375493 * 1963512375493 := rfl
  have hBridge8 : (q11EdgeS002G035082P03LogY * q11EdgeS002G035082P03LogY) = N3.frac (55465374626164683843481) (3855380848714163826993049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G035082P03LogY ^ 2) = (q11EdgeS002G035082P03LogY * q11EdgeS002G035082P03LogY) := pow_two q11EdgeS002G035082P03LogY
  have hBridge10 : (q11EdgeS002G035082P03LogY ^ 2) = N3.frac (55465374626164683843481) (3855380848714163826993049) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3855380848714163826993049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3855380848714163826993049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (55465374626164683843481 : Int) * (3855380848714163826993049 : Int) = (55465374626164683843481 : Int) * 1 * 3855380848714163826993049 := rfl
  have hBridge15 : (q11EdgeS002G035082P03LogP0 * (q11EdgeS002G035082P03LogY ^ 2)) = N3.frac (55465374626164683843481) (3855380848714163826993049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3855380848714163826993049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3855380848714163826993049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (55465374626164683843481 : Int) * 3855380848714163826993049 = (55465374626164683843481 : Int) * 3855380848714163826993049 := rfl
  have hBridge19 : (q11EdgeS002G035082P03LogP0 * (q11EdgeS002G035082P03LogY ^ 2)) = q11EdgeS002G035082P03LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G035082P03LogY ^ 2) 0 q11EdgeS002G035082P03LogP0 q11EdgeS002G035082P03LogP1 q11EdgeS002G035082P03LogP0_exact hBridge19
theorem q11EdgeS002G035082P03LogP2_exact : (q11EdgeS002G035082P03LogY ^ 2) ^ (2 : Nat) = q11EdgeS002G035082P03LogP2 := by
  have hBridge1 : q11EdgeS002G035082P03LogP2 = N3.frac (3076407782420793142023073546594515674506197361) (14863961488631946186356803059236461623477094316401) := rfl
  have hBridge2 : q11EdgeS002G035082P03LogP1 = N3.frac (55465374626164683843481) (3855380848714163826993049) := rfl
  have hBridge3 : q11EdgeS002G035082P03LogY = N3.frac (-235510880059) (1963512375493) := rfl
  have hInt4 : (1963512375493 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1963512375493 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3855380848714163826993049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-235510880059 : Int) * (-235510880059 : Int) * (3855380848714163826993049 : Int) = (55465374626164683843481 : Int) * 1963512375493 * 1963512375493 := rfl
  have hBridge8 : (q11EdgeS002G035082P03LogY * q11EdgeS002G035082P03LogY) = N3.frac (55465374626164683843481) (3855380848714163826993049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G035082P03LogY ^ 2) = (q11EdgeS002G035082P03LogY * q11EdgeS002G035082P03LogY) := pow_two q11EdgeS002G035082P03LogY
  have hBridge10 : (q11EdgeS002G035082P03LogY ^ 2) = N3.frac (55465374626164683843481) (3855380848714163826993049) := hBridge9.trans hBridge8
  have hInt11 : (3855380848714163826993049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3855380848714163826993049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (14863961488631946186356803059236461623477094316401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (55465374626164683843481 : Int) * (55465374626164683843481 : Int) * (14863961488631946186356803059236461623477094316401 : Int) = (3076407782420793142023073546594515674506197361 : Int) * 3855380848714163826993049 * 3855380848714163826993049 := rfl
  have hBridge15 : (q11EdgeS002G035082P03LogP1 * (q11EdgeS002G035082P03LogY ^ 2)) = N3.frac (3076407782420793142023073546594515674506197361) (14863961488631946186356803059236461623477094316401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (14863961488631946186356803059236461623477094316401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (14863961488631946186356803059236461623477094316401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3076407782420793142023073546594515674506197361 : Int) * 14863961488631946186356803059236461623477094316401 = (3076407782420793142023073546594515674506197361 : Int) * 14863961488631946186356803059236461623477094316401 := rfl
  have hBridge19 : (q11EdgeS002G035082P03LogP1 * (q11EdgeS002G035082P03LogY ^ 2)) = q11EdgeS002G035082P03LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G035082P03LogY ^ 2) 1 q11EdgeS002G035082P03LogP1 q11EdgeS002G035082P03LogP2 q11EdgeS002G035082P03LogP1_exact hBridge19
theorem q11EdgeS002G035082P03LogP3_exact : (q11EdgeS002G035082P03LogY ^ 2) ^ (3 : Nat) = q11EdgeS002G035082P03LogP3 := by
  have hBridge1 : q11EdgeS002G035082P03LogP3 = N3.frac (170634110154817823452085313998896084451153236966470941734163419253641) (57306232459296478668845345695687212648768829587038349767144097744033696649) := rfl
  have hBridge2 : q11EdgeS002G035082P03LogP2 = N3.frac (3076407782420793142023073546594515674506197361) (14863961488631946186356803059236461623477094316401) := rfl
  have hBridge3 : q11EdgeS002G035082P03LogY = N3.frac (-235510880059) (1963512375493) := rfl
  have hInt4 : (1963512375493 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1963512375493 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3855380848714163826993049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-235510880059 : Int) * (-235510880059 : Int) * (3855380848714163826993049 : Int) = (55465374626164683843481 : Int) * 1963512375493 * 1963512375493 := rfl
  have hBridge8 : (q11EdgeS002G035082P03LogY * q11EdgeS002G035082P03LogY) = N3.frac (55465374626164683843481) (3855380848714163826993049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G035082P03LogY ^ 2) = (q11EdgeS002G035082P03LogY * q11EdgeS002G035082P03LogY) := pow_two q11EdgeS002G035082P03LogY
  have hBridge10 : (q11EdgeS002G035082P03LogY ^ 2) = N3.frac (55465374626164683843481) (3855380848714163826993049) := hBridge9.trans hBridge8
  have hInt11 : (14863961488631946186356803059236461623477094316401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3855380848714163826993049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (57306232459296478668845345695687212648768829587038349767144097744033696649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3076407782420793142023073546594515674506197361 : Int) * (55465374626164683843481 : Int) * (57306232459296478668845345695687212648768829587038349767144097744033696649 : Int) = (170634110154817823452085313998896084451153236966470941734163419253641 : Int) * 14863961488631946186356803059236461623477094316401 * 3855380848714163826993049 := rfl
  have hBridge15 : (q11EdgeS002G035082P03LogP2 * (q11EdgeS002G035082P03LogY ^ 2)) = N3.frac (170634110154817823452085313998896084451153236966470941734163419253641) (57306232459296478668845345695687212648768829587038349767144097744033696649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (57306232459296478668845345695687212648768829587038349767144097744033696649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (57306232459296478668845345695687212648768829587038349767144097744033696649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (170634110154817823452085313998896084451153236966470941734163419253641 : Int) * 57306232459296478668845345695687212648768829587038349767144097744033696649 = (170634110154817823452085313998896084451153236966470941734163419253641 : Int) * 57306232459296478668845345695687212648768829587038349767144097744033696649 := rfl
  have hBridge19 : (q11EdgeS002G035082P03LogP2 * (q11EdgeS002G035082P03LogY ^ 2)) = q11EdgeS002G035082P03LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G035082P03LogY ^ 2) 2 q11EdgeS002G035082P03LogP2 q11EdgeS002G035082P03LogP3 q11EdgeS002G035082P03LogP2_exact hBridge19
theorem q11EdgeS002G035082P03LogP4_exact : (q11EdgeS002G035082P03LogY ^ 2) ^ (4 : Nat) = q11EdgeS002G035082P03LogP4 := by
  have hBridge1 : q11EdgeS002G035082P03LogP4 = N3.frac (9464284843739222117641096232977065783481400827056400061894924955421783018760108396283364321) (220937351135533621697391339381033603774509509551520235094841159429596204463306130944388137497592801) := rfl
  have hBridge2 : q11EdgeS002G035082P03LogP3 = N3.frac (170634110154817823452085313998896084451153236966470941734163419253641) (57306232459296478668845345695687212648768829587038349767144097744033696649) := rfl
  have hBridge3 : q11EdgeS002G035082P03LogY = N3.frac (-235510880059) (1963512375493) := rfl
  have hInt4 : (1963512375493 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1963512375493 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3855380848714163826993049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-235510880059 : Int) * (-235510880059 : Int) * (3855380848714163826993049 : Int) = (55465374626164683843481 : Int) * 1963512375493 * 1963512375493 := rfl
  have hBridge8 : (q11EdgeS002G035082P03LogY * q11EdgeS002G035082P03LogY) = N3.frac (55465374626164683843481) (3855380848714163826993049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G035082P03LogY ^ 2) = (q11EdgeS002G035082P03LogY * q11EdgeS002G035082P03LogY) := pow_two q11EdgeS002G035082P03LogY
  have hBridge10 : (q11EdgeS002G035082P03LogY ^ 2) = N3.frac (55465374626164683843481) (3855380848714163826993049) := hBridge9.trans hBridge8
  have hInt11 : (57306232459296478668845345695687212648768829587038349767144097744033696649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3855380848714163826993049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (220937351135533621697391339381033603774509509551520235094841159429596204463306130944388137497592801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (170634110154817823452085313998896084451153236966470941734163419253641 : Int) * (55465374626164683843481 : Int) * (220937351135533621697391339381033603774509509551520235094841159429596204463306130944388137497592801 : Int) = (9464284843739222117641096232977065783481400827056400061894924955421783018760108396283364321 : Int) * 57306232459296478668845345695687212648768829587038349767144097744033696649 * 3855380848714163826993049 := rfl
  have hBridge15 : (q11EdgeS002G035082P03LogP3 * (q11EdgeS002G035082P03LogY ^ 2)) = N3.frac (9464284843739222117641096232977065783481400827056400061894924955421783018760108396283364321) (220937351135533621697391339381033603774509509551520235094841159429596204463306130944388137497592801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (220937351135533621697391339381033603774509509551520235094841159429596204463306130944388137497592801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (220937351135533621697391339381033603774509509551520235094841159429596204463306130944388137497592801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (9464284843739222117641096232977065783481400827056400061894924955421783018760108396283364321 : Int) * 220937351135533621697391339381033603774509509551520235094841159429596204463306130944388137497592801 = (9464284843739222117641096232977065783481400827056400061894924955421783018760108396283364321 : Int) * 220937351135533621697391339381033603774509509551520235094841159429596204463306130944388137497592801 := rfl
  have hBridge19 : (q11EdgeS002G035082P03LogP3 * (q11EdgeS002G035082P03LogY ^ 2)) = q11EdgeS002G035082P03LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G035082P03LogY ^ 2) 3 q11EdgeS002G035082P03LogP3 q11EdgeS002G035082P03LogP4 q11EdgeS002G035082P03LogP3_exact hBridge19
theorem q11EdgeS002G035082P03LogP5_exact : (q11EdgeS002G035082P03LogY ^ 2) ^ (5 : Nat) = q11EdgeS002G035082P03LogP5 := by
  have hBridge1 : q11EdgeS002G035082P03LogP5 = N3.frac (524940104426728440208654396573392628608006953188098957913009180238377967510041520041224301493727242437963663841401) (851797632333572841564859572841541271081260676205971975478478198829358664282535897548968242717192846610563884106063659440249) := rfl
  have hBridge2 : q11EdgeS002G035082P03LogP4 = N3.frac (9464284843739222117641096232977065783481400827056400061894924955421783018760108396283364321) (220937351135533621697391339381033603774509509551520235094841159429596204463306130944388137497592801) := rfl
  have hBridge3 : q11EdgeS002G035082P03LogY = N3.frac (-235510880059) (1963512375493) := rfl
  have hInt4 : (1963512375493 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1963512375493 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3855380848714163826993049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-235510880059 : Int) * (-235510880059 : Int) * (3855380848714163826993049 : Int) = (55465374626164683843481 : Int) * 1963512375493 * 1963512375493 := rfl
  have hBridge8 : (q11EdgeS002G035082P03LogY * q11EdgeS002G035082P03LogY) = N3.frac (55465374626164683843481) (3855380848714163826993049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G035082P03LogY ^ 2) = (q11EdgeS002G035082P03LogY * q11EdgeS002G035082P03LogY) := pow_two q11EdgeS002G035082P03LogY
  have hBridge10 : (q11EdgeS002G035082P03LogY ^ 2) = N3.frac (55465374626164683843481) (3855380848714163826993049) := hBridge9.trans hBridge8
  have hInt11 : (220937351135533621697391339381033603774509509551520235094841159429596204463306130944388137497592801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3855380848714163826993049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (851797632333572841564859572841541271081260676205971975478478198829358664282535897548968242717192846610563884106063659440249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9464284843739222117641096232977065783481400827056400061894924955421783018760108396283364321 : Int) * (55465374626164683843481 : Int) * (851797632333572841564859572841541271081260676205971975478478198829358664282535897548968242717192846610563884106063659440249 : Int) = (524940104426728440208654396573392628608006953188098957913009180238377967510041520041224301493727242437963663841401 : Int) * 220937351135533621697391339381033603774509509551520235094841159429596204463306130944388137497592801 * 3855380848714163826993049 := rfl
  have hBridge15 : (q11EdgeS002G035082P03LogP4 * (q11EdgeS002G035082P03LogY ^ 2)) = N3.frac (524940104426728440208654396573392628608006953188098957913009180238377967510041520041224301493727242437963663841401) (851797632333572841564859572841541271081260676205971975478478198829358664282535897548968242717192846610563884106063659440249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (851797632333572841564859572841541271081260676205971975478478198829358664282535897548968242717192846610563884106063659440249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (851797632333572841564859572841541271081260676205971975478478198829358664282535897548968242717192846610563884106063659440249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (524940104426728440208654396573392628608006953188098957913009180238377967510041520041224301493727242437963663841401 : Int) * 851797632333572841564859572841541271081260676205971975478478198829358664282535897548968242717192846610563884106063659440249 = (524940104426728440208654396573392628608006953188098957913009180238377967510041520041224301493727242437963663841401 : Int) * 851797632333572841564859572841541271081260676205971975478478198829358664282535897548968242717192846610563884106063659440249 := rfl
  have hBridge19 : (q11EdgeS002G035082P03LogP4 * (q11EdgeS002G035082P03LogY ^ 2)) = q11EdgeS002G035082P03LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G035082P03LogY ^ 2) 4 q11EdgeS002G035082P03LogP4 q11EdgeS002G035082P03LogP5 q11EdgeS002G035082P03LogP4_exact hBridge19
theorem q11EdgeS002G035082P03LogP6_exact : (q11EdgeS002G035082P03LogY ^ 2) ^ (6 : Nat) = q11EdgeS002G035082P03LogP6 := by
  have hBridge1 : q11EdgeS002G035082P03LogP6 = N3.frac (29115999548326503057735968854985406157156905656169593925387449883635675160781002481371735427027033198418386711235796062559448581491756881) (3284004278678925337713060422715613271764651702583049656613029427254397849808241361962343478915103954241482157040306507899111262324203655176153829201) := rfl
  have hBridge2 : q11EdgeS002G035082P03LogP5 = N3.frac (524940104426728440208654396573392628608006953188098957913009180238377967510041520041224301493727242437963663841401) (851797632333572841564859572841541271081260676205971975478478198829358664282535897548968242717192846610563884106063659440249) := rfl
  have hBridge3 : q11EdgeS002G035082P03LogY = N3.frac (-235510880059) (1963512375493) := rfl
  have hInt4 : (1963512375493 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1963512375493 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3855380848714163826993049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-235510880059 : Int) * (-235510880059 : Int) * (3855380848714163826993049 : Int) = (55465374626164683843481 : Int) * 1963512375493 * 1963512375493 := rfl
  have hBridge8 : (q11EdgeS002G035082P03LogY * q11EdgeS002G035082P03LogY) = N3.frac (55465374626164683843481) (3855380848714163826993049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G035082P03LogY ^ 2) = (q11EdgeS002G035082P03LogY * q11EdgeS002G035082P03LogY) := pow_two q11EdgeS002G035082P03LogY
  have hBridge10 : (q11EdgeS002G035082P03LogY ^ 2) = N3.frac (55465374626164683843481) (3855380848714163826993049) := hBridge9.trans hBridge8
  have hInt11 : (851797632333572841564859572841541271081260676205971975478478198829358664282535897548968242717192846610563884106063659440249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3855380848714163826993049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3284004278678925337713060422715613271764651702583049656613029427254397849808241361962343478915103954241482157040306507899111262324203655176153829201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (524940104426728440208654396573392628608006953188098957913009180238377967510041520041224301493727242437963663841401 : Int) * (55465374626164683843481 : Int) * (3284004278678925337713060422715613271764651702583049656613029427254397849808241361962343478915103954241482157040306507899111262324203655176153829201 : Int) = (29115999548326503057735968854985406157156905656169593925387449883635675160781002481371735427027033198418386711235796062559448581491756881 : Int) * 851797632333572841564859572841541271081260676205971975478478198829358664282535897548968242717192846610563884106063659440249 * 3855380848714163826993049 := rfl
  have hBridge15 : (q11EdgeS002G035082P03LogP5 * (q11EdgeS002G035082P03LogY ^ 2)) = N3.frac (29115999548326503057735968854985406157156905656169593925387449883635675160781002481371735427027033198418386711235796062559448581491756881) (3284004278678925337713060422715613271764651702583049656613029427254397849808241361962343478915103954241482157040306507899111262324203655176153829201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3284004278678925337713060422715613271764651702583049656613029427254397849808241361962343478915103954241482157040306507899111262324203655176153829201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3284004278678925337713060422715613271764651702583049656613029427254397849808241361962343478915103954241482157040306507899111262324203655176153829201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (29115999548326503057735968854985406157156905656169593925387449883635675160781002481371735427027033198418386711235796062559448581491756881 : Int) * 3284004278678925337713060422715613271764651702583049656613029427254397849808241361962343478915103954241482157040306507899111262324203655176153829201 = (29115999548326503057735968854985406157156905656169593925387449883635675160781002481371735427027033198418386711235796062559448581491756881 : Int) * 3284004278678925337713060422715613271764651702583049656613029427254397849808241361962343478915103954241482157040306507899111262324203655176153829201 := rfl
  have hBridge19 : (q11EdgeS002G035082P03LogP5 * (q11EdgeS002G035082P03LogY ^ 2)) = q11EdgeS002G035082P03LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G035082P03LogY ^ 2) 5 q11EdgeS002G035082P03LogP5 q11EdgeS002G035082P03LogP6 q11EdgeS002G035082P03LogP5_exact hBridge19
def q11EdgeS002G035082P03LogPositive : QI := ⟨((1259211964237 : Rat) / 1099511627776), ((314802991061 : Rat) / 274877906944)⟩
theorem q11EdgeS002G035082P03LogPositive_exact : logPos q11EdgeS002G035082P03LogArgument q11EdgeS002G035082P03LogK = q11EdgeS002G035082P03LogPositive := by
  refine q11LogPos082_exact q11EdgeS002G035082P03LogArgument q11EdgeS002G035082P03LogK q11EdgeS002G035082P03LogDown q11EdgeS002G035082P03LogUp q11EdgeS002G035082P03LogY q11EdgeS002G035082P03LogH0 q11EdgeS002G035082P03LogP6 q11EdgeS002G035082P03LogPositive
    q11EdgeS002G035082P03LogDown_exact q11EdgeS002G035082P03LogUp_exact q11EdgeS002G035082P03LogY_exact q11EdgeS002G035082P03LogH0_exact q11EdgeS002G035082P03LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G035082P03LogDown = N3.frac (864000747717) (1099511627776) := rfl
  have hBridge5 : q11EdgeS002G035082P03LogUp = N3.frac (432000373859) (549755813888) := rfl
  have hBridge6 : q11EdgeS002G035082P03LogY = N3.frac (-235510880059) (1963512375493) := rfl
  have hBridge7 : q11EdgeS002G035082P03LogH0 = N3.frac (423679434361468852753281738989141290320109991427407886360714331303768388262647257375017152427019906952105689073170662652305556) (421639828005118556574605488556562929185224034721956127861846708420532538819855269286739280145010459072229122632501511422923255) := rfl
  have hBridge8 : q11EdgeS002G035082P03LogP6 = N3.frac (29115999548326503057735968854985406157156905656169593925387449883635675160781002481371735427027033198418386711235796062559448581491756881) (3284004278678925337713060422715613271764651702583049656613029427254397849808241361962343478915103954241482157040306507899111262324203655176153829201) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (864000747717 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 864000747716 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS002G035082P03LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1963512375493 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1963512375492 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-235510880059 : Int) * 1 < (0 : Int) * 1963512375493 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 235510880058 rfl
  have hBridge16 : q11EdgeS002G035082P03LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS002G035082P03LogY) = N3.frac (235510880059) (1963512375493) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-235510880059) (1963512375493))
  have hInt18 : (1963512375493 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (421639828005118556574605488556562929185224034721956127861846708420532538819855269286739280145010459072229122632501511422923255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (827895020288790284382898935915012704779821583412305990381742673372622771314276258591658647721682296004243057446918252342936914999281789715 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-235510880059 : Int) * (423679434361468852753281738989141290320109991427407886360714331303768388262647257375017152427019906952105689073170662652305556 : Int) * (827895020288790284382898935915012704779821583412305990381742673372622771314276258591658647721682296004243057446918252342936914999281789715 : Int) = (-99781116449368854231842467549706598327983921906747776929968894889244185982840061621472967768307606057002703196803042806744684618935307804 : Int) * 1963512375493 * 421639828005118556574605488556562929185224034721956127861846708420532538819855269286739280145010459072229122632501511422923255 := rfl
  have hBridge22 : (q11EdgeS002G035082P03LogY * q11EdgeS002G035082P03LogH0) = N3.frac (-99781116449368854231842467549706598327983921906747776929968894889244185982840061621472967768307606057002703196803042806744684618935307804) (827895020288790284382898935915012704779821583412305990381742673372622771314276258591658647721682296004243057446918252342936914999281789715) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (827895020288790284382898935915012704779821583412305990381742673372622771314276258591658647721682296004243057446918252342936914999281789715 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (827895020288790284382898935915012704779821583412305990381742673372622771314276258591658647721682296004243057446918252342936914999281789715 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-99781116449368854231842467549706598327983921906747776929968894889244185982840061621472967768307606057002703196803042806744684618935307804 : Int) * (827895020288790284382898935915012704779821583412305990381742673372622771314276258591658647721682296004243057446918252342936914999281789715 : Int) = (-199562232898737708463684935099413196655967843813495553859937789778488371965680123242945935536615212114005406393606085613489369237870615608 : Int) * 1 * 827895020288790284382898935915012704779821583412305990381742673372622771314276258591658647721682296004243057446918252342936914999281789715 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS002G035082P03LogY * q11EdgeS002G035082P03LogH0)) = N3.frac (-199562232898737708463684935099413196655967843813495553859937789778488371965680123242945935536615212114005406393606085613489369237870615608) (827895020288790284382898935915012704779821583412305990381742673372622771314276258591658647721682296004243057446918252342936914999281789715) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1963512375493 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (3284004278678925337713060422715613271764651702583049656613029427254397849808241361962343478915103954241482157040306507899111262324203655176153829201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (6448183042358032661689358530617376553222929048566610755372627347363395958908291431155378696297793523669730203131385905473811323469706991284443250541643700171093 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (235510880059 : Int) * (29115999548326503057735968854985406157156905656169593925387449883635675160781002481371735427027033198418386711235796062559448581491756881 : Int) * (6448183042358032661689358530617376553222929048566610755372627347363395958908291431155378696297793523669730203131385905473811323469706991284443250541643700171093 : Int) = (6857134677423821235801352513096627553673580112433735928324658704648794999644180216156120163947244762543323821250133034156822755432882842098378935979 : Int) * 1963512375493 * 3284004278678925337713060422715613271764651702583049656613029427254397849808241361962343478915103954241482157040306507899111262324203655176153829201 := rfl
  have hBridge32 : ((-q11EdgeS002G035082P03LogY) * q11EdgeS002G035082P03LogP6) = N3.frac (6857134677423821235801352513096627553673580112433735928324658704648794999644180216156120163947244762543323821250133034156822755432882842098378935979) (6448183042358032661689358530617376553222929048566610755372627347363395958908291431155378696297793523669730203131385905473811323469706991284443250541643700171093) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1963512375493 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1963512375493 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (3855380848714163826993049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-235510880059 : Int) * (-235510880059 : Int) * (3855380848714163826993049 : Int) = (55465374626164683843481 : Int) * 1963512375493 * 1963512375493 := rfl
  have hBridge37 : (q11EdgeS002G035082P03LogY * q11EdgeS002G035082P03LogY) = N3.frac (55465374626164683843481) (3855380848714163826993049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS002G035082P03LogY ^ 2) = (q11EdgeS002G035082P03LogY * q11EdgeS002G035082P03LogY) := pow_two q11EdgeS002G035082P03LogY
  have hBridge39 : (q11EdgeS002G035082P03LogY ^ 2) = N3.frac (55465374626164683843481) (3855380848714163826993049) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (3855380848714163826993049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (3855380848714163826993049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 3855380848714163826993049 - (55465374626164683843481 : Int) * 1) * (3855380848714163826993049 : Int) = (3799915474087999143149568 : Int) * 1 * 3855380848714163826993049 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS002G035082P03LogY ^ 2)) = N3.frac (3799915474087999143149568) (3855380848714163826993049) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (6448183042358032661689358530617376553222929048566610755372627347363395958908291431155378696297793523669730203131385905473811323469706991284443250541643700171093 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3855380848714163826993049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (6355416360637923641960900944421346063172024777109648844719542321272582660918419967357993696736932164225163048158985639916674621666768548310851679844522814078976 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3799915474087999143149568 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (6857134677423821235801352513096627553673580112433735928324658704648794999644180216156120163947244762543323821250133034156822755432882842098378935979 : Int) * 3855380848714163826993049 * (6355416360637923641960900944421346063172024777109648844719542321272582660918419967357993696736932164225163048158985639916674621666768548310851679844522814078976 : Int) = (6857134677423821235801352513096627553673580112433735928324658704648794999644180216156120163947244762543323821250133034156822755432882842098378935979 : Int) * 6448183042358032661689358530617376553222929048566610755372627347363395958908291431155378696297793523669730203131385905473811323469706991284443250541643700171093 * (3799915474087999143149568 : Int) := rfl
  have hBridge50 : (((-q11EdgeS002G035082P03LogY) * q11EdgeS002G035082P03LogP6) / ((1 : Rat) - (q11EdgeS002G035082P03LogY ^ 2))) = N3.frac (6857134677423821235801352513096627553673580112433735928324658704648794999644180216156120163947244762543323821250133034156822755432882842098378935979) (6355416360637923641960900944421346063172024777109648844719542321272582660918419967357993696736932164225163048158985639916674621666768548310851679844522814078976) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (6355416360637923641960900944421346063172024777109648844719542321272582660918419967357993696736932164225163048158985639916674621666768548310851679844522814078976 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (3177708180318961820980450472210673031586012388554824422359771160636291330459209983678996848368466082112581524079492819958337310833384274155425839922261407039488 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (6857134677423821235801352513096627553673580112433735928324658704648794999644180216156120163947244762543323821250133034156822755432882842098378935979 : Int) * (3177708180318961820980450472210673031586012388554824422359771160636291330459209983678996848368466082112581524079492819958337310833384274155425839922261407039488 : Int) = (6857134677423821235801352513096627553673580112433735928324658704648794999644180216156120163947244762543323821250133034156822755432882842098378935979 : Int) * 1 * 6355416360637923641960900944421346063172024777109648844719542321272582660918419967357993696736932164225163048158985639916674621666768548310851679844522814078976 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS002G035082P03LogY) * q11EdgeS002G035082P03LogP6) / ((1 : Rat) - (q11EdgeS002G035082P03LogY ^ 2)))) = N3.frac (6857134677423821235801352513096627553673580112433735928324658704648794999644180216156120163947244762543323821250133034156822755432882842098378935979) (3177708180318961820980450472210673031586012388554824422359771160636291330459209983678996848368466082112581524079492819958337310833384274155425839922261407039488) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge61 : (q11EdgeS002G035082P03LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS002G035082P03LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS002G035082P03LogK : Rat) = N3.frac (2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS002G035082P03LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((432000373859 : Int) * 1099511627776 - (864000747717 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS002G035082P03LogUp - q11EdgeS002G035082P03LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (864000747717 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (864000747717 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (864000747717 : Int) = (1 : Int) * 1099511627776 * (864000747717 : Int) := rfl
  have hBridge77 : ((q11EdgeS002G035082P03LogUp - q11EdgeS002G035082P03LogDown) / q11EdgeS002G035082P03LogDown) = N3.frac (1) (864000747717) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (827895020288790284382898935915012704779821583412305990381742673372622771314276258591658647721682296004243057446918252342936914999281789715 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (3177708180318961820980450472210673031586012388554824422359771160636291330459209983678996848368466082112581524079492819958337310833384274155425839922261407039488 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (524321849752628700461774327914761050211692044111546029689362241504988069525769647307034479980796903548575951473116315293125656287508405235645263587173132161515520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-199562232898737708463684935099413196655967843813495553859937789778488371965680123242945935536615212114005406393606085613489369237870615608 : Int) * 3177708180318961820980450472210673031586012388554824422359771160636291330459209983678996848368466082112581524079492819958337310833384274155425839922261407039488 - (6857134677423821235801352513096627553673580112433735928324658704648794999644180216156120163947244762543323821250133034156822755432882842098378935979 : Int) * 827895020288790284382898935915012704779821583412305990381742673372622771314276258591658647721682296004243057446918252342936914999281789715) * (524321849752628700461774327914761050211692044111546029689362241504988069525769647307034479980796903548575951473116315293125656287508405235645263587173132161515520 : Int) = (-126386602807042527048201697190862632628506389152169739757078782277193363268767052700796514213443610808977581610462724678629380973724993722034204583705608554312759 : Int) * 827895020288790284382898935915012704779821583412305990381742673372622771314276258591658647721682296004243057446918252342936914999281789715 * 3177708180318961820980450472210673031586012388554824422359771160636291330459209983678996848368466082112581524079492819958337310833384274155425839922261407039488 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS002G035082P03LogY * q11EdgeS002G035082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS002G035082P03LogY) * q11EdgeS002G035082P03LogP6) / ((1 : Rat) - (q11EdgeS002G035082P03LogY ^ 2))))) = N3.frac (-126386602807042527048201697190862632628506389152169739757078782277193363268767052700796514213443610808977581610462724678629380973724993722034204583705608554312759) (524321849752628700461774327914761050211692044111546029689362241504988069525769647307034479980796903548575951473116315293125656287508405235645263587173132161515520) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS002G035082P03LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (524321849752628700461774327914761050211692044111546029689362241504988069525769647307034479980796903548575951473116315293125656287508405235645263587173132161515520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (50003228163969869657685692588306527157944874201922038048683380270479971840455021601394126890258493761880488536178237466156545284987297557415510519711793152000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-126386602807042527048201697190862632628506389152169739757078782277193363268767052700796514213443610808977581610462724678629380973724993722034204583705608554312759 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 524321849752628700461774327914761050211692044111546029689362241504988069525769647307034479980796903548575951473116315293125656287508405235645263587173132161515520) * (50003228163969869657685692588306527157944874201922038048683380270479971840455021601394126890258493761880488536178237466156545284987297557415510519711793152000000000000000000000 : Int) = (57266027538011279713034093319752392356658486459860733229064021495001328163901303548730445951678925540251471967681679507340531097128562568156763672945889734141462431862343190393 : Int) * 524321849752628700461774327914761050211692044111546029689362241504988069525769647307034479980796903548575951473116315293125656287508405235645263587173132161515520 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS002G035082P03LogY * q11EdgeS002G035082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS002G035082P03LogY) * q11EdgeS002G035082P03LogP6) / ((1 : Rat) - (q11EdgeS002G035082P03LogY ^ 2))))) + ((q11EdgeS002G035082P03LogK : Rat) * L2.lo)) = N3.frac (57266027538011279713034093319752392356658486459860733229064021495001328163901303548730445951678925540251471967681679507340531097128562568156763672945889734141462431862343190393) (50003228163969869657685692588306527157944874201922038048683380270479971840455021601394126890258493761880488536178237466156545284987297557415510519711793152000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (827895020288790284382898935915012704779821583412305990381742673372622771314276258591658647721682296004243057446918252342936914999281789715 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (3177708180318961820980450472210673031586012388554824422359771160636291330459209983678996848368466082112581524079492819958337310833384274155425839922261407039488 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (524321849752628700461774327914761050211692044111546029689362241504988069525769647307034479980796903548575951473116315293125656287508405235645263587173132161515520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-199562232898737708463684935099413196655967843813495553859937789778488371965680123242945935536615212114005406393606085613489369237870615608 : Int) * 3177708180318961820980450472210673031586012388554824422359771160636291330459209983678996848368466082112581524079492819958337310833384274155425839922261407039488 + (6857134677423821235801352513096627553673580112433735928324658704648794999644180216156120163947244762543323821250133034156822755432882842098378935979 : Int) * 827895020288790284382898935915012704779821583412305990381742673372622771314276258591658647721682296004243057446918252342936914999281789715) * (524321849752628700461774327914761050211692044111546029689362241504988069525769647307034479980796903548575951473116315293125656287508405235645263587173132161515520 : Int) = (-126386602804779672604651836183048186299184502059457458319975649420846225896232950350913934742112091154874990838823427817616837072453242212741353245813143505439689 : Int) * 827895020288790284382898935915012704779821583412305990381742673372622771314276258591658647721682296004243057446918252342936914999281789715 * 3177708180318961820980450472210673031586012388554824422359771160636291330459209983678996848368466082112581524079492819958337310833384274155425839922261407039488 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS002G035082P03LogY * q11EdgeS002G035082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS002G035082P03LogY) * q11EdgeS002G035082P03LogP6) / ((1 : Rat) - (q11EdgeS002G035082P03LogY ^ 2))))) = N3.frac (-126386602804779672604651836183048186299184502059457458319975649420846225896232950350913934742112091154874990838823427817616837072453242212741353245813143505439689) (524321849752628700461774327914761050211692044111546029689362241504988069525769647307034479980796903548575951473116315293125656287508405235645263587173132161515520) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (524321849752628700461774327914761050211692044111546029689362241504988069525769647307034479980796903548575951473116315293125656287508405235645263587173132161515520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (864000747717 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (524321849752628700461774327914761050211692044111546029689362241504988069525769647307034479980796903548575951473116315293125656287508405235645263587173132161515520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-126386602804779672604651836183048186299184502059457458319975649420846225896232950350913934742112091154874990838823427817616837072453242212741353245813143505439689 : Int) * 864000747717 + (1 : Int) * 524321849752628700461774327914761050211692044111546029689362241504988069525769647307034479980796903548575951473116315293125656287508405235645263587173132161515520) * (524321849752628700461774327914761050211692044111546029689362241504988069525769647307034479980796903548575951473116315293125656287508405235645263587173132161515520 : Int) = (-126386602804172819137061587948923029525394092774772003543404634540823275438611954114192492016811114018173514935430930254486031628220983750616459865492840715357129 : Int) * 524321849752628700461774327914761050211692044111546029689362241504988069525769647307034479980796903548575951473116315293125656287508405235645263587173132161515520 * 864000747717 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS002G035082P03LogY * q11EdgeS002G035082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS002G035082P03LogY) * q11EdgeS002G035082P03LogP6) / ((1 : Rat) - (q11EdgeS002G035082P03LogY ^ 2))))) + ((q11EdgeS002G035082P03LogUp - q11EdgeS002G035082P03LogDown) / q11EdgeS002G035082P03LogDown)) = N3.frac (-126386602804172819137061587948923029525394092774772003543404634540823275438611954114192492016811114018173514935430930254486031628220983750616459865492840715357129) (524321849752628700461774327914761050211692044111546029689362241504988069525769647307034479980796903548575951473116315293125656287508405235645263587173132161515520) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS002G035082P03LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (524321849752628700461774327914761050211692044111546029689362241504988069525769647307034479980796903548575951473116315293125656287508405235645263587173132161515520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (50003228163969869657685692588306527157944874201922038048683380270479971840455021601394126890258493761880488536178237466156545284987297557415510519711793152000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-126386602804172819137061587948923029525394092774772003543404634540823275438611954114192492016811114018173514935430930254486031628220983750616459865492840715357129 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 524321849752628700461774327914761050211692044111546029689362241504988069525769647307034479980796903548575951473116315293125656287508405235645263587173132161515520) * (50003228163969869657685692588306527157944874201922038048683380270479971840455021601394126890258493761880488536178237466156545284987297557415510519711793152000000000000000000000 : Int) = (57266027538284956386178314906117601984194863892991689718064106546022253675217013909220672538562855373226681741221545786107210979984001048725076893045127619561968005819247245447 : Int) * 524321849752628700461774327914761050211692044111546029689362241504988069525769647307034479980796903548575951473116315293125656287508405235645263587173132161515520 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS002G035082P03LogY * q11EdgeS002G035082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS002G035082P03LogY) * q11EdgeS002G035082P03LogP6) / ((1 : Rat) - (q11EdgeS002G035082P03LogY ^ 2))))) + ((q11EdgeS002G035082P03LogUp - q11EdgeS002G035082P03LogDown) / q11EdgeS002G035082P03LogDown)) + ((q11EdgeS002G035082P03LogK : Rat) * L2.hi)) = N3.frac (57266027538284956386178314906117601984194863892991689718064106546022253675217013909220672538562855373226681741221545786107210979984001048725076893045127619561968005819247245447) (50003228163969869657685692588306527157944874201922038048683380270479971840455021601394126890258493761880488536178237466156545284987297557415510519711793152000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (50003228163969869657685692588306527157944874201922038048683380270479971840455021601394126890258493761880488536178237466156545284987297557415510519711793152000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1259211964237 : Int) * 50003228163969869657685692588306527157944874201922038048683380270479971840455021601394126890258493761880488536178237466156545284987297557415510519711793152000000000000000000000 ≤ (57266027538011279713034093319752392356658486459860733229064021495001328163901303548730445951678925540251471967681679507340531097128562568156763672945889734141462431862343190393 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 40645187787694342092025933336043015637813186932225044797665688785259856931134187502866390306054827079557863237919888101277083989528883288455952691121735286116448426556515155968 rfl
  have hInt115 : (57266027538011279713034093319752392356658486459860733229064021495001328163901303548730445951678925540251471967681679507340531097128562568156763672945889734141462431862343190393 : Int) * 1099511627776 < ((1259211964237 : Int)+1) * 50003228163969869657685692588306527157944874201922038048683380270479971840455021601394126890258493761880488536178237466156545284987297557415510519711793152000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9358040376275527565659759252263511520131687269696993251017691485220114909320834098527736584203666682322625298258349364879461295458414268959557828590057865883551573443484844031 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS002G035082P03LogY * q11EdgeS002G035082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS002G035082P03LogY) * q11EdgeS002G035082P03LogP6) / ((1 : Rat) - (q11EdgeS002G035082P03LogY ^ 2))))) + ((q11EdgeS002G035082P03LogK : Rat) * L2.lo))) = N3.frac (1259211964237) 1099511627776 := root129_rdn_cert (1259211964237 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (50003228163969869657685692588306527157944874201922038048683380270479971840455021601394126890258493761880488536178237466156545284987297557415510519711793152000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1259211964244 : Int)-1) * 50003228163969869657685692588306527157944874201922038048683380270479971840455021601394126890258493761880488536178237466156545284987297557415510519711793152000000000000000000000 < (57266027538284956386178314906117601984194863892991689718064106546022253675217013909220672538562855373226681741221545786107210979984001048725076893045127619561968005819247245447 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 41536503176998504578760382594192876846274503117006169556027226747161831792760849778324011194844563668157637816974447013833970943499312141896097228599238244353179272435174735871 rfl
  have hInt119 : (57266027538284956386178314906117601984194863892991689718064106546022253675217013909220672538562855373226681741221545786107210979984001048725076893045127619561968005819247245447 : Int) * 1099511627776 ≤ (1259211964244 : Int) * 50003228163969869657685692588306527157944874201922038048683380270479971840455021601394126890258493761880488536178237466156545284987297557415510519711793152000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8466724986971365078925309994113650311670371084915868492656153523318140047694171823070115695413930093722850719203790452322574341487985415519413291112554907646820727564825264128 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS002G035082P03LogY * q11EdgeS002G035082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS002G035082P03LogY) * q11EdgeS002G035082P03LogP6) / ((1 : Rat) - (q11EdgeS002G035082P03LogY ^ 2))))) + ((q11EdgeS002G035082P03LogUp - q11EdgeS002G035082P03LogDown) / q11EdgeS002G035082P03LogDown)) + ((q11EdgeS002G035082P03LogK : Rat) * L2.hi))) = N3.frac (1259211964244) 1099511627776 := root129_rup_cert (1259211964244 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS002G035082P03LogPositive.lo = N3.frac (1259211964237) (1099511627776) := rfl
  have hBridge122 : q11EdgeS002G035082P03LogPositive.hi = N3.frac (314802991061) (274877906944) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1259211964237 : Int) * 1099511627776 = (1259211964237 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS002G035082P03LogY * q11EdgeS002G035082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS002G035082P03LogY) * q11EdgeS002G035082P03LogP6) / ((1 : Rat) - (q11EdgeS002G035082P03LogY ^ 2))))) + ((q11EdgeS002G035082P03LogK : Rat) * L2.lo))) = q11EdgeS002G035082P03LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1259211964244 : Int) * 274877906944 = (314802991061 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS002G035082P03LogY * q11EdgeS002G035082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS002G035082P03LogY) * q11EdgeS002G035082P03LogP6) / ((1 : Rat) - (q11EdgeS002G035082P03LogY ^ 2))))) + ((q11EdgeS002G035082P03LogUp - q11EdgeS002G035082P03LogDown) / q11EdgeS002G035082P03LogDown)) + ((q11EdgeS002G035082P03LogK : Rat) * L2.hi))) = q11EdgeS002G035082P03LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS002G035082P03LogValue : QI := ⟨((1259211964237 : Rat) / 1099511627776), ((314802991061 : Rat) / 274877906944)⟩
theorem q11EdgeS002G035082P03LogValue_exact : logI q11EdgeS002G035082P03LogArgument = q11EdgeS002G035082P03LogValue := by
  refine q11LogI082_exact q11EdgeS002G035082P03LogArgument q11EdgeS002G035082P03LogK q11EdgeS002G035082P03LogPositive q11EdgeS002G035082P03LogValue q11EdgeS002G035082P03LogK_exact q11EdgeS002G035082P03LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G035082P03LogArgument = N3.frac (4989071079902992722860365425670197850476561) (1587250265305138358202029083992502501562500) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1587250265305138358202029083992502501562500 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1587250265305138358202029083992502501562499 rfl
  have hInt7 : (0 : Int) * 1587250265305138358202029083992502501562500 < (4989071079902992722860365425670197850476561 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4989071079902992722860365425670197850476560 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS002G035082P03LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G035082P03LogPositive.lo = N3.frac (1259211964237) (1099511627776) := rfl
  have hBridge10 : q11EdgeS002G035082P03LogPositive.hi = N3.frac (314802991061) (274877906944) := rfl
  have hBridge11 : q11EdgeS002G035082P03LogValue.lo = N3.frac (1259211964237) (1099511627776) := rfl
  have hBridge12 : q11EdgeS002G035082P03LogValue.hi = N3.frac (314802991061) (274877906944) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1259211964237 : Int) * 1099511627776 = (1259211964237 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS002G035082P03LogPositive.lo = q11EdgeS002G035082P03LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (314802991061 : Int) * 274877906944 = (314802991061 : Int) * 274877906944 := rfl
  have hBridge20 : q11EdgeS002G035082P03LogPositive.hi = q11EdgeS002G035082P03LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS002G035082P03AtanMagnitude : Rat := ((739701863659807354973 : Rat) / 84748946887500000000)
def q11EdgeS002G035082P03AtanReduced : Rat := ((84748946887500000000 : Rat) / 739701863659807354973)
def q11EdgeS002G035082P03AtanRatio : Rat := ((84748946887500000000 : Rat) / 739701863659807354973)
def q11EdgeS002G035082P03AtanDown : Rat := ((125972986039 : Rat) / 1099511627776)
def q11EdgeS002G035082P03AtanUp : Rat := ((15746623255 : Rat) / 137438953472)
def q11EdgeS002G035082P03AtanIndex : Nat := 0
theorem q11EdgeS002G035082P03AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS002G035082P03AtanArgument = q11EdgeS002G035082P03AtanMagnitude := by
  have hBridge1 : q11EdgeS002G035082P03AtanArgument = N3.frac (739701863659807354973) (84748946887500000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (84748946887500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 84748946887499999999 rfl
  have hInt5 : (0 : Int) * 84748946887500000000 ≤ (739701863659807354973 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 739701863659807354973 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS002G035082P03AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS002G035082P03AtanMagnitude = N3.frac (739701863659807354973) (84748946887500000000) := rfl
  have hInt8 : (84748946887500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (84748946887500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (739701863659807354973 : Int) * 84748946887500000000 = (739701863659807354973 : Int) * 84748946887500000000 := rfl
  have hBridge11 : q11EdgeS002G035082P03AtanArgument = q11EdgeS002G035082P03AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS002G035082P03AtanReduced_exact : q11AtanPArg082 q11EdgeS002G035082P03AtanMagnitude = q11EdgeS002G035082P03AtanReduced := by
  have hBridge1 : q11EdgeS002G035082P03AtanMagnitude = N3.frac (739701863659807354973) (84748946887500000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (84748946887500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 84748946887499999999 rfl
  have hInt5 : (1 : Int) * 84748946887500000000 < (739701863659807354973 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 654952916772307354972 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS002G035082P03AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (84748946887500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (739701863659807354973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (739701863659807354973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 84748946887500000000 * (739701863659807354973 : Int) = (84748946887500000000 : Int) * 1 * (739701863659807354973 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS002G035082P03AtanMagnitude) = N3.frac (84748946887500000000) (739701863659807354973) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS002G035082P03AtanReduced = N3.frac (84748946887500000000) (739701863659807354973) := rfl
  have hInt14 : (739701863659807354973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (739701863659807354973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (84748946887500000000 : Int) * 739701863659807354973 = (84748946887500000000 : Int) * 739701863659807354973 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS002G035082P03AtanMagnitude) = q11EdgeS002G035082P03AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS002G035082P03AtanIndex_exact : atIdx q11EdgeS002G035082P03AtanReduced = q11EdgeS002G035082P03AtanIndex := by
  have hBridge1 : q11EdgeS002G035082P03AtanReduced = N3.frac (84748946887500000000) (739701863659807354973) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (739701863659807354973 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 739701863659807354972 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (84748946887500000000 : Int) * 8 < (1 : Int) * 739701863659807354973 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 61710288559807354972 rfl
  have hBridge13 : q11EdgeS002G035082P03AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS002G035082P03AtanIndex]
theorem q11EdgeS002G035082P03AtanRatio_exact : (q11EdgeS002G035082P03AtanReduced - (q11EdgeS002G035082P03AtanIndex : Rat) / 4) / (1 + q11EdgeS002G035082P03AtanReduced * ((q11EdgeS002G035082P03AtanIndex : Rat) / 4)) = q11EdgeS002G035082P03AtanRatio := by
  have hBridge1 : q11EdgeS002G035082P03AtanReduced = N3.frac (84748946887500000000) (739701863659807354973) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS002G035082P03AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS002G035082P03AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS002G035082P03AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS002G035082P03AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (739701863659807354973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (739701863659807354973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((84748946887500000000 : Int) * 1 - (0 : Int) * 739701863659807354973) * (739701863659807354973 : Int) = (84748946887500000000 : Int) * 739701863659807354973 * 1 := rfl
  have hBridge16 : (q11EdgeS002G035082P03AtanReduced - ((q11EdgeS002G035082P03AtanIndex : Rat) / (4 : Rat))) = N3.frac (84748946887500000000) (739701863659807354973) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (739701863659807354973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (84748946887500000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 739701863659807354973 * 1 := rfl
  have hBridge22 : (q11EdgeS002G035082P03AtanReduced * ((q11EdgeS002G035082P03AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS002G035082P03AtanReduced * ((q11EdgeS002G035082P03AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (739701863659807354973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (739701863659807354973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (84748946887500000000 : Int) * 1 * (739701863659807354973 : Int) = (84748946887500000000 : Int) * 739701863659807354973 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS002G035082P03AtanReduced - ((q11EdgeS002G035082P03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G035082P03AtanReduced * ((q11EdgeS002G035082P03AtanIndex : Rat) / (4 : Rat))))) = N3.frac (84748946887500000000) (739701863659807354973) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS002G035082P03AtanRatio = N3.frac (84748946887500000000) (739701863659807354973) := rfl
  have hInt35 : (739701863659807354973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (739701863659807354973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (84748946887500000000 : Int) * 739701863659807354973 = (84748946887500000000 : Int) * 739701863659807354973 := rfl
  have hBridge38 : ((q11EdgeS002G035082P03AtanReduced - ((q11EdgeS002G035082P03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G035082P03AtanReduced * ((q11EdgeS002G035082P03AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS002G035082P03AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS002G035082P03AtanDown_exact : rdn q11EdgeS002G035082P03AtanRatio = q11EdgeS002G035082P03AtanDown := by
  have hBridge1 : q11EdgeS002G035082P03AtanRatio = N3.frac (84748946887500000000) (739701863659807354973) := rfl
  have hInt2 : 0 < (739701863659807354973 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (125972986039 : Int) * 739701863659807354973 ≤ (84748946887500000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 737700373756753778053 rfl
  have hInt4 : (84748946887500000000 : Int) * 1099511627776 < ((125972986039 : Int)+1) * 739701863659807354973 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2001489903053576919 rfl
  have hBridge5 : (rdn q11EdgeS002G035082P03AtanRatio) = N3.frac (125972986039) 1099511627776 := root129_rdn_cert (125972986039 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G035082P03AtanDown = N3.frac (125972986039) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (125972986039 : Int) * 1099511627776 = (125972986039 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS002G035082P03AtanRatio) = q11EdgeS002G035082P03AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS002G035082P03AtanUp_exact : rup q11EdgeS002G035082P03AtanRatio = q11EdgeS002G035082P03AtanUp := by
  have hBridge1 : q11EdgeS002G035082P03AtanRatio = N3.frac (84748946887500000000) (739701863659807354973) := rfl
  have hInt2 : 0 < (739701863659807354973 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((125972986040 : Int)-1) * 739701863659807354973 < (84748946887500000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 737700373756753778052 rfl
  have hInt4 : (84748946887500000000 : Int) * 1099511627776 ≤ (125972986040 : Int) * 739701863659807354973 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2001489903053576920 rfl
  have hBridge5 : (rup q11EdgeS002G035082P03AtanRatio) = N3.frac (125972986040) 1099511627776 := root129_rup_cert (125972986040 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G035082P03AtanUp = N3.frac (15746623255) (137438953472) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (125972986040 : Int) * 137438953472 = (15746623255 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS002G035082P03AtanRatio) = q11EdgeS002G035082P03AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS002G035082P03AtanH0 : Rat := ((8908650982596400792025648500980362495203631909855818383463708658195794682263239715256247098153226041246353565929071950455573 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS002G035082P03AtanH1 : Rat := ((2447814734928469031313723148650510500055073786430318242833296348875457754360079431047447018398911227 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS002G035082P03AtanH2 : Rat := ((1213060506827299777900777584283390649334281229724720539854034970772902216693 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS002G035082P03AtanH3 : Rat := ((143227307306665161313458209870323065498669921638815 : Rat) / (693 * 2 ^ 160))
def q11EdgeS002G035082P03AtanH4 : Rat := ((13155361276856682121582247 : Rat) / (99 * 2 ^ 80))
def q11EdgeS002G035082P03AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G035082P03AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G035082P03AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G035082P03AtanP1 : Rat := ((15869193211582088909521 : Rat) / (1 * 2 ^ 80))
def q11EdgeS002G035082P03AtanP2 : Rat := ((251831293186523053263676920422449346924449441 : Rat) / (1 * 2 ^ 160))
def q11EdgeS002G035082P03AtanP3 : Rat := ((3996359448299510396381139619793101526892415834029056441284988027761 : Rat) / (1 * 2 ^ 240))
def q11EdgeS002G035082P03AtanP4 : Rat := ((63419000227996532390190107007291508001171474296190051643490799314097280375637940965212481 : Rat) / (1 * 2 ^ 320))
def q11EdgeS002G035082P03AtanP5 : Rat := ((1006408367903445520623573001033049041335899154636125720570224732942364251561176683255535572968820798261348931601 : Rat) / (1 * 2 ^ 400))
def q11EdgeS002G035082P03AtanP6 : Rat := ((15970888840012767108793691134674965557495774158285173452207661552992237308264045426025061150101632448300843892057905893169104506673121 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS002G035082P03AtanH6_exact : hsum (-q11EdgeS002G035082P03AtanDown ^ 2) 6 0 = q11EdgeS002G035082P03AtanH6 := by
  have hBridge1 : q11EdgeS002G035082P03AtanDown = N3.frac (125972986039) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (125972986039 : Int) * (125972986039 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (15869193211582088909521 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G035082P03AtanDown * q11EdgeS002G035082P03AtanDown) = N3.frac (15869193211582088909521) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G035082P03AtanDown ^ 2) = (q11EdgeS002G035082P03AtanDown * q11EdgeS002G035082P03AtanDown) := pow_two q11EdgeS002G035082P03AtanDown
  have hBridge8 : (q11EdgeS002G035082P03AtanDown ^ 2) = N3.frac (15869193211582088909521) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G035082P03AtanDown ^ 2)) = N3.frac (-15869193211582088909521) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (15869193211582088909521) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G035082P03AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS002G035082P03AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS002G035082P03AtanH5_exact : hsum (-q11EdgeS002G035082P03AtanDown ^ 2) 5 1 = q11EdgeS002G035082P03AtanH5 := by
  have hBridge1 : q11EdgeS002G035082P03AtanDown = N3.frac (125972986039) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (125972986039 : Int) * (125972986039 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (15869193211582088909521 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G035082P03AtanDown * q11EdgeS002G035082P03AtanDown) = N3.frac (15869193211582088909521) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G035082P03AtanDown ^ 2) = (q11EdgeS002G035082P03AtanDown * q11EdgeS002G035082P03AtanDown) := pow_two q11EdgeS002G035082P03AtanDown
  have hBridge8 : (q11EdgeS002G035082P03AtanDown ^ 2) = N3.frac (15869193211582088909521) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G035082P03AtanDown ^ 2)) = N3.frac (-15869193211582088909521) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (15869193211582088909521) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G035082P03AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G035082P03AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-15869193211582088909521 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS002G035082P03AtanDown ^ 2)) * q11EdgeS002G035082P03AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G035082P03AtanDown ^ 2)) * q11EdgeS002G035082P03AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G035082P03AtanDown ^ 2)) * q11EdgeS002G035082P03AtanH6)) = q11EdgeS002G035082P03AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G035082P03AtanDown ^ 2) 5 0 q11EdgeS002G035082P03AtanH6 q11EdgeS002G035082P03AtanH5 q11EdgeS002G035082P03AtanH6_exact hBridge33
private theorem root158SharedFracBridge_ff447c99ab0d8f50 : q11EdgeS002G035082P03AtanH4 = N3.frac (13155361276856682121582247) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS002G035082P03AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G035082P03AtanH4_exact : hsum (-q11EdgeS002G035082P03AtanDown ^ 2) 4 2 = q11EdgeS002G035082P03AtanH4 := by
  have hBridge1 : q11EdgeS002G035082P03AtanDown = N3.frac (125972986039) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (125972986039 : Int) * (125972986039 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (15869193211582088909521 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G035082P03AtanDown * q11EdgeS002G035082P03AtanDown) = N3.frac (15869193211582088909521) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G035082P03AtanDown ^ 2) = (q11EdgeS002G035082P03AtanDown * q11EdgeS002G035082P03AtanDown) := pow_two q11EdgeS002G035082P03AtanDown
  have hBridge8 : (q11EdgeS002G035082P03AtanDown ^ 2) = N3.frac (15869193211582088909521) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G035082P03AtanDown ^ 2)) = N3.frac (-15869193211582088909521) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (15869193211582088909521) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G035082P03AtanH4 = N3.frac (13155361276856682121582247) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_ff447c99ab0d8f50
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G035082P03AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-15869193211582088909521 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-15869193211582088909521 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS002G035082P03AtanDown ^ 2)) * q11EdgeS002G035082P03AtanH5) = N3.frac (-15869193211582088909521) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-15869193211582088909521 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13155361276856682121582247 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G035082P03AtanDown ^ 2)) * q11EdgeS002G035082P03AtanH5)) = N3.frac (13155361276856682121582247) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13155361276856682121582247 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13155361276856682121582247 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G035082P03AtanDown ^ 2)) * q11EdgeS002G035082P03AtanH5)) = q11EdgeS002G035082P03AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G035082P03AtanDown ^ 2) 4 1 q11EdgeS002G035082P03AtanH5 q11EdgeS002G035082P03AtanH4 q11EdgeS002G035082P03AtanH5_exact hBridge33
private theorem root158SharedFracBridge_42014eb6a2103bdf : q11EdgeS002G035082P03AtanH3 = N3.frac (143227307306665161313458209870323065498669921638815) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS002G035082P03AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G035082P03AtanH3_exact : hsum (-q11EdgeS002G035082P03AtanDown ^ 2) 3 3 = q11EdgeS002G035082P03AtanH3 := by
  have hBridge1 : q11EdgeS002G035082P03AtanDown = N3.frac (125972986039) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (125972986039 : Int) * (125972986039 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (15869193211582088909521 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G035082P03AtanDown * q11EdgeS002G035082P03AtanDown) = N3.frac (15869193211582088909521) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G035082P03AtanDown ^ 2) = (q11EdgeS002G035082P03AtanDown * q11EdgeS002G035082P03AtanDown) := pow_two q11EdgeS002G035082P03AtanDown
  have hBridge8 : (q11EdgeS002G035082P03AtanDown ^ 2) = N3.frac (15869193211582088909521) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G035082P03AtanDown ^ 2)) = N3.frac (-15869193211582088909521) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (15869193211582088909521) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G035082P03AtanH3 = N3.frac (143227307306665161313458209870323065498669921638815) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_42014eb6a2103bdf
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G035082P03AtanH4 = N3.frac (13155361276856682121582247) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_ff447c99ab0d8f50
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-15869193211582088909521 : Int) * (13155361276856682121582247 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-208764969870603941243798366941279063895342873687 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G035082P03AtanDown ^ 2)) * q11EdgeS002G035082P03AtanH4) = N3.frac (-208764969870603941243798366941279063895342873687) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-208764969870603941243798366941279063895342873687 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (143227307306665161313458209870323065498669921638815 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G035082P03AtanDown ^ 2)) * q11EdgeS002G035082P03AtanH4)) = N3.frac (143227307306665161313458209870323065498669921638815) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (143227307306665161313458209870323065498669921638815 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (143227307306665161313458209870323065498669921638815 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G035082P03AtanDown ^ 2)) * q11EdgeS002G035082P03AtanH4)) = q11EdgeS002G035082P03AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G035082P03AtanDown ^ 2) 3 2 q11EdgeS002G035082P03AtanH4 q11EdgeS002G035082P03AtanH3 q11EdgeS002G035082P03AtanH4_exact hBridge33
private theorem root158SharedFracBridge_4acd82524c6efc69 : q11EdgeS002G035082P03AtanH2 = N3.frac (1213060506827299777900777584283390649334281229724720539854034970772902216693) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS002G035082P03AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G035082P03AtanH2_exact : hsum (-q11EdgeS002G035082P03AtanDown ^ 2) 2 4 = q11EdgeS002G035082P03AtanH2 := by
  have hBridge1 : q11EdgeS002G035082P03AtanDown = N3.frac (125972986039) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (125972986039 : Int) * (125972986039 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (15869193211582088909521 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G035082P03AtanDown * q11EdgeS002G035082P03AtanDown) = N3.frac (15869193211582088909521) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G035082P03AtanDown ^ 2) = (q11EdgeS002G035082P03AtanDown * q11EdgeS002G035082P03AtanDown) := pow_two q11EdgeS002G035082P03AtanDown
  have hBridge8 : (q11EdgeS002G035082P03AtanDown ^ 2) = N3.frac (15869193211582088909521) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G035082P03AtanDown ^ 2)) = N3.frac (-15869193211582088909521) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (15869193211582088909521) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G035082P03AtanH2 = N3.frac (1213060506827299777900777584283390649334281229724720539854034970772902216693) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_4acd82524c6efc69
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G035082P03AtanH3 = N3.frac (143227307306665161313458209870323065498669921638815) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_42014eb6a2103bdf
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-15869193211582088909521 : Int) * (143227307306665161313458209870323065498669921638815 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-2272901812824112500089516746290376426833022162016679624847625344576657615 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G035082P03AtanDown ^ 2)) * q11EdgeS002G035082P03AtanH3) = N3.frac (-2272901812824112500089516746290376426833022162016679624847625344576657615) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-2272901812824112500089516746290376426833022162016679624847625344576657615 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1213060506827299777900777584283390649334281229724720539854034970772902216693 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G035082P03AtanDown ^ 2)) * q11EdgeS002G035082P03AtanH3)) = N3.frac (1213060506827299777900777584283390649334281229724720539854034970772902216693) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1213060506827299777900777584283390649334281229724720539854034970772902216693 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1213060506827299777900777584283390649334281229724720539854034970772902216693 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G035082P03AtanDown ^ 2)) * q11EdgeS002G035082P03AtanH3)) = q11EdgeS002G035082P03AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G035082P03AtanDown ^ 2) 2 3 q11EdgeS002G035082P03AtanH3 q11EdgeS002G035082P03AtanH2 q11EdgeS002G035082P03AtanH3_exact hBridge33
private theorem root158SharedFracBridge_0f8f0584bb36a980 : q11EdgeS002G035082P03AtanH1 = N3.frac (2447814734928469031313723148650510500055073786430318242833296348875457754360079431047447018398911227) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS002G035082P03AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G035082P03AtanH1_exact : hsum (-q11EdgeS002G035082P03AtanDown ^ 2) 1 5 = q11EdgeS002G035082P03AtanH1 := by
  have hBridge1 : q11EdgeS002G035082P03AtanDown = N3.frac (125972986039) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (125972986039 : Int) * (125972986039 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (15869193211582088909521 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G035082P03AtanDown * q11EdgeS002G035082P03AtanDown) = N3.frac (15869193211582088909521) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G035082P03AtanDown ^ 2) = (q11EdgeS002G035082P03AtanDown * q11EdgeS002G035082P03AtanDown) := pow_two q11EdgeS002G035082P03AtanDown
  have hBridge8 : (q11EdgeS002G035082P03AtanDown ^ 2) = N3.frac (15869193211582088909521) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G035082P03AtanDown ^ 2)) = N3.frac (-15869193211582088909521) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (15869193211582088909521) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G035082P03AtanH1 = N3.frac (2447814734928469031313723148650510500055073786430318242833296348875457754360079431047447018398911227) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_0f8f0584bb36a980
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G035082P03AtanH2 = N3.frac (1213060506827299777900777584283390649334281229724720539854034970772902216693) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_4acd82524c6efc69
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-15869193211582088909521 : Int) * (1213060506827299777900777584283390649334281229724720539854034970772902216693 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-19250291560182113852526921975322192311049936891615706455536708159206028916560404229074192012834053 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G035082P03AtanDown ^ 2)) * q11EdgeS002G035082P03AtanH2) = N3.frac (-19250291560182113852526921975322192311049936891615706455536708159206028916560404229074192012834053) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-19250291560182113852526921975322192311049936891615706455536708159206028916560404229074192012834053 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2447814734928469031313723148650510500055073786430318242833296348875457754360079431047447018398911227 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G035082P03AtanDown ^ 2)) * q11EdgeS002G035082P03AtanH2)) = N3.frac (2447814734928469031313723148650510500055073786430318242833296348875457754360079431047447018398911227) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2447814734928469031313723148650510500055073786430318242833296348875457754360079431047447018398911227 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2447814734928469031313723148650510500055073786430318242833296348875457754360079431047447018398911227 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G035082P03AtanDown ^ 2)) * q11EdgeS002G035082P03AtanH2)) = q11EdgeS002G035082P03AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G035082P03AtanDown ^ 2) 1 4 q11EdgeS002G035082P03AtanH2 q11EdgeS002G035082P03AtanH1 q11EdgeS002G035082P03AtanH2_exact hBridge33
private theorem root158SharedFracBridge_0b970bf443361f33 : q11EdgeS002G035082P03AtanH0 = N3.frac (8908650982596400792025648500980362495203631909855818383463708658195794682263239715256247098153226041246353565929071950455573) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS002G035082P03AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G035082P03AtanH0_exact : hsum (-q11EdgeS002G035082P03AtanDown ^ 2) 0 6 = q11EdgeS002G035082P03AtanH0 := by
  have hBridge1 : q11EdgeS002G035082P03AtanDown = N3.frac (125972986039) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (125972986039 : Int) * (125972986039 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (15869193211582088909521 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G035082P03AtanDown * q11EdgeS002G035082P03AtanDown) = N3.frac (15869193211582088909521) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G035082P03AtanDown ^ 2) = (q11EdgeS002G035082P03AtanDown * q11EdgeS002G035082P03AtanDown) := pow_two q11EdgeS002G035082P03AtanDown
  have hBridge8 : (q11EdgeS002G035082P03AtanDown ^ 2) = N3.frac (15869193211582088909521) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G035082P03AtanDown ^ 2)) = N3.frac (-15869193211582088909521) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (15869193211582088909521) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G035082P03AtanH0 = N3.frac (8908650982596400792025648500980362495203631909855818383463708658195794682263239715256247098153226041246353565929071950455573) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_0b970bf443361f33
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G035082P03AtanH1 = N3.frac (2447814734928469031313723148650510500055073786430318242833296348875457754360079431047447018398911227) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_0f8f0584bb36a980
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-15869193211582088909521 : Int) * (2447814734928469031313723148650510500055073786430318242833296348875457754360079431047447018398911227 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-38844844974737471132111430010073649348798662297441088494526012217549328025115024135474050962451544679050924956498114092267 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G035082P03AtanDown ^ 2)) * q11EdgeS002G035082P03AtanH1) = N3.frac (-38844844974737471132111430010073649348798662297441088494526012217549328025115024135474050962451544679050924956498114092267) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-38844844974737471132111430010073649348798662297441088494526012217549328025115024135474050962451544679050924956498114092267 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8908650982596400792025648500980362495203631909855818383463708658195794682263239715256247098153226041246353565929071950455573 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G035082P03AtanDown ^ 2)) * q11EdgeS002G035082P03AtanH1)) = N3.frac (8908650982596400792025648500980362495203631909855818383463708658195794682263239715256247098153226041246353565929071950455573) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8908650982596400792025648500980362495203631909855818383463708658195794682263239715256247098153226041246353565929071950455573 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8908650982596400792025648500980362495203631909855818383463708658195794682263239715256247098153226041246353565929071950455573 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G035082P03AtanDown ^ 2)) * q11EdgeS002G035082P03AtanH1)) = q11EdgeS002G035082P03AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G035082P03AtanDown ^ 2) 0 5 q11EdgeS002G035082P03AtanH1 q11EdgeS002G035082P03AtanH0 q11EdgeS002G035082P03AtanH1_exact hBridge33
theorem q11EdgeS002G035082P03AtanP0_exact : (q11EdgeS002G035082P03AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS002G035082P03AtanP0 := by
  have hBridge1 : q11EdgeS002G035082P03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G035082P03AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_5b62ccc64247942a : q11EdgeS002G035082P03AtanP1 = N3.frac (15869193211582088909521) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS002G035082P03AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G035082P03AtanP1_exact : (q11EdgeS002G035082P03AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS002G035082P03AtanP1 := by
  have hBridge1 : q11EdgeS002G035082P03AtanP1 = N3.frac (15869193211582088909521) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_5b62ccc64247942a
  have hBridge2 : q11EdgeS002G035082P03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G035082P03AtanDown = N3.frac (125972986039) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (125972986039 : Int) * (125972986039 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (15869193211582088909521 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G035082P03AtanDown * q11EdgeS002G035082P03AtanDown) = N3.frac (15869193211582088909521) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G035082P03AtanDown ^ 2) = (q11EdgeS002G035082P03AtanDown * q11EdgeS002G035082P03AtanDown) := pow_two q11EdgeS002G035082P03AtanDown
  have hBridge10 : (q11EdgeS002G035082P03AtanDown ^ 2) = N3.frac (15869193211582088909521) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (15869193211582088909521 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (15869193211582088909521 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G035082P03AtanP0 * (q11EdgeS002G035082P03AtanDown ^ 2)) = N3.frac (15869193211582088909521) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (15869193211582088909521 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (15869193211582088909521 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G035082P03AtanP0 * (q11EdgeS002G035082P03AtanDown ^ 2)) = q11EdgeS002G035082P03AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G035082P03AtanDown ^ 2) 0 q11EdgeS002G035082P03AtanP0 q11EdgeS002G035082P03AtanP1 q11EdgeS002G035082P03AtanP0_exact hBridge19
private theorem root158SharedFracBridge_f166f8872ea2b801 : q11EdgeS002G035082P03AtanP2 = N3.frac (251831293186523053263676920422449346924449441) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS002G035082P03AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G035082P03AtanP2_exact : (q11EdgeS002G035082P03AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS002G035082P03AtanP2 := by
  have hBridge1 : q11EdgeS002G035082P03AtanP2 = N3.frac (251831293186523053263676920422449346924449441) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_f166f8872ea2b801
  have hBridge2 : q11EdgeS002G035082P03AtanP1 = N3.frac (15869193211582088909521) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_5b62ccc64247942a
  have hBridge3 : q11EdgeS002G035082P03AtanDown = N3.frac (125972986039) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (125972986039 : Int) * (125972986039 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (15869193211582088909521 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G035082P03AtanDown * q11EdgeS002G035082P03AtanDown) = N3.frac (15869193211582088909521) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G035082P03AtanDown ^ 2) = (q11EdgeS002G035082P03AtanDown * q11EdgeS002G035082P03AtanDown) := pow_two q11EdgeS002G035082P03AtanDown
  have hBridge10 : (q11EdgeS002G035082P03AtanDown ^ 2) = N3.frac (15869193211582088909521) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (15869193211582088909521 : Int) * (15869193211582088909521 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (251831293186523053263676920422449346924449441 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G035082P03AtanP1 * (q11EdgeS002G035082P03AtanDown ^ 2)) = N3.frac (251831293186523053263676920422449346924449441) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (251831293186523053263676920422449346924449441 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (251831293186523053263676920422449346924449441 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G035082P03AtanP1 * (q11EdgeS002G035082P03AtanDown ^ 2)) = q11EdgeS002G035082P03AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G035082P03AtanDown ^ 2) 1 q11EdgeS002G035082P03AtanP1 q11EdgeS002G035082P03AtanP2 q11EdgeS002G035082P03AtanP1_exact hBridge19
private theorem root158SharedFracBridge_8cb6f4d514f98e58 : q11EdgeS002G035082P03AtanP3 = N3.frac (3996359448299510396381139619793101526892415834029056441284988027761) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS002G035082P03AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G035082P03AtanP3_exact : (q11EdgeS002G035082P03AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS002G035082P03AtanP3 := by
  have hBridge1 : q11EdgeS002G035082P03AtanP3 = N3.frac (3996359448299510396381139619793101526892415834029056441284988027761) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_8cb6f4d514f98e58
  have hBridge2 : q11EdgeS002G035082P03AtanP2 = N3.frac (251831293186523053263676920422449346924449441) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_f166f8872ea2b801
  have hBridge3 : q11EdgeS002G035082P03AtanDown = N3.frac (125972986039) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (125972986039 : Int) * (125972986039 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (15869193211582088909521 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G035082P03AtanDown * q11EdgeS002G035082P03AtanDown) = N3.frac (15869193211582088909521) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G035082P03AtanDown ^ 2) = (q11EdgeS002G035082P03AtanDown * q11EdgeS002G035082P03AtanDown) := pow_two q11EdgeS002G035082P03AtanDown
  have hBridge10 : (q11EdgeS002G035082P03AtanDown ^ 2) = N3.frac (15869193211582088909521) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (251831293186523053263676920422449346924449441 : Int) * (15869193211582088909521 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (3996359448299510396381139619793101526892415834029056441284988027761 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G035082P03AtanP2 * (q11EdgeS002G035082P03AtanDown ^ 2)) = N3.frac (3996359448299510396381139619793101526892415834029056441284988027761) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3996359448299510396381139619793101526892415834029056441284988027761 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (3996359448299510396381139619793101526892415834029056441284988027761 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G035082P03AtanP2 * (q11EdgeS002G035082P03AtanDown ^ 2)) = q11EdgeS002G035082P03AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G035082P03AtanDown ^ 2) 2 q11EdgeS002G035082P03AtanP2 q11EdgeS002G035082P03AtanP3 q11EdgeS002G035082P03AtanP2_exact hBridge19
private theorem root158SharedFracBridge_08b168f3f744fdf9 : q11EdgeS002G035082P03AtanP4 = N3.frac (63419000227996532390190107007291508001171474296190051643490799314097280375637940965212481) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS002G035082P03AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G035082P03AtanP4_exact : (q11EdgeS002G035082P03AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS002G035082P03AtanP4 := by
  have hBridge1 : q11EdgeS002G035082P03AtanP4 = N3.frac (63419000227996532390190107007291508001171474296190051643490799314097280375637940965212481) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_08b168f3f744fdf9
  have hBridge2 : q11EdgeS002G035082P03AtanP3 = N3.frac (3996359448299510396381139619793101526892415834029056441284988027761) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_8cb6f4d514f98e58
  have hBridge3 : q11EdgeS002G035082P03AtanDown = N3.frac (125972986039) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (125972986039 : Int) * (125972986039 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (15869193211582088909521 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G035082P03AtanDown * q11EdgeS002G035082P03AtanDown) = N3.frac (15869193211582088909521) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G035082P03AtanDown ^ 2) = (q11EdgeS002G035082P03AtanDown * q11EdgeS002G035082P03AtanDown) := pow_two q11EdgeS002G035082P03AtanDown
  have hBridge10 : (q11EdgeS002G035082P03AtanDown ^ 2) = N3.frac (15869193211582088909521) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3996359448299510396381139619793101526892415834029056441284988027761 : Int) * (15869193211582088909521 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (63419000227996532390190107007291508001171474296190051643490799314097280375637940965212481 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G035082P03AtanP3 * (q11EdgeS002G035082P03AtanDown ^ 2)) = N3.frac (63419000227996532390190107007291508001171474296190051643490799314097280375637940965212481) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (63419000227996532390190107007291508001171474296190051643490799314097280375637940965212481 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (63419000227996532390190107007291508001171474296190051643490799314097280375637940965212481 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G035082P03AtanP3 * (q11EdgeS002G035082P03AtanDown ^ 2)) = q11EdgeS002G035082P03AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G035082P03AtanDown ^ 2) 3 q11EdgeS002G035082P03AtanP3 q11EdgeS002G035082P03AtanP4 q11EdgeS002G035082P03AtanP3_exact hBridge19
private theorem root158SharedFracBridge_105762ff30887e7d : q11EdgeS002G035082P03AtanP5 = N3.frac (1006408367903445520623573001033049041335899154636125720570224732942364251561176683255535572968820798261348931601) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS002G035082P03AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G035082P03AtanP5_exact : (q11EdgeS002G035082P03AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS002G035082P03AtanP5 := by
  have hBridge1 : q11EdgeS002G035082P03AtanP5 = N3.frac (1006408367903445520623573001033049041335899154636125720570224732942364251561176683255535572968820798261348931601) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_105762ff30887e7d
  have hBridge2 : q11EdgeS002G035082P03AtanP4 = N3.frac (63419000227996532390190107007291508001171474296190051643490799314097280375637940965212481) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_08b168f3f744fdf9
  have hBridge3 : q11EdgeS002G035082P03AtanDown = N3.frac (125972986039) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (125972986039 : Int) * (125972986039 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (15869193211582088909521 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G035082P03AtanDown * q11EdgeS002G035082P03AtanDown) = N3.frac (15869193211582088909521) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G035082P03AtanDown ^ 2) = (q11EdgeS002G035082P03AtanDown * q11EdgeS002G035082P03AtanDown) := pow_two q11EdgeS002G035082P03AtanDown
  have hBridge10 : (q11EdgeS002G035082P03AtanDown ^ 2) = N3.frac (15869193211582088909521) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (63419000227996532390190107007291508001171474296190051643490799314097280375637940965212481 : Int) * (15869193211582088909521 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (1006408367903445520623573001033049041335899154636125720570224732942364251561176683255535572968820798261348931601 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G035082P03AtanP4 * (q11EdgeS002G035082P03AtanDown ^ 2)) = N3.frac (1006408367903445520623573001033049041335899154636125720570224732942364251561176683255535572968820798261348931601) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1006408367903445520623573001033049041335899154636125720570224732942364251561176683255535572968820798261348931601 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (1006408367903445520623573001033049041335899154636125720570224732942364251561176683255535572968820798261348931601 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G035082P03AtanP4 * (q11EdgeS002G035082P03AtanDown ^ 2)) = q11EdgeS002G035082P03AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G035082P03AtanDown ^ 2) 4 q11EdgeS002G035082P03AtanP4 q11EdgeS002G035082P03AtanP5 q11EdgeS002G035082P03AtanP4_exact hBridge19
private theorem root158SharedFracBridge_ec80169e053fe6ce : q11EdgeS002G035082P03AtanP6 = N3.frac (15970888840012767108793691134674965557495774158285173452207661552992237308264045426025061150101632448300843892057905893169104506673121) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS002G035082P03AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G035082P03AtanP6_exact : (q11EdgeS002G035082P03AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS002G035082P03AtanP6 := by
  have hBridge1 : q11EdgeS002G035082P03AtanP6 = N3.frac (15970888840012767108793691134674965557495774158285173452207661552992237308264045426025061150101632448300843892057905893169104506673121) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_ec80169e053fe6ce
  have hBridge2 : q11EdgeS002G035082P03AtanP5 = N3.frac (1006408367903445520623573001033049041335899154636125720570224732942364251561176683255535572968820798261348931601) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_105762ff30887e7d
  have hBridge3 : q11EdgeS002G035082P03AtanDown = N3.frac (125972986039) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (125972986039 : Int) * (125972986039 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (15869193211582088909521 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G035082P03AtanDown * q11EdgeS002G035082P03AtanDown) = N3.frac (15869193211582088909521) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G035082P03AtanDown ^ 2) = (q11EdgeS002G035082P03AtanDown * q11EdgeS002G035082P03AtanDown) := pow_two q11EdgeS002G035082P03AtanDown
  have hBridge10 : (q11EdgeS002G035082P03AtanDown ^ 2) = N3.frac (15869193211582088909521) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1006408367903445520623573001033049041335899154636125720570224732942364251561176683255535572968820798261348931601 : Int) * (15869193211582088909521 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (15970888840012767108793691134674965557495774158285173452207661552992237308264045426025061150101632448300843892057905893169104506673121 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G035082P03AtanP5 * (q11EdgeS002G035082P03AtanDown ^ 2)) = N3.frac (15970888840012767108793691134674965557495774158285173452207661552992237308264045426025061150101632448300843892057905893169104506673121) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (15970888840012767108793691134674965557495774158285173452207661552992237308264045426025061150101632448300843892057905893169104506673121 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (15970888840012767108793691134674965557495774158285173452207661552992237308264045426025061150101632448300843892057905893169104506673121 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G035082P03AtanP5 * (q11EdgeS002G035082P03AtanDown ^ 2)) = q11EdgeS002G035082P03AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G035082P03AtanDown ^ 2) 5 q11EdgeS002G035082P03AtanP5 q11EdgeS002G035082P03AtanP6 q11EdgeS002G035082P03AtanP5_exact hBridge19
def q11EdgeS002G035082P03AtanSeries : QI := ⟨((17637311047590816581984399368428199857227700825933909339886430883834382732345118395850320261797652387218726391659179153562745681175653228296034283636524180623601 : Rat) / (45045 * 2 ^ 520)), ((17637311047745378216292515548554738238952491036585847084820987574385959706426472688037384202385055311301415695899011075041530316488252870632980711272848056594191 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS002G035082P03AtanShifted : QI := ⟨((17637311047590816581984399368428199857227700825933909339886430883834382732345118395850320261797652387218726391659179153562745681175653228296034283636524180623601 : Rat) / (45045 * 2 ^ 520)), ((17637311047745378216292515548554738238952491036585847084820987574385959706426472688037384202385055311301415695899011075041530316488252870632980711272848056594191 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS002G035082P03AtanPositive : QI := ⟨((4295869584558039895479981231131956906982038085678653548027351471621412321934457865005871423716898259800405897122883548511533256183830023691234812484543483354717205656634280557 : Rat) / (859165191650390625 * 2 ^ 520)), ((4295869584560987924713554729030592707691823347107267041729559246227906557058984619546974708978582133286969409005166186537792972526358801394761344228736407215685480588750468499 : Rat) / (859165191650390625 * 2 ^ 520))⟩
def q11EdgeS002G035082P03AtanValue : QI := ⟨((1601682741887 : Rat) / 1099511627776), ((1601682741889 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_7ad8f35868f19d42 : q11EdgeS002G035082P03AtanSeries.lo = N3.frac (17637311047590816581984399368428199857227700825933909339886430883834382732345118395850320261797652387218726391659179153562745681175653228296034283636524180623601) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G035082P03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_f5b27c37cec5280d : q11EdgeS002G035082P03AtanSeries.hi = N3.frac (17637311047745378216292515548554738238952491036585847084820987574385959706426472688037384202385055311301415695899011075041530316488252870632980711272848056594191) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G035082P03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G035082P03AtanSeries_exact : atser q11EdgeS002G035082P03AtanRatio = q11EdgeS002G035082P03AtanSeries := by
  refine q11Atser082_exact q11EdgeS002G035082P03AtanRatio q11EdgeS002G035082P03AtanDown q11EdgeS002G035082P03AtanUp q11EdgeS002G035082P03AtanH0 q11EdgeS002G035082P03AtanP6 q11EdgeS002G035082P03AtanSeries
    q11EdgeS002G035082P03AtanDown_exact q11EdgeS002G035082P03AtanUp_exact q11EdgeS002G035082P03AtanH0_exact q11EdgeS002G035082P03AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G035082P03AtanDown = N3.frac (125972986039) (1099511627776) := rfl
  have hBridge5 : q11EdgeS002G035082P03AtanUp = N3.frac (15746623255) (137438953472) := rfl
  have hBridge6 : q11EdgeS002G035082P03AtanH0 = N3.frac (8908650982596400792025648500980362495203631909855818383463708658195794682263239715256247098153226041246353565929071950455573) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_0b970bf443361f33
  have hBridge7 : q11EdgeS002G035082P03AtanP6 = N3.frac (15970888840012767108793691134674965557495774158285173452207661552992237308264045426025061150101632448300843892057905893169104506673121) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_ec80169e053fe6ce
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (125972986039 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 125972986039 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS002G035082P03AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (125972986039 : Int) * (8908650982596400792025648500980362495203631909855818383463708658195794682263239715256247098153226041246353565929071950455573 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (1122249365856940028945495561143920482421446327042361915722993319262062266437257537572885551003190606776738135920440846878966397218745347 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS002G035082P03AtanDown * q11EdgeS002G035082P03AtanH0) = N3.frac (1122249365856940028945495561143920482421446327042361915722993319262062266437257537572885551003190606776738135920440846878966397218745347) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (125972986039 : Int) * (15970888840012767108793691134674965557495774158285173452207661552992237308264045426025061150101632448300843892057905893169104506673121 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (2011900556873349215577826047439687504977221009843155131475649182543928169109321533778316835525874227840911596886129002059767427485265054069557719 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS002G035082P03AtanDown * q11EdgeS002G035082P03AtanP6) = N3.frac (2011900556873349215577826047439687504977221009843155131475649182543928169109321533778316835525874227840911596886129002059767427485265054069557719) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (2011900556873349215577826047439687504977221009843155131475649182543928169109321533778316835525874227840911596886129002059767427485265054069557719 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (2011900556873349215577826047439687504977221009843155131475649182543928169109321533778316835525874227840911596886129002059767427485265054069557719 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS002G035082P03AtanDown * q11EdgeS002G035082P03AtanP6) / (13 : Rat)) = N3.frac (2011900556873349215577826047439687504977221009843155131475649182543928169109321533778316835525874227840911596886129002059767427485265054069557719) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((1122249365856940028945495561143920482421446327042361915722993319262062266437257537572885551003190606776738135920440846878966397218745347 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (2011900556873349215577826047439687504977221009843155131475649182543928169109321533778316835525874227840911596886129002059767427485265054069557719 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (17637311047590816581984399368428199857227700825933909339886430883834382732345118395850320261797652387218726391659179153562745681175653228296034283636524180623601 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS002G035082P03AtanDown * q11EdgeS002G035082P03AtanH0) - ((q11EdgeS002G035082P03AtanDown * q11EdgeS002G035082P03AtanP6) / (13 : Rat))) = N3.frac (17637311047590816581984399368428199857227700825933909339886430883834382732345118395850320261797652387218726391659179153562745681175653228296034283636524180623601) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((1122249365856940028945495561143920482421446327042361915722993319262062266437257537572885551003190606776738135920440846878966397218745347 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (2011900556873349215577826047439687504977221009843155131475649182543928169109321533778316835525874227840911596886129002059767427485265054069557719 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (17637311047604759052843531678492154191736457860343401481484643948895508981180147818062247860026736122888920700058116670929166555159927416568507170461226215616271 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS002G035082P03AtanDown * q11EdgeS002G035082P03AtanH0) + ((q11EdgeS002G035082P03AtanDown * q11EdgeS002G035082P03AtanP6) / (13 : Rat))) = N3.frac (17637311047604759052843531678492154191736457860343401481484643948895508981180147818062247860026736122888920700058116670929166555159927416568507170461226215616271) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((15746623255 : Int) * 1099511627776 - (125972986039 : Int) * 137438953472) * (1099511627776 : Int) = (1 : Int) * 137438953472 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS002G035082P03AtanUp - q11EdgeS002G035082P03AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((17637311047604759052843531678492154191736457860343401481484643948895508981180147818062247860026736122888920700058116670929166555159927416568507170461226215616271 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (17637311047745378216292515548554738238952491036585847084820987574385959706426472688037384202385055311301415695899011075041530316488252870632980711272848056594191 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS002G035082P03AtanDown * q11EdgeS002G035082P03AtanH0) + ((q11EdgeS002G035082P03AtanDown * q11EdgeS002G035082P03AtanP6) / (13 : Rat))) + (q11EdgeS002G035082P03AtanUp - q11EdgeS002G035082P03AtanDown)) = N3.frac (17637311047745378216292515548554738238952491036585847084820987574385959706426472688037384202385055311301415695899011075041530316488252870632980711272848056594191) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS002G035082P03AtanSeries.lo = N3.frac (17637311047590816581984399368428199857227700825933909339886430883834382732345118395850320261797652387218726391659179153562745681175653228296034283636524180623601) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7ad8f35868f19d42
  have hBridge52 : q11EdgeS002G035082P03AtanSeries.hi = N3.frac (17637311047745378216292515548554738238952491036585847084820987574385959706426472688037384202385055311301415695899011075041530316488252870632980711272848056594191) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f5b27c37cec5280d
  have hInt53 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (17637311047590816581984399368428199857227700825933909339886430883834382732345118395850320261797652387218726391659179153562745681175653228296034283636524180623601 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (17637311047590816581984399368428199857227700825933909339886430883834382732345118395850320261797652387218726391659179153562745681175653228296034283636524180623601 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS002G035082P03AtanDown * q11EdgeS002G035082P03AtanH0) - ((q11EdgeS002G035082P03AtanDown * q11EdgeS002G035082P03AtanP6) / (13 : Rat))) = q11EdgeS002G035082P03AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (17637311047745378216292515548554738238952491036585847084820987574385959706426472688037384202385055311301415695899011075041530316488252870632980711272848056594191 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (17637311047745378216292515548554738238952491036585847084820987574385959706426472688037384202385055311301415695899011075041530316488252870632980711272848056594191 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS002G035082P03AtanDown * q11EdgeS002G035082P03AtanH0) + ((q11EdgeS002G035082P03AtanDown * q11EdgeS002G035082P03AtanP6) / (13 : Rat))) + (q11EdgeS002G035082P03AtanUp - q11EdgeS002G035082P03AtanDown)) = q11EdgeS002G035082P03AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_e6f456ed4260203c : q11EdgeS002G035082P03AtanShifted.lo = N3.frac (17637311047590816581984399368428199857227700825933909339886430883834382732345118395850320261797652387218726391659179153562745681175653228296034283636524180623601) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G035082P03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_b7293606c31ea0fb : q11EdgeS002G035082P03AtanShifted.hi = N3.frac (17637311047745378216292515548554738238952491036585847084820987574385959706426472688037384202385055311301415695899011075041530316488252870632980711272848056594191) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G035082P03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G035082P03AtanShifted_exact : atanS q11EdgeS002G035082P03AtanReduced = q11EdgeS002G035082P03AtanShifted := by
  refine q11AtanS082_exact q11EdgeS002G035082P03AtanReduced q11EdgeS002G035082P03AtanRatio q11EdgeS002G035082P03AtanIndex q11EdgeS002G035082P03AtanSeries q11EdgeS002G035082P03AtanShifted
    q11EdgeS002G035082P03AtanIndex_exact q11EdgeS002G035082P03AtanRatio_exact q11EdgeS002G035082P03AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G035082P03AtanSeries.lo = N3.frac (17637311047590816581984399368428199857227700825933909339886430883834382732345118395850320261797652387218726391659179153562745681175653228296034283636524180623601) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7ad8f35868f19d42
  have hBridge5 : q11EdgeS002G035082P03AtanSeries.hi = N3.frac (17637311047745378216292515548554738238952491036585847084820987574385959706426472688037384202385055311301415695899011075041530316488252870632980711272848056594191) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f5b27c37cec5280d
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (17637311047590816581984399368428199857227700825933909339886430883834382732345118395850320261797652387218726391659179153562745681175653228296034283636524180623601 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (17637311047590816581984399368428199857227700825933909339886430883834382732345118395850320261797652387218726391659179153562745681175653228296034283636524180623601 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS002G035082P03AtanSeries.lo) = N3.frac (17637311047590816581984399368428199857227700825933909339886430883834382732345118395850320261797652387218726391659179153562745681175653228296034283636524180623601) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (17637311047745378216292515548554738238952491036585847084820987574385959706426472688037384202385055311301415695899011075041530316488252870632980711272848056594191 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (17637311047745378216292515548554738238952491036585847084820987574385959706426472688037384202385055311301415695899011075041530316488252870632980711272848056594191 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS002G035082P03AtanSeries.hi) = N3.frac (17637311047745378216292515548554738238952491036585847084820987574385959706426472688037384202385055311301415695899011075041530316488252870632980711272848056594191) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS002G035082P03AtanShifted.lo = N3.frac (17637311047590816581984399368428199857227700825933909339886430883834382732345118395850320261797652387218726391659179153562745681175653228296034283636524180623601) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e6f456ed4260203c
  have hBridge17 : q11EdgeS002G035082P03AtanShifted.hi = N3.frac (17637311047745378216292515548554738238952491036585847084820987574385959706426472688037384202385055311301415695899011075041530316488252870632980711272848056594191) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b7293606c31ea0fb
  have hInt18 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (17637311047590816581984399368428199857227700825933909339886430883834382732345118395850320261797652387218726391659179153562745681175653228296034283636524180623601 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (17637311047590816581984399368428199857227700825933909339886430883834382732345118395850320261797652387218726391659179153562745681175653228296034283636524180623601 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS002G035082P03AtanSeries.lo) = q11EdgeS002G035082P03AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (17637311047745378216292515548554738238952491036585847084820987574385959706426472688037384202385055311301415695899011075041530316488252870632980711272848056594191 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (17637311047745378216292515548554738238952491036585847084820987574385959706426472688037384202385055311301415695899011075041530316488252870632980711272848056594191 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS002G035082P03AtanSeries.hi) = q11EdgeS002G035082P03AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS002G035082P03AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_75db8cf85bc1864d : q11EdgeS002G035082P03AtanPositive.lo = N3.frac (4295869584558039895479981231131956906982038085678653548027351471621412321934457865005871423716898259800405897122883548511533256183830023691234812484543483354717205656634280557) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G035082P03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_db48f39725ea5b60 : q11EdgeS002G035082P03AtanPositive.hi = N3.frac (4295869584560987924713554729030592707691823347107267041729559246227906557058984619546974708978582133286969409005166186537792972526358801394761344228736407215685480588750468499) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G035082P03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G035082P03AtanPositive_exact : atanP q11EdgeS002G035082P03AtanMagnitude = q11EdgeS002G035082P03AtanPositive := by
  refine q11AtanP082_exact q11EdgeS002G035082P03AtanMagnitude q11EdgeS002G035082P03AtanReduced q11EdgeS002G035082P03AtanShifted q11EdgeS002G035082P03AtanPositive
    q11EdgeS002G035082P03AtanReduced_exact q11EdgeS002G035082P03AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G035082P03AtanMagnitude = N3.frac (739701863659807354973) (84748946887500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (84748946887500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 84748946887499999999 rfl
  have hInt7 : (1 : Int) * 84748946887500000000 < (739701863659807354973 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 654952916772307354972 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS002G035082P03AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS002G035082P03AtanShifted.lo = N3.frac (17637311047590816581984399368428199857227700825933909339886430883834382732345118395850320261797652387218726391659179153562745681175653228296034283636524180623601) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e6f456ed4260203c
  have hBridge24 : q11EdgeS002G035082P03AtanShifted.hi = N3.frac (17637311047745378216292515548554738238952491036585847084820987574385959706426472688037384202385055311301415695899011075041530316488252870632980711272848056594191) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b7293606c31ea0fb
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (17637311047745378216292515548554738238952491036585847084820987574385959706426472688037384202385055311301415695899011075041530316488252870632980711272848056594191 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4295869584558039895479981231131956906982038085678653548027351471621412321934457865005871423716898259800405897122883548511533256183830023691234812484543483354717205656634280557 : Int) * 100000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G035082P03AtanShifted.hi) = N3.frac (4295869584558039895479981231131956906982038085678653548027351471621412321934457865005871423716898259800405897122883548511533256183830023691234812484543483354717205656634280557) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (17637311047590816581984399368428199857227700825933909339886430883834382732345118395850320261797652387218726391659179153562745681175653228296034283636524180623601 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4295869584560987924713554729030592707691823347107267041729559246227906557058984619546974708978582133286969409005166186537792972526358801394761344228736407215685480588750468499 : Int) * 200000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G035082P03AtanShifted.lo) = N3.frac (4295869584560987924713554729030592707691823347107267041729559246227906557058984619546974708978582133286969409005166186537792972526358801394761344228736407215685480588750468499) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS002G035082P03AtanPositive.lo = N3.frac (4295869584558039895479981231131956906982038085678653548027351471621412321934457865005871423716898259800405897122883548511533256183830023691234812484543483354717205656634280557) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_75db8cf85bc1864d
  have hBridge46 : q11EdgeS002G035082P03AtanPositive.hi = N3.frac (4295869584560987924713554729030592707691823347107267041729559246227906557058984619546974708978582133286969409005166186537792972526358801394761344228736407215685480588750468499) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_db48f39725ea5b60
  have hInt47 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (4295869584558039895479981231131956906982038085678653548027351471621412321934457865005871423716898259800405897122883548511533256183830023691234812484543483354717205656634280557 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4295869584558039895479981231131956906982038085678653548027351471621412321934457865005871423716898259800405897122883548511533256183830023691234812484543483354717205656634280557 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G035082P03AtanShifted.hi) = q11EdgeS002G035082P03AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (4295869584560987924713554729030592707691823347107267041729559246227906557058984619546974708978582133286969409005166186537792972526358801394761344228736407215685480588750468499 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4295869584560987924713554729030592707691823347107267041729559246227906557058984619546974708978582133286969409005166186537792972526358801394761344228736407215685480588750468499 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G035082P03AtanShifted.lo) = q11EdgeS002G035082P03AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS002G035082P03AtanValue_exact : atanI q11EdgeS002G035082P03AtanArgument = q11EdgeS002G035082P03AtanValue := by
  refine q11AtanI082_exact q11EdgeS002G035082P03AtanArgument q11EdgeS002G035082P03AtanMagnitude q11EdgeS002G035082P03AtanPositive q11EdgeS002G035082P03AtanValue
    q11EdgeS002G035082P03AtanMagnitude_exact q11EdgeS002G035082P03AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G035082P03AtanArgument = N3.frac (739701863659807354973) (84748946887500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (84748946887500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 84748946887499999999 rfl
  have hInt7 : (0 : Int) * 84748946887500000000 ≤ (739701863659807354973 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 739701863659807354973 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS002G035082P03AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G035082P03AtanPositive.lo = N3.frac (4295869584558039895479981231131956906982038085678653548027351471621412321934457865005871423716898259800405897122883548511533256183830023691234812484543483354717205656634280557) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_75db8cf85bc1864d
  have hBridge10 : q11EdgeS002G035082P03AtanPositive.hi = N3.frac (4295869584560987924713554729030592707691823347107267041729559246227906557058984619546974708978582133286969409005166186537792972526358801394761344228736407215685480588750468499) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_db48f39725ea5b60
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1601682741887 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) ≤ (4295869584558039895479981231131956906982038085678653548027351471621412321934457865005871423716898259800405897122883548511533256183830023691234812484543483354717205656634280557 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1087696824218449344665339208077862538599737297354559845163674003091827828967377281094186944442879295103996937900220010317232928847741560292048455026761938880112748749737951232 rfl
  have hInt13 : (4295869584558039895479981231131956906982038085678653548027351471621412321934457865005871423716898259800405897122883548511533256183830023691234812484543483354717205656634280557 : Int) * 1099511627776 < ((1601682741887 : Int)+1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1861300774435184866029543389794121537632235521925637223681823190425979108213594025400151081733527760073236875830298857654970897574446590309695215478506899519887251250262048767 rfl
  have hBridge14 : (rdn q11EdgeS002G035082P03AtanPositive.lo) = N3.frac (1601682741887) 1099511627776 := root129_rdn_cert (1601682741887 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1601682741889 : Int)-1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) < (4295869584560987924713554729030592707691823347107267041729559246227906557058984619546974708978582133286969409005166186537792972526358801394761344228736407215685480588750468499 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1380091646902445517833621298411007427156294161347157638867171132102506838937279051615154778206767654022464154925917691054874651353665463351602934275551782585878453218101428223 rfl
  have hInt17 : (4295869584560987924713554729030592707691823347107267041729559246227906557058984619546974708978582133286969409005166186537792972526358801394761344228736407215685480588750468499 : Int) * 1099511627776 ≤ (1601682741889 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1568905951751188692861261299460976649075678657933039429978326061415300098243692254879183247969639401154769658804601176917329175068522687250140736229717055814121546781898571776 rfl
  have hBridge18 : (rup q11EdgeS002G035082P03AtanPositive.hi) = N3.frac (1601682741889) 1099511627776 := root129_rup_cert (1601682741889 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS002G035082P03AtanValue.lo = N3.frac (1601682741887) (1099511627776) := rfl
  have hBridge20 : q11EdgeS002G035082P03AtanValue.hi = N3.frac (1601682741889) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1601682741887 : Int) * 1099511627776 = (1601682741887 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS002G035082P03AtanPositive.lo) = q11EdgeS002G035082P03AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1601682741889 : Int) * 1099511627776 = (1601682741889 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS002G035082P03AtanPositive.hi) = q11EdgeS002G035082P03AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS002G035082P03 : EV := ⟨⟨((-252229159939 : Rat) / 549755813888), ((-252229159935 : Rat) / 549755813888)⟩, ⟨((1259211964237 : Rat) / 2199023255552), ((314802991061 : Rat) / 549755813888)⟩, ⟨((1601682741887 : Rat) / 1099511627776), ((1601682741889 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS002G035082P03AtU_exact : edge q11EdgeS002G035082P03U q11EdgeS002G035082Y = q11EdgeS002G035082P03 := by
  refine q11Edge082_exact q11EdgeS002G035082P03U q11EdgeS002G035082Y q11EdgeS002G035082P03LogArgument q11EdgeS002G035082P03AtanArgument q11EdgeS002G035082P03LogValue q11EdgeS002G035082P03AtanValue q11EdgeS002G035082P03
    q11EdgeS002G035082P03LogArgument_exact q11EdgeS002G035082P03AtanArgument_exact q11EdgeS002G035082P03LogValue_exact q11EdgeS002G035082P03AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G035082P03U = N3.frac (2219105590979422064919) (1259861208746875561250) := rfl
  have hBridge5 : q11EdgeS002G035082Y = N3.frac (203397472530000000) (1007888966997500449) := rfl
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
  have hInt17 : 0 < (1259861208746875561250 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1259861208746875561249 rfl
  have hInt18 : (0 : Int) * 1259861208746875561250 ≤ (2219105590979422064919 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2219105590979422064919 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS002G035082P03U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1007888966997500449 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1007888966997500448 rfl
  have hInt22 : (0 : Int) * 1007888966997500449 ≤ (203397472530000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 203397472530000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS002G035082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS002G035082P03LogValue.lo = N3.frac (1259211964237) (1099511627776) := rfl
  have hBridge25 : q11EdgeS002G035082P03LogValue.hi = N3.frac (314802991061) (274877906944) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1259211964237 : Int) * (2199023255552 : Int) = (1259211964237 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G035082P03LogValue.lo) = N3.frac (1259211964237) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (314802991061 : Int) * (549755813888 : Int) = (314802991061 : Int) * 2 * 274877906944 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G035082P03LogValue.hi) = N3.frac (314802991061) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS002G035082P03AtanValue.lo = N3.frac (1601682741887) (1099511627776) := rfl
  have hBridge37 : q11EdgeS002G035082P03AtanValue.hi = N3.frac (1601682741889) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1259211964237 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-939811291315 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G035082P03LogValue.lo) - (1 : Rat)) = N3.frac (-939811291315) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (1259861208746875561250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (554092819360446431001640435712000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (2219105590979422064919 : Int) * (-939811291315 : Int) * (554092819360446431001640435712000 : Int) = (-417108098204541373284785830175697 : Int) * 1259861208746875561250 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS002G035082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G035082P03LogValue.lo) - (1 : Rat))) = N3.frac (-417108098204541373284785830175697) (554092819360446431001640435712000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1007888966997500449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (8657700302506975484400631808 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (203397472530000000 : Int) * (1601682741887 : Int) * (8657700302506975484400631808 : Int) = (2545142355427626272375859375 : Int) * 1007888966997500449 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS002G035082Y * q11EdgeS002G035082P03AtanValue.lo) = N3.frac (2545142355427626272375859375) (8657700302506975484400631808) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (554092819360446431001640435712000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (8657700302506975484400631808 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (554092819360446431001640435712000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-417108098204541373284785830175697 : Int) * 8657700302506975484400631808 + (2545142355427626272375859375 : Int) * 554092819360446431001640435712000) * (554092819360446431001640435712000 : Int) = (-254218987457173291852730830175697 : Int) * 554092819360446431001640435712000 * 8657700302506975484400631808 := rfl
  have hBridge57 : ((q11EdgeS002G035082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G035082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS002G035082Y * q11EdgeS002G035082P03AtanValue.lo)) = N3.frac (-254218987457173291852730830175697) (554092819360446431001640435712000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((314802991061 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-234952822827 : Int) * 549755813888 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G035082P03LogValue.hi) - (1 : Rat)) = N3.frac (-234952822827) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (1259861208746875561250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (692616024200558038752050544640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (2219105590979422064919 : Int) * (-234952822827 : Int) * (692616024200558038752050544640000 : Int) = (-521385122751793281821768299106013 : Int) * 1259861208746875561250 * 549755813888 := rfl
  have hBridge67 : (q11EdgeS002G035082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G035082P03LogValue.hi) - (1 : Rat))) = N3.frac (-521385122751793281821768299106013) (692616024200558038752050544640000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1007888966997500449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (8657700302506975484400631808 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (203397472530000000 : Int) * (1601682741889 : Int) * (8657700302506975484400631808 : Int) = (2545142355430804357884140625 : Int) * 1007888966997500449 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS002G035082Y * q11EdgeS002G035082P03AtanValue.hi) = N3.frac (2545142355430804357884140625) (8657700302506975484400631808) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (692616024200558038752050544640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (8657700302506975484400631808 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (692616024200558038752050544640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-521385122751793281821768299106013 : Int) * 8657700302506975484400631808 + (2545142355430804357884140625 : Int) * 692616024200558038752050544640000) * (692616024200558038752050544640000 : Int) = (-317773734317328933191037049106013 : Int) * 692616024200558038752050544640000 * 8657700302506975484400631808 := rfl
  have hBridge77 : ((q11EdgeS002G035082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G035082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS002G035082Y * q11EdgeS002G035082P03AtanValue.hi)) = N3.frac (-317773734317328933191037049106013) (692616024200558038752050544640000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (554092819360446431001640435712000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-504458319878 : Int) * 554092819360446431001640435712000 ≤ (-254218987457173291852730830175697 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 431823858400592903882962137776128 rfl
  have hInt80 : (-254218987457173291852730830175697 : Int) * 1099511627776 < ((-504458319878 : Int)+1) * 554092819360446431001640435712000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 122268960959853527118678297935871 rfl
  have hBridge81 : (rdn ((q11EdgeS002G035082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G035082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS002G035082Y * q11EdgeS002G035082P03AtanValue.lo))) = N3.frac (-504458319878) 1099511627776 := root129_rdn_cert (-504458319878 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (692616024200558038752050544640000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-504458319870 : Int)-1) * 692616024200558038752050544640000 < (-317773734317328933191037049106013 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 240896712183627469088885322022911 rfl
  have hInt84 : (-317773734317328933191037049106013 : Int) * 1099511627776 ≤ (-504458319870 : Int) * 692616024200558038752050544640000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 451719312016930569663165222617088 rfl
  have hBridge85 : (rup ((q11EdgeS002G035082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G035082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS002G035082Y * q11EdgeS002G035082P03AtanValue.hi))) = N3.frac (-504458319870) 1099511627776 := root129_rup_cert (-504458319870 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS002G035082P03.g.lo = N3.frac (-252229159939) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-504458319878 : Int) * 549755813888 = (-252229159939 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS002G035082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G035082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS002G035082Y * q11EdgeS002G035082P03AtanValue.lo))) = q11EdgeS002G035082P03.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS002G035082P03.g.hi = N3.frac (-252229159935) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-504458319870 : Int) * 549755813888 = (-252229159935 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS002G035082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G035082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS002G035082Y * q11EdgeS002G035082P03AtanValue.hi))) = q11EdgeS002G035082P03.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS002G035082P03.l.lo = N3.frac (1259211964237) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1259211964237 : Int) * 2199023255552 = (1259211964237 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G035082P03LogValue.lo) = q11EdgeS002G035082P03.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS002G035082P03.l.hi = N3.frac (314802991061) (549755813888) := rfl
  have hInt102 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (314802991061 : Int) * 549755813888 = (314802991061 : Int) * 549755813888 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G035082P03LogValue.hi) = q11EdgeS002G035082P03.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS002G035082P03.a.lo = N3.frac (1601682741887) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1601682741887 : Int) * 1099511627776 = (1601682741887 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS002G035082P03AtanValue.lo = q11EdgeS002G035082P03.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS002G035082P03.a.hi = N3.frac (1601682741889) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1601682741889 : Int) * 1099511627776 = (1601682741889 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS002G035082P03AtanValue.hi = q11EdgeS002G035082P03.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS002G035082P03_exact : edge (q11EdgeS002G035082X - pinnedEdge 3) q11EdgeS002G035082Y = q11EdgeS002G035082P03 := by
  rw [q11EdgeS002G035082P03U_exact]
  exact q11EdgeS002G035082P03AtU_exact

end Li2Lean.P0.Q11Data
end
