/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S002G026.Coordinates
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
def q11EdgeS002G026082E0U : Rat := ((12026966687917551602929 : Rat) / 5033510732905781605000)
def q11EdgeS002G026082E0LogArgument : Rat := ((145526595884434527667805470196483577281379041 : Rat) / 25336230298277698684051810035956376025000000)
def q11EdgeS002G026082E0AtanArgument : Rat := ((12026966687917551602929 : Rat) / 937373016550000000000)
theorem q11EdgeS002G026082E0U_exact : q11EdgeS002G026082X = q11EdgeS002G026082E0U := by
  have hBridge1 : q11EdgeS002G026082X = N3.frac (12026966687917551602929) (5033510732905781605000) := rfl
  have hBridge2 : q11EdgeS002G026082E0U = N3.frac (12026966687917551602929) (5033510732905781605000) := rfl
  have hInt3 : (5033510732905781605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5033510732905781605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (12026966687917551602929 : Int) * 5033510732905781605000 = (12026966687917551602929 : Int) * 5033510732905781605000 := rfl
  have hBridge6 : q11EdgeS002G026082X = q11EdgeS002G026082E0U := by simpa only [hBridge1, hBridge2] using N3.eq hInt3 hInt4 hInt5
  exact hBridge6
theorem q11EdgeS002G026082E0LogArgument_exact : q11EdgeS002G026082E0U ^ 2 + q11EdgeS002G026082Y ^ 2 = q11EdgeS002G026082E0LogArgument := by
  have hBridge1 : q11EdgeS002G026082E0U = N3.frac (12026966687917551602929) (5033510732905781605000) := rfl
  have hInt2 : (5033510732905781605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5033510732905781605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (25336230298277698684051810035956376025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (12026966687917551602929 : Int) * (12026966687917551602929 : Int) * (25336230298277698684051810035956376025000000 : Int) = (144647927712278481093902970196483577281379041 : Int) * 5033510732905781605000 * 5033510732905781605000 := rfl
  have hBridge6 : (q11EdgeS002G026082E0U * q11EdgeS002G026082E0U) = N3.frac (144647927712278481093902970196483577281379041) (25336230298277698684051810035956376025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G026082E0U ^ 2) = (q11EdgeS002G026082E0U * q11EdgeS002G026082E0U) := pow_two q11EdgeS002G026082E0U
  have hBridge8 : (q11EdgeS002G026082E0U ^ 2) = N3.frac (144647927712278481093902970196483577281379041) (25336230298277698684051810035956376025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G026082Y = N3.frac (187474603310000000) (1006702146581156321) := rfl
  have hInt10 : (1006702146581156321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1006702146581156321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1013449211931107947362072401438255041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (187474603310000000 : Int) * (187474603310000000 : Int) * (1013449211931107947362072401438255041 : Int) = (35146726886241862956100000000000000 : Int) * 1006702146581156321 * 1006702146581156321 := rfl
  have hBridge14 : (q11EdgeS002G026082Y * q11EdgeS002G026082Y) = N3.frac (35146726886241862956100000000000000) (1013449211931107947362072401438255041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS002G026082Y ^ 2) = (q11EdgeS002G026082Y * q11EdgeS002G026082Y) := pow_two q11EdgeS002G026082Y
  have hBridge16 : (q11EdgeS002G026082Y ^ 2) = N3.frac (35146726886241862956100000000000000) (1013449211931107947362072401438255041) := hBridge15.trans hBridge14
  have hInt17 : (25336230298277698684051810035956376025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1013449211931107947362072401438255041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (25336230298277698684051810035956376025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((144647927712278481093902970196483577281379041 : Int) * 1013449211931107947362072401438255041 + (35146726886241862956100000000000000 : Int) * 25336230298277698684051810035956376025000000) * (25336230298277698684051810035956376025000000 : Int) = (145526595884434527667805470196483577281379041 : Int) * 25336230298277698684051810035956376025000000 * 1013449211931107947362072401438255041 := rfl
  have hBridge21 : ((q11EdgeS002G026082E0U ^ 2) + (q11EdgeS002G026082Y ^ 2)) = N3.frac (145526595884434527667805470196483577281379041) (25336230298277698684051810035956376025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS002G026082E0LogArgument = N3.frac (145526595884434527667805470196483577281379041) (25336230298277698684051810035956376025000000) := rfl
  have hInt23 : (25336230298277698684051810035956376025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (25336230298277698684051810035956376025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (145526595884434527667805470196483577281379041 : Int) * 25336230298277698684051810035956376025000000 = (145526595884434527667805470196483577281379041 : Int) * 25336230298277698684051810035956376025000000 := rfl
  have hBridge26 : ((q11EdgeS002G026082E0U ^ 2) + (q11EdgeS002G026082Y ^ 2)) = q11EdgeS002G026082E0LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS002G026082E0AtanArgument_exact : q11EdgeS002G026082E0U / q11EdgeS002G026082Y = q11EdgeS002G026082E0AtanArgument := by
  have hBridge1 : q11EdgeS002G026082E0U = N3.frac (12026966687917551602929) (5033510732905781605000) := rfl
  have hBridge2 : q11EdgeS002G026082Y = N3.frac (187474603310000000) (1006702146581156321) := rfl
  have hInt3 : (5033510732905781605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1006702146581156321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (937373016550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (187474603310000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (12026966687917551602929 : Int) * 1006702146581156321 * (937373016550000000000 : Int) = (12026966687917551602929 : Int) * 5033510732905781605000 * (187474603310000000 : Int) := rfl
  have hBridge8 : (q11EdgeS002G026082E0U / q11EdgeS002G026082Y) = N3.frac (12026966687917551602929) (937373016550000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS002G026082E0AtanArgument = N3.frac (12026966687917551602929) (937373016550000000000) := rfl
  have hInt10 : (937373016550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (937373016550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (12026966687917551602929 : Int) * 937373016550000000000 = (12026966687917551602929 : Int) * 937373016550000000000 := rfl
  have hBridge13 : (q11EdgeS002G026082E0U / q11EdgeS002G026082Y) = q11EdgeS002G026082E0AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS002G026082E0LogK : Int := 3
def q11EdgeS002G026082E0LogDown : Rat := ((394711896861 : Rat) / 549755813888)
def q11EdgeS002G026082E0LogUp : Rat := ((789423793723 : Rat) / 1099511627776)
def q11EdgeS002G026082E0LogY : Rat := ((-155043917027 : Rat) / 944467710749)
theorem q11EdgeS002G026082E0LogK_exact : logRed q11EdgeS002G026082E0LogArgument = q11EdgeS002G026082E0LogK := by
  have hBridge1 : q11EdgeS002G026082E0LogArgument = N3.frac (145526595884434527667805470196483577281379041) (25336230298277698684051810035956376025000000) := rfl
  have hInt2 : (25336230298277698684051810035956376025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (4401038810819980996996094745323445835838561 : Int) * 145526595884434527667805470196483577281379041 + (-25278748612316225131301904044557501335835629 : Int) * 25336230298277698684051810035956376025000000 = 1 := rfl
  have hBridge4 : q11EdgeS002G026082E0LogArgument.num = (145526595884434527667805470196483577281379041 : Int) ∧ q11EdgeS002G026082E0LogArgument.den = (25336230298277698684051810035956376025000000 : Nat) := N3.canonical hInt2 (4401038810819980996996094745323445835838561) (-25278748612316225131301904044557501335835629) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 146 ≤ 145526595884434527667805470196483577281379041 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (145526595884434527667805470196483577281379041 : Nat) < 2 ^ (146 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 145526595884434527667805470196483577281379041 = 146 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 25336230298277698684051810035956376025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (25336230298277698684051810035956376025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 25336230298277698684051810035956376025000000 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt12 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt13 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge14 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := hBridge14
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge11
  have hInt17 : (25336230298277698684051810035956376025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (101344921193110794736207240143825504100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (145526595884434527667805470196483577281379041 : Int) * 1 * (101344921193110794736207240143825504100000000 : Int) = (145526595884434527667805470196483577281379041 : Int) * 25336230298277698684051810035956376025000000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS002G026082E0LogArgument / pow2z (2 : Int)) = N3.frac (145526595884434527667805470196483577281379041) (101344921193110794736207240143825504100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (101344921193110794736207240143825504100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 101344921193110794736207240143825504099999999 rfl
  have hInt41 : (4 : Int) * 101344921193110794736207240143825504100000000 < (145526595884434527667805470196483577281379041 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 31200102880860404058587450014148715444137122 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS002G026082E0LogArgument / pow2z (2 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (146 : Int) - 144 = 2 := rfl
  have he : (Nat.log2 q11EdgeS002G026082E0LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS002G026082E0LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 145526595884434527667805470196483577281379041 : Int) - (Nat.log2 25336230298277698684051810035956376025000000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS002G026082E0LogArgument (2) he hBridge42
theorem q11EdgeS002G026082E0LogDown_exact : rdn (q11EdgeS002G026082E0LogArgument / pow2z q11EdgeS002G026082E0LogK) = q11EdgeS002G026082E0LogDown := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G026082E0LogK = pow2z (3 : Int) := by simp only [q11EdgeS002G026082E0LogK]
  have hBridge8 : pow2z q11EdgeS002G026082E0LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G026082E0LogArgument = N3.frac (145526595884434527667805470196483577281379041) (25336230298277698684051810035956376025000000) := rfl
  have hInt10 : (25336230298277698684051810035956376025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (202689842386221589472414480287651008200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (145526595884434527667805470196483577281379041 : Int) * 1 * (202689842386221589472414480287651008200000000 : Int) = (145526595884434527667805470196483577281379041 : Int) * 25336230298277698684051810035956376025000000 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS002G026082E0LogArgument / pow2z q11EdgeS002G026082E0LogK) = N3.frac (145526595884434527667805470196483577281379041) (202689842386221589472414480287651008200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (202689842386221589472414480287651008200000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (789423793722 : Int) * 202689842386221589472414480287651008200000000 ≤ (145526595884434527667805470196483577281379041 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 149465594672206029568267886698431623559842816 rfl
  have hInt18 : (145526595884434527667805470196483577281379041 : Int) * 1099511627776 < ((789423793722 : Int)+1) * 202689842386221589472414480287651008200000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 53224247714015559904146593589219384640157183 rfl
  have hBridge19 : (rdn (q11EdgeS002G026082E0LogArgument / pow2z q11EdgeS002G026082E0LogK)) = N3.frac (789423793722) 1099511627776 := root129_rdn_cert (789423793722 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G026082E0LogDown = N3.frac (394711896861) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (789423793722 : Int) * 549755813888 = (394711896861 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS002G026082E0LogArgument / pow2z q11EdgeS002G026082E0LogK)) = q11EdgeS002G026082E0LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G026082E0LogUp_exact : rup (q11EdgeS002G026082E0LogArgument / pow2z q11EdgeS002G026082E0LogK) = q11EdgeS002G026082E0LogUp := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G026082E0LogK = pow2z (3 : Int) := by simp only [q11EdgeS002G026082E0LogK]
  have hBridge8 : pow2z q11EdgeS002G026082E0LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G026082E0LogArgument = N3.frac (145526595884434527667805470196483577281379041) (25336230298277698684051810035956376025000000) := rfl
  have hInt10 : (25336230298277698684051810035956376025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (202689842386221589472414480287651008200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (145526595884434527667805470196483577281379041 : Int) * 1 * (202689842386221589472414480287651008200000000 : Int) = (145526595884434527667805470196483577281379041 : Int) * 25336230298277698684051810035956376025000000 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS002G026082E0LogArgument / pow2z q11EdgeS002G026082E0LogK) = N3.frac (145526595884434527667805470196483577281379041) (202689842386221589472414480287651008200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (202689842386221589472414480287651008200000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((789423793723 : Int)-1) * 202689842386221589472414480287651008200000000 < (145526595884434527667805470196483577281379041 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 149465594672206029568267886698431623559842815 rfl
  have hInt18 : (145526595884434527667805470196483577281379041 : Int) * 1099511627776 ≤ (789423793723 : Int) * 202689842386221589472414480287651008200000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 53224247714015559904146593589219384640157184 rfl
  have hBridge19 : (rup (q11EdgeS002G026082E0LogArgument / pow2z q11EdgeS002G026082E0LogK)) = N3.frac (789423793723) 1099511627776 := root129_rup_cert (789423793723 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G026082E0LogUp = N3.frac (789423793723) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (789423793723 : Int) * 1099511627776 = (789423793723 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS002G026082E0LogArgument / pow2z q11EdgeS002G026082E0LogK)) = q11EdgeS002G026082E0LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G026082E0LogY_exact : logCoordinate q11EdgeS002G026082E0LogDown = q11EdgeS002G026082E0LogY := by
  have hBridge1 : q11EdgeS002G026082E0LogDown = N3.frac (394711896861) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((394711896861 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-155043917027 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS002G026082E0LogDown - (1 : Rat)) = N3.frac (-155043917027) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((394711896861 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (944467710749 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS002G026082E0LogDown + (1 : Rat)) = N3.frac (944467710749) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (944467710749 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (944467710749 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-155043917027 : Int) * 549755813888 * (944467710749 : Int) = (-155043917027 : Int) * 549755813888 * (944467710749 : Int) := rfl
  have hBridge19 : ((q11EdgeS002G026082E0LogDown - (1 : Rat)) / (q11EdgeS002G026082E0LogDown + (1 : Rat))) = N3.frac (-155043917027) (944467710749) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS002G026082E0LogDown = ((q11EdgeS002G026082E0LogDown - (1 : Rat)) / (q11EdgeS002G026082E0LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS002G026082E0LogDown = N3.frac (-155043917027) (944467710749) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS002G026082E0LogY = N3.frac (-155043917027) (944467710749) := rfl
  have hInt23 : (944467710749 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (944467710749 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-155043917027 : Int) * 944467710749 = (-155043917027 : Int) * 944467710749 := rfl
  have hBridge26 : logCoordinate q11EdgeS002G026082E0LogDown = q11EdgeS002G026082E0LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS002G026082E0LogH0 : Rat := ((1974794519591165489243218704625187211553803445247935435501792771616768021102986720850634668732968170018242439016320609276748 : Rat) / 1956925932672224486360368199138579383813695813679057159035131487782803040731769089484708191488717746988829848158376342828465)
def q11EdgeS002G026082E0LogH1 : Rat := ((743328433093488990757107382899654825876768403224074266048472586635084438215031173507004127497919427 : Rat) / 2193815792752150730088468814819554466176733910767730578905753128149193634488907412038581065744263465)
def q11EdgeS002G026082E0LogH2 : Rat := ((501547263463395056388145186051617570660911602437978696027943411683474614368 : Rat) / 2459381651689150898461139190200980692932978367869092073725649284837810698465)
def q11EdgeS002G026082E0LogH3 : Rat := ((80461645897224659408426461084593241333756843466015 : Rat) / 551418959481307725546125673803324572005785508426693)
def q11EdgeS002G026082E0LogH4 : Rat := ((10028559368985701376219572 : Rat) / 88309906408098216283959099)
def q11EdgeS002G026082E0LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G026082E0LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G026082E0LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G026082E0LogP1 : Rat := ((24038616207075260518729 : Rat) / 892019256647456730141001)
def q11EdgeS002G026082E0LogP2 : Rat := ((577855069151061384299537997027485358159775441 : Rat) / 795698354229881277844337191635388992793341282001)
def q11EdgeS002G026082E0LogP3 : Rat := ((13890836230635299596129220483400531401086111819628729339551814734489 : Rat) / 709778254455743405039289809581812609793067350034370006847229230833423001)
def q11EdgeS002G026082E0LogP4 : Rat := ((333916480943577934318109633707371397944656161117061427754109616047034488416513947546744481 : Rat) / 633135870924141624845156945113868532807138213785780830853031205815063097976596655710990206564001)
def q11EdgeS002G026082E0LogP5 : Rat := ((8026890130619829912034867653158870803932167038471368768543714870307722174702392783999099752556635053615277884649 : Rat) / 564769388938592925356527618799012809181441793269569165666704614078731036286224845450132234195878137659113953292460705001)
def q11EdgeS002G026082E0LogP6 : Rat := ((192955331186330298194035892881798381032734509371780865929233006982101363265106254709843127627338895783666960798817958446741165566091121 : Rat) / 503785170498242032809305896126749016870990788878636779861598328626472145647645466280247577976316958474719943876272336668409567497632358595846001)
theorem q11EdgeS002G026082E0LogH6_exact : hsum (q11EdgeS002G026082E0LogY ^ 2) 6 0 = q11EdgeS002G026082E0LogH6 := by
  have hBridge1 : q11EdgeS002G026082E0LogY = N3.frac (-155043917027) (944467710749) := rfl
  have hInt2 : (944467710749 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (944467710749 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (892019256647456730141001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-155043917027 : Int) * (-155043917027 : Int) * (892019256647456730141001 : Int) = (24038616207075260518729 : Int) * 944467710749 * 944467710749 := rfl
  have hBridge6 : (q11EdgeS002G026082E0LogY * q11EdgeS002G026082E0LogY) = N3.frac (24038616207075260518729) (892019256647456730141001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G026082E0LogY ^ 2) = (q11EdgeS002G026082E0LogY * q11EdgeS002G026082E0LogY) := pow_two q11EdgeS002G026082E0LogY
  have hBridge8 : (q11EdgeS002G026082E0LogY ^ 2) = N3.frac (24038616207075260518729) (892019256647456730141001) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G026082E0LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS002G026082E0LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS002G026082E0LogH5_exact : hsum (q11EdgeS002G026082E0LogY ^ 2) 5 1 = q11EdgeS002G026082E0LogH5 := by
  have hBridge1 : q11EdgeS002G026082E0LogY = N3.frac (-155043917027) (944467710749) := rfl
  have hInt2 : (944467710749 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (944467710749 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (892019256647456730141001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-155043917027 : Int) * (-155043917027 : Int) * (892019256647456730141001 : Int) = (24038616207075260518729 : Int) * 944467710749 * 944467710749 := rfl
  have hBridge6 : (q11EdgeS002G026082E0LogY * q11EdgeS002G026082E0LogY) = N3.frac (24038616207075260518729) (892019256647456730141001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G026082E0LogY ^ 2) = (q11EdgeS002G026082E0LogY * q11EdgeS002G026082E0LogY) := pow_two q11EdgeS002G026082E0LogY
  have hBridge8 : (q11EdgeS002G026082E0LogY ^ 2) = N3.frac (24038616207075260518729) (892019256647456730141001) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G026082E0LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G026082E0LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (892019256647456730141001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (24038616207075260518729 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 892019256647456730141001 * 1 := rfl
  have hBridge23 : ((q11EdgeS002G026082E0LogY ^ 2) * q11EdgeS002G026082E0LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G026082E0LogY ^ 2) * q11EdgeS002G026082E0LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G026082E0LogY ^ 2) * q11EdgeS002G026082E0LogH6)) = q11EdgeS002G026082E0LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G026082E0LogY ^ 2) 5 0 q11EdgeS002G026082E0LogH6 q11EdgeS002G026082E0LogH5 q11EdgeS002G026082E0LogH6_exact hBridge32
theorem q11EdgeS002G026082E0LogH4_exact : hsum (q11EdgeS002G026082E0LogY ^ 2) 4 2 = q11EdgeS002G026082E0LogH4 := by
  have hBridge1 : q11EdgeS002G026082E0LogY = N3.frac (-155043917027) (944467710749) := rfl
  have hInt2 : (944467710749 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (944467710749 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (892019256647456730141001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-155043917027 : Int) * (-155043917027 : Int) * (892019256647456730141001 : Int) = (24038616207075260518729 : Int) * 944467710749 * 944467710749 := rfl
  have hBridge6 : (q11EdgeS002G026082E0LogY * q11EdgeS002G026082E0LogY) = N3.frac (24038616207075260518729) (892019256647456730141001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G026082E0LogY ^ 2) = (q11EdgeS002G026082E0LogY * q11EdgeS002G026082E0LogY) := pow_two q11EdgeS002G026082E0LogY
  have hBridge8 : (q11EdgeS002G026082E0LogY ^ 2) = N3.frac (24038616207075260518729) (892019256647456730141001) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G026082E0LogH4 = N3.frac (10028559368985701376219572) (88309906408098216283959099) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G026082E0LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (892019256647456730141001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (9812211823122024031551011 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (24038616207075260518729 : Int) * (1 : Int) * (9812211823122024031551011 : Int) = (24038616207075260518729 : Int) * 892019256647456730141001 * 11 := rfl
  have hBridge23 : ((q11EdgeS002G026082E0LogY ^ 2) * q11EdgeS002G026082E0LogH5) = N3.frac (24038616207075260518729) (9812211823122024031551011) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (9812211823122024031551011 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (88309906408098216283959099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 9812211823122024031551011 + (24038616207075260518729 : Int) * 9) * (88309906408098216283959099 : Int) = (10028559368985701376219572 : Int) * 9 * 9812211823122024031551011 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G026082E0LogY ^ 2) * q11EdgeS002G026082E0LogH5)) = N3.frac (10028559368985701376219572) (88309906408098216283959099) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (88309906408098216283959099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (88309906408098216283959099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (10028559368985701376219572 : Int) * 88309906408098216283959099 = (10028559368985701376219572 : Int) * 88309906408098216283959099 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G026082E0LogY ^ 2) * q11EdgeS002G026082E0LogH5)) = q11EdgeS002G026082E0LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G026082E0LogY ^ 2) 4 1 q11EdgeS002G026082E0LogH5 q11EdgeS002G026082E0LogH4 q11EdgeS002G026082E0LogH5_exact hBridge32
theorem q11EdgeS002G026082E0LogH3_exact : hsum (q11EdgeS002G026082E0LogY ^ 2) 3 3 = q11EdgeS002G026082E0LogH3 := by
  have hBridge1 : q11EdgeS002G026082E0LogY = N3.frac (-155043917027) (944467710749) := rfl
  have hInt2 : (944467710749 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (944467710749 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (892019256647456730141001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-155043917027 : Int) * (-155043917027 : Int) * (892019256647456730141001 : Int) = (24038616207075260518729 : Int) * 944467710749 * 944467710749 := rfl
  have hBridge6 : (q11EdgeS002G026082E0LogY * q11EdgeS002G026082E0LogY) = N3.frac (24038616207075260518729) (892019256647456730141001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G026082E0LogY ^ 2) = (q11EdgeS002G026082E0LogY * q11EdgeS002G026082E0LogY) := pow_two q11EdgeS002G026082E0LogY
  have hBridge8 : (q11EdgeS002G026082E0LogY ^ 2) = N3.frac (24038616207075260518729) (892019256647456730141001) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G026082E0LogH3 = N3.frac (80461645897224659408426461084593241333756843466015) (551418959481307725546125673803324572005785508426693) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G026082E0LogH4 = N3.frac (10028559368985701376219572) (88309906408098216283959099) := rfl
  have hInt19 : (892019256647456730141001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (88309906408098216283959099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (78774137068758246506589381971903510286540786918099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (24038616207075260518729 : Int) * (10028559368985701376219572 : Int) * (78774137068758246506589381971903510286540786918099 : Int) = (241072689780916128833868444669961578173722363988 : Int) * 892019256647456730141001 * 88309906408098216283959099 := rfl
  have hBridge23 : ((q11EdgeS002G026082E0LogY ^ 2) * q11EdgeS002G026082E0LogH4) = N3.frac (241072689780916128833868444669961578173722363988) (78774137068758246506589381971903510286540786918099) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (78774137068758246506589381971903510286540786918099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (551418959481307725546125673803324572005785508426693 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 78774137068758246506589381971903510286540786918099 + (241072689780916128833868444669961578173722363988 : Int) * 7) * (551418959481307725546125673803324572005785508426693 : Int) = (80461645897224659408426461084593241333756843466015 : Int) * 7 * 78774137068758246506589381971903510286540786918099 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G026082E0LogY ^ 2) * q11EdgeS002G026082E0LogH4)) = N3.frac (80461645897224659408426461084593241333756843466015) (551418959481307725546125673803324572005785508426693) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (551418959481307725546125673803324572005785508426693 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (551418959481307725546125673803324572005785508426693 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (80461645897224659408426461084593241333756843466015 : Int) * 551418959481307725546125673803324572005785508426693 = (80461645897224659408426461084593241333756843466015 : Int) * 551418959481307725546125673803324572005785508426693 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G026082E0LogY ^ 2) * q11EdgeS002G026082E0LogH4)) = q11EdgeS002G026082E0LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G026082E0LogY ^ 2) 3 2 q11EdgeS002G026082E0LogH4 q11EdgeS002G026082E0LogH3 q11EdgeS002G026082E0LogH4_exact hBridge32
theorem q11EdgeS002G026082E0LogH2_exact : hsum (q11EdgeS002G026082E0LogY ^ 2) 2 4 = q11EdgeS002G026082E0LogH2 := by
  have hBridge1 : q11EdgeS002G026082E0LogY = N3.frac (-155043917027) (944467710749) := rfl
  have hInt2 : (944467710749 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (944467710749 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (892019256647456730141001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-155043917027 : Int) * (-155043917027 : Int) * (892019256647456730141001 : Int) = (24038616207075260518729 : Int) * 944467710749 * 944467710749 := rfl
  have hBridge6 : (q11EdgeS002G026082E0LogY * q11EdgeS002G026082E0LogY) = N3.frac (24038616207075260518729) (892019256647456730141001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G026082E0LogY ^ 2) = (q11EdgeS002G026082E0LogY * q11EdgeS002G026082E0LogY) := pow_two q11EdgeS002G026082E0LogY
  have hBridge8 : (q11EdgeS002G026082E0LogY ^ 2) = N3.frac (24038616207075260518729) (892019256647456730141001) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G026082E0LogH2 = N3.frac (501547263463395056388145186051617570660911602437978696027943411683474614368) (2459381651689150898461139190200980692932978367869092073725649284837810698465) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G026082E0LogH3 = N3.frac (80461645897224659408426461084593241333756843466015) (551418959481307725546125673803324572005785508426693) := rfl
  have hInt19 : (892019256647456730141001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (551418959481307725546125673803324572005785508426693 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (491876330337830179692227838040196138586595673573818414745129856967562139693 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (24038616207075260518729 : Int) * (80461645897224659408426461084593241333756843466015 : Int) * (491876330337830179692227838040196138586595673573818414745129856967562139693 : Int) = (1934186625112975339183469602284286414863185772832056256562710943182494935 : Int) * 892019256647456730141001 * 551418959481307725546125673803324572005785508426693 := rfl
  have hBridge23 : ((q11EdgeS002G026082E0LogY ^ 2) * q11EdgeS002G026082E0LogH3) = N3.frac (1934186625112975339183469602284286414863185772832056256562710943182494935) (491876330337830179692227838040196138586595673573818414745129856967562139693) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (491876330337830179692227838040196138586595673573818414745129856967562139693 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2459381651689150898461139190200980692932978367869092073725649284837810698465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 491876330337830179692227838040196138586595673573818414745129856967562139693 + (1934186625112975339183469602284286414863185772832056256562710943182494935 : Int) * 5) * (2459381651689150898461139190200980692932978367869092073725649284837810698465 : Int) = (501547263463395056388145186051617570660911602437978696027943411683474614368 : Int) * 5 * 491876330337830179692227838040196138586595673573818414745129856967562139693 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G026082E0LogY ^ 2) * q11EdgeS002G026082E0LogH3)) = N3.frac (501547263463395056388145186051617570660911602437978696027943411683474614368) (2459381651689150898461139190200980692932978367869092073725649284837810698465) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2459381651689150898461139190200980692932978367869092073725649284837810698465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2459381651689150898461139190200980692932978367869092073725649284837810698465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (501547263463395056388145186051617570660911602437978696027943411683474614368 : Int) * 2459381651689150898461139190200980692932978367869092073725649284837810698465 = (501547263463395056388145186051617570660911602437978696027943411683474614368 : Int) * 2459381651689150898461139190200980692932978367869092073725649284837810698465 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G026082E0LogY ^ 2) * q11EdgeS002G026082E0LogH3)) = q11EdgeS002G026082E0LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G026082E0LogY ^ 2) 2 3 q11EdgeS002G026082E0LogH3 q11EdgeS002G026082E0LogH2 q11EdgeS002G026082E0LogH3_exact hBridge32
theorem q11EdgeS002G026082E0LogH1_exact : hsum (q11EdgeS002G026082E0LogY ^ 2) 1 5 = q11EdgeS002G026082E0LogH1 := by
  have hBridge1 : q11EdgeS002G026082E0LogY = N3.frac (-155043917027) (944467710749) := rfl
  have hInt2 : (944467710749 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (944467710749 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (892019256647456730141001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-155043917027 : Int) * (-155043917027 : Int) * (892019256647456730141001 : Int) = (24038616207075260518729 : Int) * 944467710749 * 944467710749 := rfl
  have hBridge6 : (q11EdgeS002G026082E0LogY * q11EdgeS002G026082E0LogY) = N3.frac (24038616207075260518729) (892019256647456730141001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G026082E0LogY ^ 2) = (q11EdgeS002G026082E0LogY * q11EdgeS002G026082E0LogY) := pow_two q11EdgeS002G026082E0LogY
  have hBridge8 : (q11EdgeS002G026082E0LogY ^ 2) = N3.frac (24038616207075260518729) (892019256647456730141001) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G026082E0LogH1 = N3.frac (743328433093488990757107382899654825876768403224074266048472586635084438215031173507004127497919427) (2193815792752150730088468814819554466176733910767730578905753128149193634488907412038581065744263465) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G026082E0LogH2 = N3.frac (501547263463395056388145186051617570660911602437978696027943411683474614368) (2459381651689150898461139190200980692932978367869092073725649284837810698465) := rfl
  have hInt19 : (892019256647456730141001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2459381651689150898461139190200980692932978367869092073725649284837810698465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2193815792752150730088468814819554466176733910767730578905753128149193634488907412038581065744263465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (24038616207075260518729 : Int) * (501547263463395056388145186051617570660911602437978696027943411683474614368 : Int) * (2193815792752150730088468814819554466176733910767730578905753128149193634488907412038581065744263465 : Int) = (12056502176105414060951111293136670484523766301497406413221543918686560052062036160810438916498272 : Int) * 892019256647456730141001 * 2459381651689150898461139190200980692932978367869092073725649284837810698465 := rfl
  have hBridge23 : ((q11EdgeS002G026082E0LogY ^ 2) * q11EdgeS002G026082E0LogH2) = N3.frac (12056502176105414060951111293136670484523766301497406413221543918686560052062036160810438916498272) (2193815792752150730088468814819554466176733910767730578905753128149193634488907412038581065744263465) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2193815792752150730088468814819554466176733910767730578905753128149193634488907412038581065744263465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2193815792752150730088468814819554466176733910767730578905753128149193634488907412038581065744263465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2193815792752150730088468814819554466176733910767730578905753128149193634488907412038581065744263465 + (12056502176105414060951111293136670484523766301497406413221543918686560052062036160810438916498272 : Int) * 3) * (2193815792752150730088468814819554466176733910767730578905753128149193634488907412038581065744263465 : Int) = (743328433093488990757107382899654825876768403224074266048472586635084438215031173507004127497919427 : Int) * 3 * 2193815792752150730088468814819554466176733910767730578905753128149193634488907412038581065744263465 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G026082E0LogY ^ 2) * q11EdgeS002G026082E0LogH2)) = N3.frac (743328433093488990757107382899654825876768403224074266048472586635084438215031173507004127497919427) (2193815792752150730088468814819554466176733910767730578905753128149193634488907412038581065744263465) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2193815792752150730088468814819554466176733910767730578905753128149193634488907412038581065744263465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2193815792752150730088468814819554466176733910767730578905753128149193634488907412038581065744263465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (743328433093488990757107382899654825876768403224074266048472586635084438215031173507004127497919427 : Int) * 2193815792752150730088468814819554466176733910767730578905753128149193634488907412038581065744263465 = (743328433093488990757107382899654825876768403224074266048472586635084438215031173507004127497919427 : Int) * 2193815792752150730088468814819554466176733910767730578905753128149193634488907412038581065744263465 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G026082E0LogY ^ 2) * q11EdgeS002G026082E0LogH2)) = q11EdgeS002G026082E0LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G026082E0LogY ^ 2) 1 4 q11EdgeS002G026082E0LogH2 q11EdgeS002G026082E0LogH1 q11EdgeS002G026082E0LogH2_exact hBridge32
theorem q11EdgeS002G026082E0LogH0_exact : hsum (q11EdgeS002G026082E0LogY ^ 2) 0 6 = q11EdgeS002G026082E0LogH0 := by
  have hBridge1 : q11EdgeS002G026082E0LogY = N3.frac (-155043917027) (944467710749) := rfl
  have hInt2 : (944467710749 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (944467710749 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (892019256647456730141001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-155043917027 : Int) * (-155043917027 : Int) * (892019256647456730141001 : Int) = (24038616207075260518729 : Int) * 944467710749 * 944467710749 := rfl
  have hBridge6 : (q11EdgeS002G026082E0LogY * q11EdgeS002G026082E0LogY) = N3.frac (24038616207075260518729) (892019256647456730141001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G026082E0LogY ^ 2) = (q11EdgeS002G026082E0LogY * q11EdgeS002G026082E0LogY) := pow_two q11EdgeS002G026082E0LogY
  have hBridge8 : (q11EdgeS002G026082E0LogY ^ 2) = N3.frac (24038616207075260518729) (892019256647456730141001) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G026082E0LogH0 = N3.frac (1974794519591165489243218704625187211553803445247935435501792771616768021102986720850634668732968170018242439016320609276748) (1956925932672224486360368199138579383813695813679057159035131487782803040731769089484708191488717746988829848158376342828465) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G026082E0LogH1 = N3.frac (743328433093488990757107382899654825876768403224074266048472586635084438215031173507004127497919427) (2193815792752150730088468814819554466176733910767730578905753128149193634488907412038581065744263465) := rfl
  have hInt19 : (892019256647456730141001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2193815792752150730088468814819554466176733910767730578905753128149193634488907412038581065744263465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1956925932672224486360368199138579383813695813679057159035131487782803040731769089484708191488717746988829848158376342828465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (24038616207075260518729 : Int) * (743328433093488990757107382899654825876768403224074266048472586635084438215031173507004127497919427 : Int) * (1956925932672224486360368199138579383813695813679057159035131487782803040731769089484708191488717746988829848158376342828465 : Int) = (17868586918941002882850505486607827740107631568878276466661283833964980371217631365926477244250423029412590857944266448283 : Int) * 892019256647456730141001 * 2193815792752150730088468814819554466176733910767730578905753128149193634488907412038581065744263465 := rfl
  have hBridge23 : ((q11EdgeS002G026082E0LogY ^ 2) * q11EdgeS002G026082E0LogH1) = N3.frac (17868586918941002882850505486607827740107631568878276466661283833964980371217631365926477244250423029412590857944266448283) (1956925932672224486360368199138579383813695813679057159035131487782803040731769089484708191488717746988829848158376342828465) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1956925932672224486360368199138579383813695813679057159035131487782803040731769089484708191488717746988829848158376342828465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1956925932672224486360368199138579383813695813679057159035131487782803040731769089484708191488717746988829848158376342828465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1956925932672224486360368199138579383813695813679057159035131487782803040731769089484708191488717746988829848158376342828465 + (17868586918941002882850505486607827740107631568878276466661283833964980371217631365926477244250423029412590857944266448283 : Int) * 1) * (1956925932672224486360368199138579383813695813679057159035131487782803040731769089484708191488717746988829848158376342828465 : Int) = (1974794519591165489243218704625187211553803445247935435501792771616768021102986720850634668732968170018242439016320609276748 : Int) * 1 * 1956925932672224486360368199138579383813695813679057159035131487782803040731769089484708191488717746988829848158376342828465 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G026082E0LogY ^ 2) * q11EdgeS002G026082E0LogH1)) = N3.frac (1974794519591165489243218704625187211553803445247935435501792771616768021102986720850634668732968170018242439016320609276748) (1956925932672224486360368199138579383813695813679057159035131487782803040731769089484708191488717746988829848158376342828465) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1956925932672224486360368199138579383813695813679057159035131487782803040731769089484708191488717746988829848158376342828465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1956925932672224486360368199138579383813695813679057159035131487782803040731769089484708191488717746988829848158376342828465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1974794519591165489243218704625187211553803445247935435501792771616768021102986720850634668732968170018242439016320609276748 : Int) * 1956925932672224486360368199138579383813695813679057159035131487782803040731769089484708191488717746988829848158376342828465 = (1974794519591165489243218704625187211553803445247935435501792771616768021102986720850634668732968170018242439016320609276748 : Int) * 1956925932672224486360368199138579383813695813679057159035131487782803040731769089484708191488717746988829848158376342828465 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G026082E0LogY ^ 2) * q11EdgeS002G026082E0LogH1)) = q11EdgeS002G026082E0LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G026082E0LogY ^ 2) 0 5 q11EdgeS002G026082E0LogH1 q11EdgeS002G026082E0LogH0 q11EdgeS002G026082E0LogH1_exact hBridge32
theorem q11EdgeS002G026082E0LogP0_exact : (q11EdgeS002G026082E0LogY ^ 2) ^ (0 : Nat) = q11EdgeS002G026082E0LogP0 := by
  have hBridge1 : q11EdgeS002G026082E0LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G026082E0LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS002G026082E0LogP1_exact : (q11EdgeS002G026082E0LogY ^ 2) ^ (1 : Nat) = q11EdgeS002G026082E0LogP1 := by
  have hBridge1 : q11EdgeS002G026082E0LogP1 = N3.frac (24038616207075260518729) (892019256647456730141001) := rfl
  have hBridge2 : q11EdgeS002G026082E0LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G026082E0LogY = N3.frac (-155043917027) (944467710749) := rfl
  have hInt4 : (944467710749 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (944467710749 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (892019256647456730141001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-155043917027 : Int) * (-155043917027 : Int) * (892019256647456730141001 : Int) = (24038616207075260518729 : Int) * 944467710749 * 944467710749 := rfl
  have hBridge8 : (q11EdgeS002G026082E0LogY * q11EdgeS002G026082E0LogY) = N3.frac (24038616207075260518729) (892019256647456730141001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G026082E0LogY ^ 2) = (q11EdgeS002G026082E0LogY * q11EdgeS002G026082E0LogY) := pow_two q11EdgeS002G026082E0LogY
  have hBridge10 : (q11EdgeS002G026082E0LogY ^ 2) = N3.frac (24038616207075260518729) (892019256647456730141001) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (892019256647456730141001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (892019256647456730141001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (24038616207075260518729 : Int) * (892019256647456730141001 : Int) = (24038616207075260518729 : Int) * 1 * 892019256647456730141001 := rfl
  have hBridge15 : (q11EdgeS002G026082E0LogP0 * (q11EdgeS002G026082E0LogY ^ 2)) = N3.frac (24038616207075260518729) (892019256647456730141001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (892019256647456730141001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (892019256647456730141001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (24038616207075260518729 : Int) * 892019256647456730141001 = (24038616207075260518729 : Int) * 892019256647456730141001 := rfl
  have hBridge19 : (q11EdgeS002G026082E0LogP0 * (q11EdgeS002G026082E0LogY ^ 2)) = q11EdgeS002G026082E0LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G026082E0LogY ^ 2) 0 q11EdgeS002G026082E0LogP0 q11EdgeS002G026082E0LogP1 q11EdgeS002G026082E0LogP0_exact hBridge19
theorem q11EdgeS002G026082E0LogP2_exact : (q11EdgeS002G026082E0LogY ^ 2) ^ (2 : Nat) = q11EdgeS002G026082E0LogP2 := by
  have hBridge1 : q11EdgeS002G026082E0LogP2 = N3.frac (577855069151061384299537997027485358159775441) (795698354229881277844337191635388992793341282001) := rfl
  have hBridge2 : q11EdgeS002G026082E0LogP1 = N3.frac (24038616207075260518729) (892019256647456730141001) := rfl
  have hBridge3 : q11EdgeS002G026082E0LogY = N3.frac (-155043917027) (944467710749) := rfl
  have hInt4 : (944467710749 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (944467710749 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (892019256647456730141001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-155043917027 : Int) * (-155043917027 : Int) * (892019256647456730141001 : Int) = (24038616207075260518729 : Int) * 944467710749 * 944467710749 := rfl
  have hBridge8 : (q11EdgeS002G026082E0LogY * q11EdgeS002G026082E0LogY) = N3.frac (24038616207075260518729) (892019256647456730141001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G026082E0LogY ^ 2) = (q11EdgeS002G026082E0LogY * q11EdgeS002G026082E0LogY) := pow_two q11EdgeS002G026082E0LogY
  have hBridge10 : (q11EdgeS002G026082E0LogY ^ 2) = N3.frac (24038616207075260518729) (892019256647456730141001) := hBridge9.trans hBridge8
  have hInt11 : (892019256647456730141001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (892019256647456730141001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (795698354229881277844337191635388992793341282001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (24038616207075260518729 : Int) * (24038616207075260518729 : Int) * (795698354229881277844337191635388992793341282001 : Int) = (577855069151061384299537997027485358159775441 : Int) * 892019256647456730141001 * 892019256647456730141001 := rfl
  have hBridge15 : (q11EdgeS002G026082E0LogP1 * (q11EdgeS002G026082E0LogY ^ 2)) = N3.frac (577855069151061384299537997027485358159775441) (795698354229881277844337191635388992793341282001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (795698354229881277844337191635388992793341282001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (795698354229881277844337191635388992793341282001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (577855069151061384299537997027485358159775441 : Int) * 795698354229881277844337191635388992793341282001 = (577855069151061384299537997027485358159775441 : Int) * 795698354229881277844337191635388992793341282001 := rfl
  have hBridge19 : (q11EdgeS002G026082E0LogP1 * (q11EdgeS002G026082E0LogY ^ 2)) = q11EdgeS002G026082E0LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G026082E0LogY ^ 2) 1 q11EdgeS002G026082E0LogP1 q11EdgeS002G026082E0LogP2 q11EdgeS002G026082E0LogP1_exact hBridge19
theorem q11EdgeS002G026082E0LogP3_exact : (q11EdgeS002G026082E0LogY ^ 2) ^ (3 : Nat) = q11EdgeS002G026082E0LogP3 := by
  have hBridge1 : q11EdgeS002G026082E0LogP3 = N3.frac (13890836230635299596129220483400531401086111819628729339551814734489) (709778254455743405039289809581812609793067350034370006847229230833423001) := rfl
  have hBridge2 : q11EdgeS002G026082E0LogP2 = N3.frac (577855069151061384299537997027485358159775441) (795698354229881277844337191635388992793341282001) := rfl
  have hBridge3 : q11EdgeS002G026082E0LogY = N3.frac (-155043917027) (944467710749) := rfl
  have hInt4 : (944467710749 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (944467710749 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (892019256647456730141001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-155043917027 : Int) * (-155043917027 : Int) * (892019256647456730141001 : Int) = (24038616207075260518729 : Int) * 944467710749 * 944467710749 := rfl
  have hBridge8 : (q11EdgeS002G026082E0LogY * q11EdgeS002G026082E0LogY) = N3.frac (24038616207075260518729) (892019256647456730141001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G026082E0LogY ^ 2) = (q11EdgeS002G026082E0LogY * q11EdgeS002G026082E0LogY) := pow_two q11EdgeS002G026082E0LogY
  have hBridge10 : (q11EdgeS002G026082E0LogY ^ 2) = N3.frac (24038616207075260518729) (892019256647456730141001) := hBridge9.trans hBridge8
  have hInt11 : (795698354229881277844337191635388992793341282001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (892019256647456730141001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (709778254455743405039289809581812609793067350034370006847229230833423001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (577855069151061384299537997027485358159775441 : Int) * (24038616207075260518729 : Int) * (709778254455743405039289809581812609793067350034370006847229230833423001 : Int) = (13890836230635299596129220483400531401086111819628729339551814734489 : Int) * 795698354229881277844337191635388992793341282001 * 892019256647456730141001 := rfl
  have hBridge15 : (q11EdgeS002G026082E0LogP2 * (q11EdgeS002G026082E0LogY ^ 2)) = N3.frac (13890836230635299596129220483400531401086111819628729339551814734489) (709778254455743405039289809581812609793067350034370006847229230833423001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (709778254455743405039289809581812609793067350034370006847229230833423001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (709778254455743405039289809581812609793067350034370006847229230833423001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (13890836230635299596129220483400531401086111819628729339551814734489 : Int) * 709778254455743405039289809581812609793067350034370006847229230833423001 = (13890836230635299596129220483400531401086111819628729339551814734489 : Int) * 709778254455743405039289809581812609793067350034370006847229230833423001 := rfl
  have hBridge19 : (q11EdgeS002G026082E0LogP2 * (q11EdgeS002G026082E0LogY ^ 2)) = q11EdgeS002G026082E0LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G026082E0LogY ^ 2) 2 q11EdgeS002G026082E0LogP2 q11EdgeS002G026082E0LogP3 q11EdgeS002G026082E0LogP2_exact hBridge19
theorem q11EdgeS002G026082E0LogP4_exact : (q11EdgeS002G026082E0LogY ^ 2) ^ (4 : Nat) = q11EdgeS002G026082E0LogP4 := by
  have hBridge1 : q11EdgeS002G026082E0LogP4 = N3.frac (333916480943577934318109633707371397944656161117061427754109616047034488416513947546744481) (633135870924141624845156945113868532807138213785780830853031205815063097976596655710990206564001) := rfl
  have hBridge2 : q11EdgeS002G026082E0LogP3 = N3.frac (13890836230635299596129220483400531401086111819628729339551814734489) (709778254455743405039289809581812609793067350034370006847229230833423001) := rfl
  have hBridge3 : q11EdgeS002G026082E0LogY = N3.frac (-155043917027) (944467710749) := rfl
  have hInt4 : (944467710749 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (944467710749 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (892019256647456730141001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-155043917027 : Int) * (-155043917027 : Int) * (892019256647456730141001 : Int) = (24038616207075260518729 : Int) * 944467710749 * 944467710749 := rfl
  have hBridge8 : (q11EdgeS002G026082E0LogY * q11EdgeS002G026082E0LogY) = N3.frac (24038616207075260518729) (892019256647456730141001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G026082E0LogY ^ 2) = (q11EdgeS002G026082E0LogY * q11EdgeS002G026082E0LogY) := pow_two q11EdgeS002G026082E0LogY
  have hBridge10 : (q11EdgeS002G026082E0LogY ^ 2) = N3.frac (24038616207075260518729) (892019256647456730141001) := hBridge9.trans hBridge8
  have hInt11 : (709778254455743405039289809581812609793067350034370006847229230833423001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (892019256647456730141001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (633135870924141624845156945113868532807138213785780830853031205815063097976596655710990206564001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (13890836230635299596129220483400531401086111819628729339551814734489 : Int) * (24038616207075260518729 : Int) * (633135870924141624845156945113868532807138213785780830853031205815063097976596655710990206564001 : Int) = (333916480943577934318109633707371397944656161117061427754109616047034488416513947546744481 : Int) * 709778254455743405039289809581812609793067350034370006847229230833423001 * 892019256647456730141001 := rfl
  have hBridge15 : (q11EdgeS002G026082E0LogP3 * (q11EdgeS002G026082E0LogY ^ 2)) = N3.frac (333916480943577934318109633707371397944656161117061427754109616047034488416513947546744481) (633135870924141624845156945113868532807138213785780830853031205815063097976596655710990206564001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (633135870924141624845156945113868532807138213785780830853031205815063097976596655710990206564001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (633135870924141624845156945113868532807138213785780830853031205815063097976596655710990206564001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (333916480943577934318109633707371397944656161117061427754109616047034488416513947546744481 : Int) * 633135870924141624845156945113868532807138213785780830853031205815063097976596655710990206564001 = (333916480943577934318109633707371397944656161117061427754109616047034488416513947546744481 : Int) * 633135870924141624845156945113868532807138213785780830853031205815063097976596655710990206564001 := rfl
  have hBridge19 : (q11EdgeS002G026082E0LogP3 * (q11EdgeS002G026082E0LogY ^ 2)) = q11EdgeS002G026082E0LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G026082E0LogY ^ 2) 3 q11EdgeS002G026082E0LogP3 q11EdgeS002G026082E0LogP4 q11EdgeS002G026082E0LogP3_exact hBridge19
theorem q11EdgeS002G026082E0LogP5_exact : (q11EdgeS002G026082E0LogY ^ 2) ^ (5 : Nat) = q11EdgeS002G026082E0LogP5 := by
  have hBridge1 : q11EdgeS002G026082E0LogP5 = N3.frac (8026890130619829912034867653158870803932167038471368768543714870307722174702392783999099752556635053615277884649) (564769388938592925356527618799012809181441793269569165666704614078731036286224845450132234195878137659113953292460705001) := rfl
  have hBridge2 : q11EdgeS002G026082E0LogP4 = N3.frac (333916480943577934318109633707371397944656161117061427754109616047034488416513947546744481) (633135870924141624845156945113868532807138213785780830853031205815063097976596655710990206564001) := rfl
  have hBridge3 : q11EdgeS002G026082E0LogY = N3.frac (-155043917027) (944467710749) := rfl
  have hInt4 : (944467710749 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (944467710749 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (892019256647456730141001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-155043917027 : Int) * (-155043917027 : Int) * (892019256647456730141001 : Int) = (24038616207075260518729 : Int) * 944467710749 * 944467710749 := rfl
  have hBridge8 : (q11EdgeS002G026082E0LogY * q11EdgeS002G026082E0LogY) = N3.frac (24038616207075260518729) (892019256647456730141001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G026082E0LogY ^ 2) = (q11EdgeS002G026082E0LogY * q11EdgeS002G026082E0LogY) := pow_two q11EdgeS002G026082E0LogY
  have hBridge10 : (q11EdgeS002G026082E0LogY ^ 2) = N3.frac (24038616207075260518729) (892019256647456730141001) := hBridge9.trans hBridge8
  have hInt11 : (633135870924141624845156945113868532807138213785780830853031205815063097976596655710990206564001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (892019256647456730141001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (564769388938592925356527618799012809181441793269569165666704614078731036286224845450132234195878137659113953292460705001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (333916480943577934318109633707371397944656161117061427754109616047034488416513947546744481 : Int) * (24038616207075260518729 : Int) * (564769388938592925356527618799012809181441793269569165666704614078731036286224845450132234195878137659113953292460705001 : Int) = (8026890130619829912034867653158870803932167038471368768543714870307722174702392783999099752556635053615277884649 : Int) * 633135870924141624845156945113868532807138213785780830853031205815063097976596655710990206564001 * 892019256647456730141001 := rfl
  have hBridge15 : (q11EdgeS002G026082E0LogP4 * (q11EdgeS002G026082E0LogY ^ 2)) = N3.frac (8026890130619829912034867653158870803932167038471368768543714870307722174702392783999099752556635053615277884649) (564769388938592925356527618799012809181441793269569165666704614078731036286224845450132234195878137659113953292460705001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (564769388938592925356527618799012809181441793269569165666704614078731036286224845450132234195878137659113953292460705001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (564769388938592925356527618799012809181441793269569165666704614078731036286224845450132234195878137659113953292460705001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8026890130619829912034867653158870803932167038471368768543714870307722174702392783999099752556635053615277884649 : Int) * 564769388938592925356527618799012809181441793269569165666704614078731036286224845450132234195878137659113953292460705001 = (8026890130619829912034867653158870803932167038471368768543714870307722174702392783999099752556635053615277884649 : Int) * 564769388938592925356527618799012809181441793269569165666704614078731036286224845450132234195878137659113953292460705001 := rfl
  have hBridge19 : (q11EdgeS002G026082E0LogP4 * (q11EdgeS002G026082E0LogY ^ 2)) = q11EdgeS002G026082E0LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G026082E0LogY ^ 2) 4 q11EdgeS002G026082E0LogP4 q11EdgeS002G026082E0LogP5 q11EdgeS002G026082E0LogP4_exact hBridge19
theorem q11EdgeS002G026082E0LogP6_exact : (q11EdgeS002G026082E0LogY ^ 2) ^ (6 : Nat) = q11EdgeS002G026082E0LogP6 := by
  have hBridge1 : q11EdgeS002G026082E0LogP6 = N3.frac (192955331186330298194035892881798381032734509371780865929233006982101363265106254709843127627338895783666960798817958446741165566091121) (503785170498242032809305896126749016870990788878636779861598328626472145647645466280247577976316958474719943876272336668409567497632358595846001) := rfl
  have hBridge2 : q11EdgeS002G026082E0LogP5 = N3.frac (8026890130619829912034867653158870803932167038471368768543714870307722174702392783999099752556635053615277884649) (564769388938592925356527618799012809181441793269569165666704614078731036286224845450132234195878137659113953292460705001) := rfl
  have hBridge3 : q11EdgeS002G026082E0LogY = N3.frac (-155043917027) (944467710749) := rfl
  have hInt4 : (944467710749 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (944467710749 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (892019256647456730141001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-155043917027 : Int) * (-155043917027 : Int) * (892019256647456730141001 : Int) = (24038616207075260518729 : Int) * 944467710749 * 944467710749 := rfl
  have hBridge8 : (q11EdgeS002G026082E0LogY * q11EdgeS002G026082E0LogY) = N3.frac (24038616207075260518729) (892019256647456730141001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G026082E0LogY ^ 2) = (q11EdgeS002G026082E0LogY * q11EdgeS002G026082E0LogY) := pow_two q11EdgeS002G026082E0LogY
  have hBridge10 : (q11EdgeS002G026082E0LogY ^ 2) = N3.frac (24038616207075260518729) (892019256647456730141001) := hBridge9.trans hBridge8
  have hInt11 : (564769388938592925356527618799012809181441793269569165666704614078731036286224845450132234195878137659113953292460705001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (892019256647456730141001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (503785170498242032809305896126749016870990788878636779861598328626472145647645466280247577976316958474719943876272336668409567497632358595846001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (8026890130619829912034867653158870803932167038471368768543714870307722174702392783999099752556635053615277884649 : Int) * (24038616207075260518729 : Int) * (503785170498242032809305896126749016870990788878636779861598328626472145647645466280247577976316958474719943876272336668409567497632358595846001 : Int) = (192955331186330298194035892881798381032734509371780865929233006982101363265106254709843127627338895783666960798817958446741165566091121 : Int) * 564769388938592925356527618799012809181441793269569165666704614078731036286224845450132234195878137659113953292460705001 * 892019256647456730141001 := rfl
  have hBridge15 : (q11EdgeS002G026082E0LogP5 * (q11EdgeS002G026082E0LogY ^ 2)) = N3.frac (192955331186330298194035892881798381032734509371780865929233006982101363265106254709843127627338895783666960798817958446741165566091121) (503785170498242032809305896126749016870990788878636779861598328626472145647645466280247577976316958474719943876272336668409567497632358595846001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (503785170498242032809305896126749016870990788878636779861598328626472145647645466280247577976316958474719943876272336668409567497632358595846001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (503785170498242032809305896126749016870990788878636779861598328626472145647645466280247577976316958474719943876272336668409567497632358595846001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (192955331186330298194035892881798381032734509371780865929233006982101363265106254709843127627338895783666960798817958446741165566091121 : Int) * 503785170498242032809305896126749016870990788878636779861598328626472145647645466280247577976316958474719943876272336668409567497632358595846001 = (192955331186330298194035892881798381032734509371780865929233006982101363265106254709843127627338895783666960798817958446741165566091121 : Int) * 503785170498242032809305896126749016870990788878636779861598328626472145647645466280247577976316958474719943876272336668409567497632358595846001 := rfl
  have hBridge19 : (q11EdgeS002G026082E0LogP5 * (q11EdgeS002G026082E0LogY ^ 2)) = q11EdgeS002G026082E0LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G026082E0LogY ^ 2) 5 q11EdgeS002G026082E0LogP5 q11EdgeS002G026082E0LogP6 q11EdgeS002G026082E0LogP5_exact hBridge19
def q11EdgeS002G026082E0LogPositive : QI := ⟨((961041035755 : Rat) / 549755813888), ((480520517949 : Rat) / 274877906944)⟩
theorem q11EdgeS002G026082E0LogPositive_exact : logPos q11EdgeS002G026082E0LogArgument q11EdgeS002G026082E0LogK = q11EdgeS002G026082E0LogPositive := by
  refine q11LogPos082_exact q11EdgeS002G026082E0LogArgument q11EdgeS002G026082E0LogK q11EdgeS002G026082E0LogDown q11EdgeS002G026082E0LogUp q11EdgeS002G026082E0LogY q11EdgeS002G026082E0LogH0 q11EdgeS002G026082E0LogP6 q11EdgeS002G026082E0LogPositive
    q11EdgeS002G026082E0LogDown_exact q11EdgeS002G026082E0LogUp_exact q11EdgeS002G026082E0LogY_exact q11EdgeS002G026082E0LogH0_exact q11EdgeS002G026082E0LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G026082E0LogDown = N3.frac (394711896861) (549755813888) := rfl
  have hBridge5 : q11EdgeS002G026082E0LogUp = N3.frac (789423793723) (1099511627776) := rfl
  have hBridge6 : q11EdgeS002G026082E0LogY = N3.frac (-155043917027) (944467710749) := rfl
  have hBridge7 : q11EdgeS002G026082E0LogH0 = N3.frac (1974794519591165489243218704625187211553803445247935435501792771616768021102986720850634668732968170018242439016320609276748) (1956925932672224486360368199138579383813695813679057159035131487782803040731769089484708191488717746988829848158376342828465) := rfl
  have hBridge8 : q11EdgeS002G026082E0LogP6 = N3.frac (192955331186330298194035892881798381032734509371780865929233006982101363265106254709843127627338895783666960798817958446741165566091121) (503785170498242032809305896126749016870990788878636779861598328626472145647645466280247577976316958474719943876272336668409567497632358595846001) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (394711896861 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 394711896860 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS002G026082E0LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (944467710749 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 944467710748 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-155043917027 : Int) * 1 < (0 : Int) * 944467710749 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 155043917026 rfl
  have hBridge16 : q11EdgeS002G026082E0LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS002G026082E0LogY) = N3.frac (155043917027) (944467710749) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-155043917027) (944467710749))
  have hInt18 : (944467710749 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1956925932672224486360368199138579383813695813679057159035131487782803040731769089484708191488717746988829848158376342828465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1848253355736287564810199328081153824438528310258503954398630257932430449610290153702502473657637176759949114764422978099999142143670285 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-155043917027 : Int) * (1974794519591165489243218704625187211553803445247935435501792771616768021102986720850634668732968170018242439016320609276748 : Int) * (1848253355736287564810199328081153824438528310258503954398630257932430449610290153702502473657637176759949114764422978099999142143670285 : Int) = (-306179877640866988076451461862321947162489397111287639104993068592298541705798458169448612439323948171740409791216520043534203392388196 : Int) * 944467710749 * 1956925932672224486360368199138579383813695813679057159035131487782803040731769089484708191488717746988829848158376342828465 := rfl
  have hBridge22 : (q11EdgeS002G026082E0LogY * q11EdgeS002G026082E0LogH0) = N3.frac (-306179877640866988076451461862321947162489397111287639104993068592298541705798458169448612439323948171740409791216520043534203392388196) (1848253355736287564810199328081153824438528310258503954398630257932430449610290153702502473657637176759949114764422978099999142143670285) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1848253355736287564810199328081153824438528310258503954398630257932430449610290153702502473657637176759949114764422978099999142143670285 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1848253355736287564810199328081153824438528310258503954398630257932430449610290153702502473657637176759949114764422978099999142143670285 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-306179877640866988076451461862321947162489397111287639104993068592298541705798458169448612439323948171740409791216520043534203392388196 : Int) * (1848253355736287564810199328081153824438528310258503954398630257932430449610290153702502473657637176759949114764422978099999142143670285 : Int) = (-612359755281733976152902923724643894324978794222575278209986137184597083411596916338897224878647896343480819582433040087068406784776392 : Int) * 1 * 1848253355736287564810199328081153824438528310258503954398630257932430449610290153702502473657637176759949114764422978099999142143670285 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS002G026082E0LogY * q11EdgeS002G026082E0LogH0)) = N3.frac (-612359755281733976152902923724643894324978794222575278209986137184597083411596916338897224878647896343480819582433040087068406784776392) (1848253355736287564810199328081153824438528310258503954398630257932430449610290153702502473657637176759949114764422978099999142143670285) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (944467710749 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (503785170498242032809305896126749016870990788878636779861598328626472145647645466280247577976316958474719943876272336668409567497632358595846001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (475808826689769304456333288978498629907831049439671648267756838494008740919845817519674102448243947909045240181716695112889793721218030200644124665416364749 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (155043917027 : Int) * (192955331186330298194035892881798381032734509371780865929233006982101363265106254709843127627338895783666960798817958446741165566091121 : Int) * (475808826689769304456333288978498629907831049439671648267756838494008740919845817519674102448243947909045240181716695112889793721218030200644124665416364749 : Int) = (29916550358370700229812268922225408107382219841957946472358213588282635440178719959571645840039303134692660411893193189094071072574301249045417267 : Int) * 944467710749 * 503785170498242032809305896126749016870990788878636779861598328626472145647645466280247577976316958474719943876272336668409567497632358595846001 := rfl
  have hBridge32 : ((-q11EdgeS002G026082E0LogY) * q11EdgeS002G026082E0LogP6) = N3.frac (29916550358370700229812268922225408107382219841957946472358213588282635440178719959571645840039303134692660411893193189094071072574301249045417267) (475808826689769304456333288978498629907831049439671648267756838494008740919845817519674102448243947909045240181716695112889793721218030200644124665416364749) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (944467710749 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (944467710749 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (892019256647456730141001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-155043917027 : Int) * (-155043917027 : Int) * (892019256647456730141001 : Int) = (24038616207075260518729 : Int) * 944467710749 * 944467710749 := rfl
  have hBridge37 : (q11EdgeS002G026082E0LogY * q11EdgeS002G026082E0LogY) = N3.frac (24038616207075260518729) (892019256647456730141001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS002G026082E0LogY ^ 2) = (q11EdgeS002G026082E0LogY * q11EdgeS002G026082E0LogY) := pow_two q11EdgeS002G026082E0LogY
  have hBridge39 : (q11EdgeS002G026082E0LogY ^ 2) = N3.frac (24038616207075260518729) (892019256647456730141001) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (892019256647456730141001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (892019256647456730141001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 892019256647456730141001 - (24038616207075260518729 : Int) * 1) * (892019256647456730141001 : Int) = (867980640440381469622272 : Int) * 1 * 892019256647456730141001 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS002G026082E0LogY ^ 2)) = N3.frac (867980640440381469622272) (892019256647456730141001) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (475808826689769304456333288978498629907831049439671648267756838494008740919845817519674102448243947909045240181716695112889793721218030200644124665416364749 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (892019256647456730141001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (462986473710841870349622077314207587384521002049413500113187167753279548541386571486359562144466770684600704548081257877032171709389140683259565754682441728 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (867980640440381469622272 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (29916550358370700229812268922225408107382219841957946472358213588282635440178719959571645840039303134692660411893193189094071072574301249045417267 : Int) * 892019256647456730141001 * (462986473710841870349622077314207587384521002049413500113187167753279548541386571486359562144466770684600704548081257877032171709389140683259565754682441728 : Int) = (29916550358370700229812268922225408107382219841957946472358213588282635440178719959571645840039303134692660411893193189094071072574301249045417267 : Int) * 475808826689769304456333288978498629907831049439671648267756838494008740919845817519674102448243947909045240181716695112889793721218030200644124665416364749 * (867980640440381469622272 : Int) := rfl
  have hBridge50 : (((-q11EdgeS002G026082E0LogY) * q11EdgeS002G026082E0LogP6) / ((1 : Rat) - (q11EdgeS002G026082E0LogY ^ 2))) = N3.frac (29916550358370700229812268922225408107382219841957946472358213588282635440178719959571645840039303134692660411893193189094071072574301249045417267) (462986473710841870349622077314207587384521002049413500113187167753279548541386571486359562144466770684600704548081257877032171709389140683259565754682441728) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (462986473710841870349622077314207587384521002049413500113187167753279548541386571486359562144466770684600704548081257877032171709389140683259565754682441728 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (231493236855420935174811038657103793692260501024706750056593583876639774270693285743179781072233385342300352274040628938516085854694570341629782877341220864 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (29916550358370700229812268922225408107382219841957946472358213588282635440178719959571645840039303134692660411893193189094071072574301249045417267 : Int) * (231493236855420935174811038657103793692260501024706750056593583876639774270693285743179781072233385342300352274040628938516085854694570341629782877341220864 : Int) = (29916550358370700229812268922225408107382219841957946472358213588282635440178719959571645840039303134692660411893193189094071072574301249045417267 : Int) * 1 * 462986473710841870349622077314207587384521002049413500113187167753279548541386571486359562144466770684600704548081257877032171709389140683259565754682441728 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS002G026082E0LogY) * q11EdgeS002G026082E0LogP6) / ((1 : Rat) - (q11EdgeS002G026082E0LogY ^ 2)))) = N3.frac (29916550358370700229812268922225408107382219841957946472358213588282635440178719959571645840039303134692660411893193189094071072574301249045417267) (231493236855420935174811038657103793692260501024706750056593583876639774270693285743179781072233385342300352274040628938516085854694570341629782877341220864) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge61 : (q11EdgeS002G026082E0LogK : Rat) = (3 : Rat) := by simp only [q11EdgeS002G026082E0LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS002G026082E0LogK : Rat) = N3.frac (3) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (3 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS002G026082E0LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((789423793723 : Int) * 549755813888 - (394711896861 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge71 : (q11EdgeS002G026082E0LogUp - q11EdgeS002G026082E0LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (789423793722 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (394711896861 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 549755813888 * (789423793722 : Int) = (1 : Int) * 1099511627776 * (394711896861 : Int) := rfl
  have hBridge77 : ((q11EdgeS002G026082E0LogUp - q11EdgeS002G026082E0LogDown) / q11EdgeS002G026082E0LogDown) = N3.frac (1) (789423793722) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (1848253355736287564810199328081153824438528310258503954398630257932430449610290153702502473657637176759949114764422978099999142143670285 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (231493236855420935174811038657103793692260501024706750056593583876639774270693285743179781072233385342300352274040628938516085854694570341629782877341220864 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (89124896189337060042302249882984960571520292894512098771788529792506313094216915011124215712809853356785635625505642141328693054057409581527466407776370032640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-612359755281733976152902923724643894324978794222575278209986137184597083411596916338897224878647896343480819582433040087068406784776392 : Int) * 231493236855420935174811038657103793692260501024706750056593583876639774270693285743179781072233385342300352274040628938516085854694570341629782877341220864 - (29916550358370700229812268922225408107382219841957946472358213588282635440178719959571645840039303134692660411893193189094071072574301249045417267 : Int) * 1848253355736287564810199328081153824438528310258503954398630257932430449610290153702502473657637176759949114764422978099999142143670285) * (89124896189337060042302249882984960571520292894512098771788529792506313094216915011124215712809853356785635625505642141328693054057409581527466407776370032640 : Int) = (-29528689598704245549053067617171563209565687656477472563146111612095807991877934432797176522562173729470059643194038622268080310896184062356689646007831370163 : Int) * 1848253355736287564810199328081153824438528310258503954398630257932430449610290153702502473657637176759949114764422978099999142143670285 * 231493236855420935174811038657103793692260501024706750056593583876639774270693285743179781072233385342300352274040628938516085854694570341629782877341220864 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS002G026082E0LogY * q11EdgeS002G026082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS002G026082E0LogY) * q11EdgeS002G026082E0LogP6) / ((1 : Rat) - (q11EdgeS002G026082E0LogY ^ 2))))) = N3.frac (-29528689598704245549053067617171563209565687656477472563146111612095807991877934432797176522562173729470059643194038622268080310896184062356689646007831370163) (89124896189337060042302249882984960571520292894512098771788529792506313094216915011124215712809853356785635625505642141328693054057409581527466407776370032640) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (3 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (2079441541679835928251 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS002G026082E0LogK : Rat) * L2.lo) = N3.frac (2079441541679835928251) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (89124896189337060042302249882984960571520292894512098771788529792506313094216915011124215712809853356785635625505642141328693054057409581527466407776370032640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (8499612444814401630621170986460205132629422463847360493830540637255317029401484967338964053421960197142184793997348989613408379941693266060587540414464000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-29528689598704245549053067617171563209565687656477472563146111612095807991877934432797176522562173729470059643194038622268080310896184062356689646007831370163 : Int) * 1000000000000000000000 + (2079441541679835928251 : Int) * 89124896189337060042302249882984960571520292894512098771788529792506313094216915011124215712809853356785635625505642141328693054057409581527466407776370032640) * (8499612444814401630621170986460205132629422463847360493830540637255317029401484967338964053421960197142184793997348989613408379941693266060587540414464000000000000000000000 : Int) = (14858371919184317100989667981094705987682871600501084360526091422846506321330267266501005857299115024083207282718798032892196674092957248041985073042547655265713777942950589 : Int) * 89124896189337060042302249882984960571520292894512098771788529792506313094216915011124215712809853356785635625505642141328693054057409581527466407776370032640 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS002G026082E0LogY * q11EdgeS002G026082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS002G026082E0LogY) * q11EdgeS002G026082E0LogP6) / ((1 : Rat) - (q11EdgeS002G026082E0LogY ^ 2))))) + ((q11EdgeS002G026082E0LogK : Rat) * L2.lo)) = N3.frac (14858371919184317100989667981094705987682871600501084360526091422846506321330267266501005857299115024083207282718798032892196674092957248041985073042547655265713777942950589) (8499612444814401630621170986460205132629422463847360493830540637255317029401484967338964053421960197142184793997348989613408379941693266060587540414464000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (1848253355736287564810199328081153824438528310258503954398630257932430449610290153702502473657637176759949114764422978099999142143670285 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (231493236855420935174811038657103793692260501024706750056593583876639774270693285743179781072233385342300352274040628938516085854694570341629782877341220864 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (89124896189337060042302249882984960571520292894512098771788529792506313094216915011124215712809853356785635625505642141328693054057409581527466407776370032640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-612359755281733976152902923724643894324978794222575278209986137184597083411596916338897224878647896343480819582433040087068406784776392 : Int) * 231493236855420935174811038657103793692260501024706750056593583876639774270693285743179781072233385342300352274040628938516085854694570341629782877341220864 + (29916550358370700229812268922225408107382219841957946472358213588282635440178719959571645840039303134692660411893193189094071072574301249045417267 : Int) * 1848253355736287564810199328081153824438528310258503954398630257932430449610290153702502473657637176759949114764422978099999142143670285) * (89124896189337060042302249882984960571520292894512098771788529792506313094216915011124215712809853356785635625505642141328693054057409581527466407776370032640 : Int) = (-29528689575668501773107628440216116139452123413793163284838492828379983528900305143859562153692006432639796229480690105110321555293749336474477684242860074573 : Int) * 1848253355736287564810199328081153824438528310258503954398630257932430449610290153702502473657637176759949114764422978099999142143670285 * 231493236855420935174811038657103793692260501024706750056593583876639774270693285743179781072233385342300352274040628938516085854694570341629782877341220864 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS002G026082E0LogY * q11EdgeS002G026082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS002G026082E0LogY) * q11EdgeS002G026082E0LogP6) / ((1 : Rat) - (q11EdgeS002G026082E0LogY ^ 2))))) = N3.frac (-29528689575668501773107628440216116139452123413793163284838492828379983528900305143859562153692006432639796229480690105110321555293749336474477684242860074573) (89124896189337060042302249882984960571520292894512098771788529792506313094216915011124215712809853356785635625505642141328693054057409581527466407776370032640) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (89124896189337060042302249882984960571520292894512098771788529792506313094216915011124215712809853356785635625505642141328693054057409581527466407776370032640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (789423793722 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (9902766243259673338033583320331662285724476988279122085754281088056257010468546112347135079201094817420626180611738015703188117117489953503051823086263336960 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-29528689575668501773107628440216116139452123413793163284838492828379983528900305143859562153692006432639796229480690105110321555293749336474477684242860074573 : Int) * 789423793722 + (1 : Int) * 89124896189337060042302249882984960571520292894512098771788529792506313094216915011124215712809853356785635625505642141328693054057409581527466407776370032640) * (9902766243259673338033583320331662285724476988279122085754281088056257010468546112347135079201094817420626180611738015703188117117489953503051823086263336960 : Int) = (-3280965508395067011482896617262434575002670929260125216885374595485137856111860736108649389473574148515187388382093069155606339826317162963321035797877095717 : Int) * 89124896189337060042302249882984960571520292894512098771788529792506313094216915011124215712809853356785635625505642141328693054057409581527466407776370032640 * 789423793722 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS002G026082E0LogY * q11EdgeS002G026082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS002G026082E0LogY) * q11EdgeS002G026082E0LogP6) / ((1 : Rat) - (q11EdgeS002G026082E0LogY ^ 2))))) + ((q11EdgeS002G026082E0LogUp - q11EdgeS002G026082E0LogDown) / q11EdgeS002G026082E0LogDown)) = N3.frac (-3280965508395067011482896617262434575002670929260125216885374595485137856111860736108649389473574148515187388382093069155606339826317162963321035797877095717) (9902766243259673338033583320331662285724476988279122085754281088056257010468546112347135079201094817420626180611738015703188117117489953503051823086263336960) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (3 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (1039720770839917964127 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS002G026082E0LogK : Rat) * L2.hi) = N3.frac (1039720770839917964127) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (9902766243259673338033583320331662285724476988279122085754281088056257010468546112347135079201094817420626180611738015703188117117489953503051823086263336960 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (944401382757155736735685665162245014736602495983040054870060070806146336600164996370996005935773355238020532666372109957045375549077029562287504490496000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-3280965508395067011482896617262434575002670929260125216885374595485137856111860736108649389473574148515187388382093069155606339826317162963321035797877095717 : Int) * 500000000000000000000 + (1039720770839917964127 : Int) * 9902766243259673338033583320331662285724476988279122085754281088056257010468546112347135079201094817420626180611738015703188117117489953503051823086263336960) * (944401382757155736735685665162245014736602495983040054870060070806146336600164996370996005935773355238020532666372109957045375549077029562287504490496000000000000000000000 : Int) = (1650930213487993741892155474342995616828855978186454252000621896631877535789687015634986433821947579837348486494860058056700604297561792960055794212508034590971134010170859 : Int) * 9902766243259673338033583320331662285724476988279122085754281088056257010468546112347135079201094817420626180611738015703188117117489953503051823086263336960 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS002G026082E0LogY * q11EdgeS002G026082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS002G026082E0LogY) * q11EdgeS002G026082E0LogP6) / ((1 : Rat) - (q11EdgeS002G026082E0LogY ^ 2))))) + ((q11EdgeS002G026082E0LogUp - q11EdgeS002G026082E0LogDown) / q11EdgeS002G026082E0LogDown)) + ((q11EdgeS002G026082E0LogK : Rat) * L2.hi)) = N3.frac (1650930213487993741892155474342995616828855978186454252000621896631877535789687015634986433821947579837348486494860058056700604297561792960055794212508034590971134010170859) (944401382757155736735685665162245014736602495983040054870060070806146336600164996370996005935773355238020532666372109957045375549077029562287504490496000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (8499612444814401630621170986460205132629422463847360493830540637255317029401484967338964053421960197142184793997348989613408379941693266060587540414464000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1922082071510 : Int) * 8499612444814401630621170986460205132629422463847360493830540637255317029401484967338964053421960197142184793997348989613408379941693266060587540414464000000000000000000000 ≤ (14858371919184317100989667981094705987682871600501084360526091422846506321330267266501005857299115024083207282718798032892196674092957248041985073042547655265713777942950589 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2516974214641044733886531429433337454286900067596697094018844126730070394650225961552771206166150635316300614940501270357866285468719603777020260936413788564206975727960064 rfl
  have hInt115 : (14858371919184317100989667981094705987682871600501084360526091422846506321330267266501005857299115024083207282718798032892196674092957248041985073042547655265713777942950589 : Int) * 1099511627776 < ((1922082071510 : Int)+1) * 8499612444814401630621170986460205132629422463847360493830540637255317029401484967338964053421960197142184793997348989613408379941693266060587540414464000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5982638230173356896734639557026867678342522396250663399811696510525246634751259005786192847255809561825884179056847719255542094472973662283567279478050211435793024272039935 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS002G026082E0LogY * q11EdgeS002G026082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS002G026082E0LogY) * q11EdgeS002G026082E0LogP6) / ((1 : Rat) - (q11EdgeS002G026082E0LogY ^ 2))))) + ((q11EdgeS002G026082E0LogK : Rat) * L2.lo))) = N3.frac (1922082071510) 1099511627776 := root129_rdn_cert (1922082071510 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (944401382757155736735685665162245014736602495983040054870060070806146336600164996370996005935773355238020532666372109957045375549077029562287504490496000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1922082071796 : Int)-1) * 944401382757155736735685665162245014736602495983040054870060070806146336600164996370996005935773355238020532666372109957045375549077029562287504490496000000000000000000000 < (1650930213487993741892155474342995616828855978186454252000621896631877535789687015634986433821947579837348486494860058056700604297561792960055794212508034590971134010170859 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 826501953948774235205962065189384085207269203844745718841934754811895390792836570545516120053730923603554458605420842901215364330015011842271605436865908151595718970179583 rfl
  have hInt119 : (1650930213487993741892155474342995616828855978186454252000621896631877535789687015634986433821947579837348486494860058056700604297561792960055794212508034590971134010170859 : Int) * 1099511627776 ≤ (1922082071796 : Int) * 944401382757155736735685665162245014736602495983040054870060070806146336600164996370996005935773355238020532666372109957045375549077029562287504490496000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 117899428808381501529723599972860929529333292138294336028125315994250945807328425825479885882042431634466074060951267055830011219062017720015899053630091848404281029820416 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS002G026082E0LogY * q11EdgeS002G026082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS002G026082E0LogY) * q11EdgeS002G026082E0LogP6) / ((1 : Rat) - (q11EdgeS002G026082E0LogY ^ 2))))) + ((q11EdgeS002G026082E0LogUp - q11EdgeS002G026082E0LogDown) / q11EdgeS002G026082E0LogDown)) + ((q11EdgeS002G026082E0LogK : Rat) * L2.hi))) = N3.frac (1922082071796) 1099511627776 := root129_rup_cert (1922082071796 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS002G026082E0LogPositive.lo = N3.frac (961041035755) (549755813888) := rfl
  have hBridge122 : q11EdgeS002G026082E0LogPositive.hi = N3.frac (480520517949) (274877906944) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1922082071510 : Int) * 549755813888 = (961041035755 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS002G026082E0LogY * q11EdgeS002G026082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS002G026082E0LogY) * q11EdgeS002G026082E0LogP6) / ((1 : Rat) - (q11EdgeS002G026082E0LogY ^ 2))))) + ((q11EdgeS002G026082E0LogK : Rat) * L2.lo))) = q11EdgeS002G026082E0LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1922082071796 : Int) * 274877906944 = (480520517949 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS002G026082E0LogY * q11EdgeS002G026082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS002G026082E0LogY) * q11EdgeS002G026082E0LogP6) / ((1 : Rat) - (q11EdgeS002G026082E0LogY ^ 2))))) + ((q11EdgeS002G026082E0LogUp - q11EdgeS002G026082E0LogDown) / q11EdgeS002G026082E0LogDown)) + ((q11EdgeS002G026082E0LogK : Rat) * L2.hi))) = q11EdgeS002G026082E0LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS002G026082E0LogValue : QI := ⟨((961041035755 : Rat) / 549755813888), ((480520517949 : Rat) / 274877906944)⟩
theorem q11EdgeS002G026082E0LogValue_exact : logI q11EdgeS002G026082E0LogArgument = q11EdgeS002G026082E0LogValue := by
  refine q11LogI082_exact q11EdgeS002G026082E0LogArgument q11EdgeS002G026082E0LogK q11EdgeS002G026082E0LogPositive q11EdgeS002G026082E0LogValue q11EdgeS002G026082E0LogK_exact q11EdgeS002G026082E0LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G026082E0LogArgument = N3.frac (145526595884434527667805470196483577281379041) (25336230298277698684051810035956376025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (25336230298277698684051810035956376025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25336230298277698684051810035956376024999999 rfl
  have hInt7 : (0 : Int) * 25336230298277698684051810035956376025000000 < (145526595884434527667805470196483577281379041 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 145526595884434527667805470196483577281379040 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS002G026082E0LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G026082E0LogPositive.lo = N3.frac (961041035755) (549755813888) := rfl
  have hBridge10 : q11EdgeS002G026082E0LogPositive.hi = N3.frac (480520517949) (274877906944) := rfl
  have hBridge11 : q11EdgeS002G026082E0LogValue.lo = N3.frac (961041035755) (549755813888) := rfl
  have hBridge12 : q11EdgeS002G026082E0LogValue.hi = N3.frac (480520517949) (274877906944) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (961041035755 : Int) * 549755813888 = (961041035755 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS002G026082E0LogPositive.lo = q11EdgeS002G026082E0LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (480520517949 : Int) * 274877906944 = (480520517949 : Int) * 274877906944 := rfl
  have hBridge20 : q11EdgeS002G026082E0LogPositive.hi = q11EdgeS002G026082E0LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS002G026082E0AtanMagnitude : Rat := ((12026966687917551602929 : Rat) / 937373016550000000000)
def q11EdgeS002G026082E0AtanReduced : Rat := ((937373016550000000000 : Rat) / 12026966687917551602929)
def q11EdgeS002G026082E0AtanRatio : Rat := ((937373016550000000000 : Rat) / 12026966687917551602929)
def q11EdgeS002G026082E0AtanDown : Rat := ((85695134775 : Rat) / 1099511627776)
def q11EdgeS002G026082E0AtanUp : Rat := ((10711891847 : Rat) / 137438953472)
def q11EdgeS002G026082E0AtanIndex : Nat := 0
theorem q11EdgeS002G026082E0AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS002G026082E0AtanArgument = q11EdgeS002G026082E0AtanMagnitude := by
  have hBridge1 : q11EdgeS002G026082E0AtanArgument = N3.frac (12026966687917551602929) (937373016550000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (937373016550000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 937373016549999999999 rfl
  have hInt5 : (0 : Int) * 937373016550000000000 ≤ (12026966687917551602929 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 12026966687917551602929 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS002G026082E0AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS002G026082E0AtanMagnitude = N3.frac (12026966687917551602929) (937373016550000000000) := rfl
  have hInt8 : (937373016550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (937373016550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (12026966687917551602929 : Int) * 937373016550000000000 = (12026966687917551602929 : Int) * 937373016550000000000 := rfl
  have hBridge11 : q11EdgeS002G026082E0AtanArgument = q11EdgeS002G026082E0AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS002G026082E0AtanReduced_exact : q11AtanPArg082 q11EdgeS002G026082E0AtanMagnitude = q11EdgeS002G026082E0AtanReduced := by
  have hBridge1 : q11EdgeS002G026082E0AtanMagnitude = N3.frac (12026966687917551602929) (937373016550000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (937373016550000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 937373016549999999999 rfl
  have hInt5 : (1 : Int) * 937373016550000000000 < (12026966687917551602929 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11089593671367551602928 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS002G026082E0AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (937373016550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (12026966687917551602929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (12026966687917551602929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 937373016550000000000 * (12026966687917551602929 : Int) = (937373016550000000000 : Int) * 1 * (12026966687917551602929 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS002G026082E0AtanMagnitude) = N3.frac (937373016550000000000) (12026966687917551602929) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS002G026082E0AtanReduced = N3.frac (937373016550000000000) (12026966687917551602929) := rfl
  have hInt14 : (12026966687917551602929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (12026966687917551602929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (937373016550000000000 : Int) * 12026966687917551602929 = (937373016550000000000 : Int) * 12026966687917551602929 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS002G026082E0AtanMagnitude) = q11EdgeS002G026082E0AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS002G026082E0AtanIndex_exact : atIdx q11EdgeS002G026082E0AtanReduced = q11EdgeS002G026082E0AtanIndex := by
  have hBridge1 : q11EdgeS002G026082E0AtanReduced = N3.frac (937373016550000000000) (12026966687917551602929) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (12026966687917551602929 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12026966687917551602928 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (937373016550000000000 : Int) * 8 < (1 : Int) * 12026966687917551602929 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4527982555517551602928 rfl
  have hBridge13 : q11EdgeS002G026082E0AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS002G026082E0AtanIndex]
theorem q11EdgeS002G026082E0AtanRatio_exact : (q11EdgeS002G026082E0AtanReduced - (q11EdgeS002G026082E0AtanIndex : Rat) / 4) / (1 + q11EdgeS002G026082E0AtanReduced * ((q11EdgeS002G026082E0AtanIndex : Rat) / 4)) = q11EdgeS002G026082E0AtanRatio := by
  have hBridge1 : q11EdgeS002G026082E0AtanReduced = N3.frac (937373016550000000000) (12026966687917551602929) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS002G026082E0AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS002G026082E0AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS002G026082E0AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS002G026082E0AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (12026966687917551602929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (12026966687917551602929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((937373016550000000000 : Int) * 1 - (0 : Int) * 12026966687917551602929) * (12026966687917551602929 : Int) = (937373016550000000000 : Int) * 12026966687917551602929 * 1 := rfl
  have hBridge16 : (q11EdgeS002G026082E0AtanReduced - ((q11EdgeS002G026082E0AtanIndex : Rat) / (4 : Rat))) = N3.frac (937373016550000000000) (12026966687917551602929) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (12026966687917551602929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (937373016550000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 12026966687917551602929 * 1 := rfl
  have hBridge22 : (q11EdgeS002G026082E0AtanReduced * ((q11EdgeS002G026082E0AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS002G026082E0AtanReduced * ((q11EdgeS002G026082E0AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (12026966687917551602929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (12026966687917551602929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (937373016550000000000 : Int) * 1 * (12026966687917551602929 : Int) = (937373016550000000000 : Int) * 12026966687917551602929 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS002G026082E0AtanReduced - ((q11EdgeS002G026082E0AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G026082E0AtanReduced * ((q11EdgeS002G026082E0AtanIndex : Rat) / (4 : Rat))))) = N3.frac (937373016550000000000) (12026966687917551602929) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS002G026082E0AtanRatio = N3.frac (937373016550000000000) (12026966687917551602929) := rfl
  have hInt35 : (12026966687917551602929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (12026966687917551602929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (937373016550000000000 : Int) * 12026966687917551602929 = (937373016550000000000 : Int) * 12026966687917551602929 := rfl
  have hBridge38 : ((q11EdgeS002G026082E0AtanReduced - ((q11EdgeS002G026082E0AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G026082E0AtanReduced * ((q11EdgeS002G026082E0AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS002G026082E0AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS002G026082E0AtanDown_exact : rdn q11EdgeS002G026082E0AtanRatio = q11EdgeS002G026082E0AtanDown := by
  have hBridge1 : q11EdgeS002G026082E0AtanRatio = N3.frac (937373016550000000000) (12026966687917551602929) := rfl
  have hInt2 : 0 < (12026966687917551602929 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (85695134775 : Int) * 12026966687917551602929 ≤ (937373016550000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4659938991782060244025 rfl
  have hInt4 : (937373016550000000000 : Int) * 1099511627776 < ((85695134775 : Int)+1) * 12026966687917551602929 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7367027696135491358903 rfl
  have hBridge5 : (rdn q11EdgeS002G026082E0AtanRatio) = N3.frac (85695134775) 1099511627776 := root129_rdn_cert (85695134775 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G026082E0AtanDown = N3.frac (85695134775) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (85695134775 : Int) * 1099511627776 = (85695134775 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS002G026082E0AtanRatio) = q11EdgeS002G026082E0AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS002G026082E0AtanUp_exact : rup q11EdgeS002G026082E0AtanRatio = q11EdgeS002G026082E0AtanUp := by
  have hBridge1 : q11EdgeS002G026082E0AtanRatio = N3.frac (937373016550000000000) (12026966687917551602929) := rfl
  have hInt2 : 0 < (12026966687917551602929 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((85695134776 : Int)-1) * 12026966687917551602929 < (937373016550000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4659938991782060244024 rfl
  have hInt4 : (937373016550000000000 : Int) * 1099511627776 ≤ (85695134776 : Int) * 12026966687917551602929 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7367027696135491358904 rfl
  have hBridge5 : (rup q11EdgeS002G026082E0AtanRatio) = N3.frac (85695134776) 1099511627776 := root129_rup_cert (85695134776 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G026082E0AtanUp = N3.frac (10711891847) (137438953472) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (85695134776 : Int) * 137438953472 = (10711891847 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS002G026082E0AtanRatio) = q11EdgeS002G026082E0AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS002G026082E0AtanH0 : Rat := ((198432095501834907508547447511123742433067587732359063870132288733321008479657924948355143761346672648884351025597477565577 : Rat) / (77 * 2 ^ 400))
def q11EdgeS002G026082E0AtanH1 : Rat := ((163874140105894616233966792821229232454805341084270382774602290097371871370240006544675186501627477 : Rat) / (231 * 2 ^ 320))
def q11EdgeS002G026082E0AtanH2 : Rat := ((135459696988505230676323158604355929465369952454757722508832675422760500877 : Rat) / (385 * 2 ^ 240))
def q11EdgeS002G026082E0AtanH3 : Rat := ((16000939845258175440544253387637343968999949227111 : Rat) / (77 * 2 ^ 160))
def q11EdgeS002G026082E0AtanH4 : Rat := ((13232091110643972193062311 : Rat) / (99 * 2 ^ 80))
def q11EdgeS002G026082E0AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G026082E0AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G026082E0AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G026082E0AtanP1 : Rat := ((7343656124105414300625 : Rat) / (1 * 2 ^ 80))
def q11EdgeS002G026082E0AtanP2 : Rat := ((53929285269110956124695028729776257875390625 : Rat) / (1 * 2 ^ 160))
def q11EdgeS002G026082E0AtanP3 : Rat := ((396038126035134578870461401719187144041379238510101451133056640625 : Rat) / (1 * 2 ^ 240))
def q11EdgeS002G026082E0AtanP4 : Rat := ((2908367809637147971363054191250116389774830039723776285962495549233637217089996337890625 : Rat) / (1 * 2 ^ 320))
def q11EdgeS002G026082E0AtanP5 : Rat := ((21358053076392891476407632627338658327017307615954636600680178519821039929379408187852574785080051422119140625 : Rat) / (1 * 2 ^ 400))
def q11EdgeS002G026082E0AtanP6 : Rat := ((156846197273421141548547899216804782325967081650465469203385879661483763679402701082535032934019981247854859413700163364410400390625 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS002G026082E0AtanH6_exact : hsum (-q11EdgeS002G026082E0AtanDown ^ 2) 6 0 = q11EdgeS002G026082E0AtanH6 := by
  have hBridge1 : q11EdgeS002G026082E0AtanDown = N3.frac (85695134775) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (85695134775 : Int) * (85695134775 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7343656124105414300625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G026082E0AtanDown * q11EdgeS002G026082E0AtanDown) = N3.frac (7343656124105414300625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G026082E0AtanDown ^ 2) = (q11EdgeS002G026082E0AtanDown * q11EdgeS002G026082E0AtanDown) := pow_two q11EdgeS002G026082E0AtanDown
  have hBridge8 : (q11EdgeS002G026082E0AtanDown ^ 2) = N3.frac (7343656124105414300625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G026082E0AtanDown ^ 2)) = N3.frac (-7343656124105414300625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (7343656124105414300625) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G026082E0AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS002G026082E0AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS002G026082E0AtanH5_exact : hsum (-q11EdgeS002G026082E0AtanDown ^ 2) 5 1 = q11EdgeS002G026082E0AtanH5 := by
  have hBridge1 : q11EdgeS002G026082E0AtanDown = N3.frac (85695134775) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (85695134775 : Int) * (85695134775 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7343656124105414300625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G026082E0AtanDown * q11EdgeS002G026082E0AtanDown) = N3.frac (7343656124105414300625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G026082E0AtanDown ^ 2) = (q11EdgeS002G026082E0AtanDown * q11EdgeS002G026082E0AtanDown) := pow_two q11EdgeS002G026082E0AtanDown
  have hBridge8 : (q11EdgeS002G026082E0AtanDown ^ 2) = N3.frac (7343656124105414300625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G026082E0AtanDown ^ 2)) = N3.frac (-7343656124105414300625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (7343656124105414300625) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G026082E0AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G026082E0AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-7343656124105414300625 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS002G026082E0AtanDown ^ 2)) * q11EdgeS002G026082E0AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G026082E0AtanDown ^ 2)) * q11EdgeS002G026082E0AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G026082E0AtanDown ^ 2)) * q11EdgeS002G026082E0AtanH6)) = q11EdgeS002G026082E0AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G026082E0AtanDown ^ 2) 5 0 q11EdgeS002G026082E0AtanH6 q11EdgeS002G026082E0AtanH5 q11EdgeS002G026082E0AtanH6_exact hBridge33
private theorem root158SharedFracBridge_b8df2002d30359ea : q11EdgeS002G026082E0AtanH4 = N3.frac (13232091110643972193062311) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS002G026082E0AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G026082E0AtanH4_exact : hsum (-q11EdgeS002G026082E0AtanDown ^ 2) 4 2 = q11EdgeS002G026082E0AtanH4 := by
  have hBridge1 : q11EdgeS002G026082E0AtanDown = N3.frac (85695134775) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (85695134775 : Int) * (85695134775 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7343656124105414300625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G026082E0AtanDown * q11EdgeS002G026082E0AtanDown) = N3.frac (7343656124105414300625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G026082E0AtanDown ^ 2) = (q11EdgeS002G026082E0AtanDown * q11EdgeS002G026082E0AtanDown) := pow_two q11EdgeS002G026082E0AtanDown
  have hBridge8 : (q11EdgeS002G026082E0AtanDown ^ 2) = N3.frac (7343656124105414300625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G026082E0AtanDown ^ 2)) = N3.frac (-7343656124105414300625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (7343656124105414300625) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G026082E0AtanH4 = N3.frac (13232091110643972193062311) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_b8df2002d30359ea
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G026082E0AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-7343656124105414300625 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-7343656124105414300625 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS002G026082E0AtanDown ^ 2)) * q11EdgeS002G026082E0AtanH5) = N3.frac (-7343656124105414300625) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-7343656124105414300625 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13232091110643972193062311 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G026082E0AtanDown ^ 2)) * q11EdgeS002G026082E0AtanH5)) = N3.frac (13232091110643972193062311) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13232091110643972193062311 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13232091110643972193062311 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G026082E0AtanDown ^ 2)) * q11EdgeS002G026082E0AtanH5)) = q11EdgeS002G026082E0AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G026082E0AtanDown ^ 2) 4 1 q11EdgeS002G026082E0AtanH5 q11EdgeS002G026082E0AtanH4 q11EdgeS002G026082E0AtanH5_exact hBridge33
private theorem root158SharedFracBridge_20b221ad8458245b : q11EdgeS002G026082E0AtanH3 = N3.frac (16000939845258175440544253387637343968999949227111) (((77 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS002G026082E0AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G026082E0AtanH3_exact : hsum (-q11EdgeS002G026082E0AtanDown ^ 2) 3 3 = q11EdgeS002G026082E0AtanH3 := by
  have hBridge1 : q11EdgeS002G026082E0AtanDown = N3.frac (85695134775) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (85695134775 : Int) * (85695134775 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7343656124105414300625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G026082E0AtanDown * q11EdgeS002G026082E0AtanDown) = N3.frac (7343656124105414300625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G026082E0AtanDown ^ 2) = (q11EdgeS002G026082E0AtanDown * q11EdgeS002G026082E0AtanDown) := pow_two q11EdgeS002G026082E0AtanDown
  have hBridge8 : (q11EdgeS002G026082E0AtanDown ^ 2) = N3.frac (7343656124105414300625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G026082E0AtanDown ^ 2)) = N3.frac (-7343656124105414300625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (7343656124105414300625) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G026082E0AtanH3 = N3.frac (16000939845258175440544253387637343968999949227111) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_20b221ad8458245b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G026082E0AtanH4 = N3.frac (13232091110643972193062311) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_b8df2002d30359ea
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-7343656124105414300625 : Int) * (13232091110643972193062311 : Int) * (((11 * 2 ^ 160 : Nat) : Int) : Int) = (-10796880768822379956611396034538463887901249375 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G026082E0AtanDown ^ 2)) * q11EdgeS002G026082E0AtanH4) = N3.frac (-10796880768822379956611396034538463887901249375) (((11 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 160 : Nat) : Int) + (-10796880768822379956611396034538463887901249375 : Int) * 7) * (((77 * 2 ^ 160 : Nat) : Int) : Int) = (16000939845258175440544253387637343968999949227111 : Int) * 7 * ((11 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G026082E0AtanDown ^ 2)) * q11EdgeS002G026082E0AtanH4)) = N3.frac (16000939845258175440544253387637343968999949227111) (((77 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (16000939845258175440544253387637343968999949227111 : Int) * ((77 * 2 ^ 160 : Nat) : Int) = (16000939845258175440544253387637343968999949227111 : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G026082E0AtanDown ^ 2)) * q11EdgeS002G026082E0AtanH4)) = q11EdgeS002G026082E0AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G026082E0AtanDown ^ 2) 3 2 q11EdgeS002G026082E0AtanH4 q11EdgeS002G026082E0AtanH3 q11EdgeS002G026082E0AtanH4_exact hBridge33
private theorem root158SharedFracBridge_03fe4631ba52d807 : q11EdgeS002G026082E0AtanH2 = N3.frac (135459696988505230676323158604355929465369952454757722508832675422760500877) (((385 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS002G026082E0AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G026082E0AtanH2_exact : hsum (-q11EdgeS002G026082E0AtanDown ^ 2) 2 4 = q11EdgeS002G026082E0AtanH2 := by
  have hBridge1 : q11EdgeS002G026082E0AtanDown = N3.frac (85695134775) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (85695134775 : Int) * (85695134775 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7343656124105414300625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G026082E0AtanDown * q11EdgeS002G026082E0AtanDown) = N3.frac (7343656124105414300625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G026082E0AtanDown ^ 2) = (q11EdgeS002G026082E0AtanDown * q11EdgeS002G026082E0AtanDown) := pow_two q11EdgeS002G026082E0AtanDown
  have hBridge8 : (q11EdgeS002G026082E0AtanDown ^ 2) = N3.frac (7343656124105414300625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G026082E0AtanDown ^ 2)) = N3.frac (-7343656124105414300625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (7343656124105414300625) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G026082E0AtanH2 = N3.frac (135459696988505230676323158604355929465369952454757722508832675422760500877) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_03fe4631ba52d807
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G026082E0AtanH3 = N3.frac (16000939845258175440544253387637343968999949227111) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_20b221ad8458245b
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-7343656124105414300625 : Int) * (16000939845258175440544253387637343968999949227111 : Int) * (((77 * 2 ^ 240 : Nat) : Int) : Int) = (-117505399886072540318149790569759250669261520932987453306200415354244375 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G026082E0AtanDown ^ 2)) * q11EdgeS002G026082E0AtanH3) = N3.frac (-117505399886072540318149790569759250669261520932987453306200415354244375) (((77 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 240 : Nat) : Int) + (-117505399886072540318149790569759250669261520932987453306200415354244375 : Int) * 5) * (((385 * 2 ^ 240 : Nat) : Int) : Int) = (135459696988505230676323158604355929465369952454757722508832675422760500877 : Int) * 5 * ((77 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G026082E0AtanDown ^ 2)) * q11EdgeS002G026082E0AtanH3)) = N3.frac (135459696988505230676323158604355929465369952454757722508832675422760500877) (((385 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (135459696988505230676323158604355929465369952454757722508832675422760500877 : Int) * ((385 * 2 ^ 240 : Nat) : Int) = (135459696988505230676323158604355929465369952454757722508832675422760500877 : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G026082E0AtanDown ^ 2)) * q11EdgeS002G026082E0AtanH3)) = q11EdgeS002G026082E0AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G026082E0AtanDown ^ 2) 2 3 q11EdgeS002G026082E0AtanH3 q11EdgeS002G026082E0AtanH2 q11EdgeS002G026082E0AtanH3_exact hBridge33
private theorem root158SharedFracBridge_4e5566f475ae1357 : q11EdgeS002G026082E0AtanH1 = N3.frac (163874140105894616233966792821229232454805341084270382774602290097371871370240006544675186501627477) (((231 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS002G026082E0AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G026082E0AtanH1_exact : hsum (-q11EdgeS002G026082E0AtanDown ^ 2) 1 5 = q11EdgeS002G026082E0AtanH1 := by
  have hBridge1 : q11EdgeS002G026082E0AtanDown = N3.frac (85695134775) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (85695134775 : Int) * (85695134775 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7343656124105414300625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G026082E0AtanDown * q11EdgeS002G026082E0AtanDown) = N3.frac (7343656124105414300625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G026082E0AtanDown ^ 2) = (q11EdgeS002G026082E0AtanDown * q11EdgeS002G026082E0AtanDown) := pow_two q11EdgeS002G026082E0AtanDown
  have hBridge8 : (q11EdgeS002G026082E0AtanDown ^ 2) = N3.frac (7343656124105414300625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G026082E0AtanDown ^ 2)) = N3.frac (-7343656124105414300625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (7343656124105414300625) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G026082E0AtanH1 = N3.frac (163874140105894616233966792821229232454805341084270382774602290097371871370240006544675186501627477) (((231 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_4e5566f475ae1357
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G026082E0AtanH2 = N3.frac (135459696988505230676323158604355929465369952454757722508832675422760500877) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_03fe4631ba52d807
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((77 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-7343656124105414300625 : Int) * (135459696988505230676323158604355929465369952454757722508832675422760500877 : Int) * (((77 * 2 ^ 320 : Nat) : Int) : Int) = (-198953886671820036816626184608760123200969045730626837106637901646349171623105269030964730829625 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G026082E0AtanDown ^ 2)) * q11EdgeS002G026082E0AtanH2) = N3.frac (-198953886671820036816626184608760123200969045730626837106637901646349171623105269030964730829625) (((77 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((231 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 320 : Nat) : Int) + (-198953886671820036816626184608760123200969045730626837106637901646349171623105269030964730829625 : Int) * 3) * (((231 * 2 ^ 320 : Nat) : Int) : Int) = (163874140105894616233966792821229232454805341084270382774602290097371871370240006544675186501627477 : Int) * 3 * ((77 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G026082E0AtanDown ^ 2)) * q11EdgeS002G026082E0AtanH2)) = N3.frac (163874140105894616233966792821229232454805341084270382774602290097371871370240006544675186501627477) (((231 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((231 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt31 : (((231 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt32 : (163874140105894616233966792821229232454805341084270382774602290097371871370240006544675186501627477 : Int) * ((231 * 2 ^ 320 : Nat) : Int) = (163874140105894616233966792821229232454805341084270382774602290097371871370240006544675186501627477 : Int) * ((231 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G026082E0AtanDown ^ 2)) * q11EdgeS002G026082E0AtanH2)) = q11EdgeS002G026082E0AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G026082E0AtanDown ^ 2) 1 4 q11EdgeS002G026082E0AtanH2 q11EdgeS002G026082E0AtanH1 q11EdgeS002G026082E0AtanH2_exact hBridge33
private theorem root158SharedFracBridge_16a6264c61455ff3 : q11EdgeS002G026082E0AtanH0 = N3.frac (198432095501834907508547447511123742433067587732359063870132288733321008479657924948355143761346672648884351025597477565577) (((77 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS002G026082E0AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G026082E0AtanH0_exact : hsum (-q11EdgeS002G026082E0AtanDown ^ 2) 0 6 = q11EdgeS002G026082E0AtanH0 := by
  have hBridge1 : q11EdgeS002G026082E0AtanDown = N3.frac (85695134775) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (85695134775 : Int) * (85695134775 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7343656124105414300625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G026082E0AtanDown * q11EdgeS002G026082E0AtanDown) = N3.frac (7343656124105414300625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G026082E0AtanDown ^ 2) = (q11EdgeS002G026082E0AtanDown * q11EdgeS002G026082E0AtanDown) := pow_two q11EdgeS002G026082E0AtanDown
  have hBridge8 : (q11EdgeS002G026082E0AtanDown ^ 2) = N3.frac (7343656124105414300625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G026082E0AtanDown ^ 2)) = N3.frac (-7343656124105414300625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (7343656124105414300625) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G026082E0AtanH0 = N3.frac (198432095501834907508547447511123742433067587732359063870132288733321008479657924948355143761346672648884351025597477565577) (((77 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_16a6264c61455ff3
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G026082E0AtanH1 = N3.frac (163874140105894616233966792821229232454805341084270382774602290097371871370240006544675186501627477) (((231 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_4e5566f475ae1357
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((231 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt22 : (((77 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-7343656124105414300625 : Int) * (163874140105894616233966792821229232454805341084270382774602290097371871370240006544675186501627477 : Int) * (((77 * 2 ^ 400 : Nat) : Int) : Int) = (-401145110857053894958328733108171890319758315491146617828481720308858415638847038127548441223940371680193216304079424375 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((231 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G026082E0AtanDown ^ 2)) * q11EdgeS002G026082E0AtanH1) = N3.frac (-401145110857053894958328733108171890319758315491146617828481720308858415638847038127548441223940371680193216304079424375) (((77 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((77 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 400 : Nat) : Int) + (-401145110857053894958328733108171890319758315491146617828481720308858415638847038127548441223940371680193216304079424375 : Int) * 1) * (((77 * 2 ^ 400 : Nat) : Int) : Int) = (198432095501834907508547447511123742433067587732359063870132288733321008479657924948355143761346672648884351025597477565577 : Int) * 1 * ((77 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G026082E0AtanDown ^ 2)) * q11EdgeS002G026082E0AtanH1)) = N3.frac (198432095501834907508547447511123742433067587732359063870132288733321008479657924948355143761346672648884351025597477565577) (((77 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (198432095501834907508547447511123742433067587732359063870132288733321008479657924948355143761346672648884351025597477565577 : Int) * ((77 * 2 ^ 400 : Nat) : Int) = (198432095501834907508547447511123742433067587732359063870132288733321008479657924948355143761346672648884351025597477565577 : Int) * ((77 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G026082E0AtanDown ^ 2)) * q11EdgeS002G026082E0AtanH1)) = q11EdgeS002G026082E0AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G026082E0AtanDown ^ 2) 0 5 q11EdgeS002G026082E0AtanH1 q11EdgeS002G026082E0AtanH0 q11EdgeS002G026082E0AtanH1_exact hBridge33
theorem q11EdgeS002G026082E0AtanP0_exact : (q11EdgeS002G026082E0AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS002G026082E0AtanP0 := by
  have hBridge1 : q11EdgeS002G026082E0AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G026082E0AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_42b29b4ad51c667d : q11EdgeS002G026082E0AtanP1 = N3.frac (7343656124105414300625) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS002G026082E0AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G026082E0AtanP1_exact : (q11EdgeS002G026082E0AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS002G026082E0AtanP1 := by
  have hBridge1 : q11EdgeS002G026082E0AtanP1 = N3.frac (7343656124105414300625) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_42b29b4ad51c667d
  have hBridge2 : q11EdgeS002G026082E0AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G026082E0AtanDown = N3.frac (85695134775) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (85695134775 : Int) * (85695134775 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7343656124105414300625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G026082E0AtanDown * q11EdgeS002G026082E0AtanDown) = N3.frac (7343656124105414300625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G026082E0AtanDown ^ 2) = (q11EdgeS002G026082E0AtanDown * q11EdgeS002G026082E0AtanDown) := pow_two q11EdgeS002G026082E0AtanDown
  have hBridge10 : (q11EdgeS002G026082E0AtanDown ^ 2) = N3.frac (7343656124105414300625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (7343656124105414300625 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7343656124105414300625 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G026082E0AtanP0 * (q11EdgeS002G026082E0AtanDown ^ 2)) = N3.frac (7343656124105414300625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (7343656124105414300625 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (7343656124105414300625 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G026082E0AtanP0 * (q11EdgeS002G026082E0AtanDown ^ 2)) = q11EdgeS002G026082E0AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G026082E0AtanDown ^ 2) 0 q11EdgeS002G026082E0AtanP0 q11EdgeS002G026082E0AtanP1 q11EdgeS002G026082E0AtanP0_exact hBridge19
private theorem root158SharedFracBridge_c657383233a601f7 : q11EdgeS002G026082E0AtanP2 = N3.frac (53929285269110956124695028729776257875390625) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS002G026082E0AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G026082E0AtanP2_exact : (q11EdgeS002G026082E0AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS002G026082E0AtanP2 := by
  have hBridge1 : q11EdgeS002G026082E0AtanP2 = N3.frac (53929285269110956124695028729776257875390625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_c657383233a601f7
  have hBridge2 : q11EdgeS002G026082E0AtanP1 = N3.frac (7343656124105414300625) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_42b29b4ad51c667d
  have hBridge3 : q11EdgeS002G026082E0AtanDown = N3.frac (85695134775) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (85695134775 : Int) * (85695134775 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7343656124105414300625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G026082E0AtanDown * q11EdgeS002G026082E0AtanDown) = N3.frac (7343656124105414300625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G026082E0AtanDown ^ 2) = (q11EdgeS002G026082E0AtanDown * q11EdgeS002G026082E0AtanDown) := pow_two q11EdgeS002G026082E0AtanDown
  have hBridge10 : (q11EdgeS002G026082E0AtanDown ^ 2) = N3.frac (7343656124105414300625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (7343656124105414300625 : Int) * (7343656124105414300625 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (53929285269110956124695028729776257875390625 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G026082E0AtanP1 * (q11EdgeS002G026082E0AtanDown ^ 2)) = N3.frac (53929285269110956124695028729776257875390625) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (53929285269110956124695028729776257875390625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (53929285269110956124695028729776257875390625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G026082E0AtanP1 * (q11EdgeS002G026082E0AtanDown ^ 2)) = q11EdgeS002G026082E0AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G026082E0AtanDown ^ 2) 1 q11EdgeS002G026082E0AtanP1 q11EdgeS002G026082E0AtanP2 q11EdgeS002G026082E0AtanP1_exact hBridge19
private theorem root158SharedFracBridge_f6a77a86852872bd : q11EdgeS002G026082E0AtanP3 = N3.frac (396038126035134578870461401719187144041379238510101451133056640625) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS002G026082E0AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G026082E0AtanP3_exact : (q11EdgeS002G026082E0AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS002G026082E0AtanP3 := by
  have hBridge1 : q11EdgeS002G026082E0AtanP3 = N3.frac (396038126035134578870461401719187144041379238510101451133056640625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_f6a77a86852872bd
  have hBridge2 : q11EdgeS002G026082E0AtanP2 = N3.frac (53929285269110956124695028729776257875390625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_c657383233a601f7
  have hBridge3 : q11EdgeS002G026082E0AtanDown = N3.frac (85695134775) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (85695134775 : Int) * (85695134775 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7343656124105414300625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G026082E0AtanDown * q11EdgeS002G026082E0AtanDown) = N3.frac (7343656124105414300625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G026082E0AtanDown ^ 2) = (q11EdgeS002G026082E0AtanDown * q11EdgeS002G026082E0AtanDown) := pow_two q11EdgeS002G026082E0AtanDown
  have hBridge10 : (q11EdgeS002G026082E0AtanDown ^ 2) = N3.frac (7343656124105414300625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (53929285269110956124695028729776257875390625 : Int) * (7343656124105414300625 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (396038126035134578870461401719187144041379238510101451133056640625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G026082E0AtanP2 * (q11EdgeS002G026082E0AtanDown ^ 2)) = N3.frac (396038126035134578870461401719187144041379238510101451133056640625) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (396038126035134578870461401719187144041379238510101451133056640625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (396038126035134578870461401719187144041379238510101451133056640625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G026082E0AtanP2 * (q11EdgeS002G026082E0AtanDown ^ 2)) = q11EdgeS002G026082E0AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G026082E0AtanDown ^ 2) 2 q11EdgeS002G026082E0AtanP2 q11EdgeS002G026082E0AtanP3 q11EdgeS002G026082E0AtanP2_exact hBridge19
private theorem root158SharedFracBridge_67520635c1764139 : q11EdgeS002G026082E0AtanP4 = N3.frac (2908367809637147971363054191250116389774830039723776285962495549233637217089996337890625) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS002G026082E0AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G026082E0AtanP4_exact : (q11EdgeS002G026082E0AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS002G026082E0AtanP4 := by
  have hBridge1 : q11EdgeS002G026082E0AtanP4 = N3.frac (2908367809637147971363054191250116389774830039723776285962495549233637217089996337890625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_67520635c1764139
  have hBridge2 : q11EdgeS002G026082E0AtanP3 = N3.frac (396038126035134578870461401719187144041379238510101451133056640625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_f6a77a86852872bd
  have hBridge3 : q11EdgeS002G026082E0AtanDown = N3.frac (85695134775) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (85695134775 : Int) * (85695134775 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7343656124105414300625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G026082E0AtanDown * q11EdgeS002G026082E0AtanDown) = N3.frac (7343656124105414300625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G026082E0AtanDown ^ 2) = (q11EdgeS002G026082E0AtanDown * q11EdgeS002G026082E0AtanDown) := pow_two q11EdgeS002G026082E0AtanDown
  have hBridge10 : (q11EdgeS002G026082E0AtanDown ^ 2) = N3.frac (7343656124105414300625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (396038126035134578870461401719187144041379238510101451133056640625 : Int) * (7343656124105414300625 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (2908367809637147971363054191250116389774830039723776285962495549233637217089996337890625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G026082E0AtanP3 * (q11EdgeS002G026082E0AtanDown ^ 2)) = N3.frac (2908367809637147971363054191250116389774830039723776285962495549233637217089996337890625) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2908367809637147971363054191250116389774830039723776285962495549233637217089996337890625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (2908367809637147971363054191250116389774830039723776285962495549233637217089996337890625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G026082E0AtanP3 * (q11EdgeS002G026082E0AtanDown ^ 2)) = q11EdgeS002G026082E0AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G026082E0AtanDown ^ 2) 3 q11EdgeS002G026082E0AtanP3 q11EdgeS002G026082E0AtanP4 q11EdgeS002G026082E0AtanP3_exact hBridge19
private theorem root158SharedFracBridge_7a42963ae1710c7d : q11EdgeS002G026082E0AtanP5 = N3.frac (21358053076392891476407632627338658327017307615954636600680178519821039929379408187852574785080051422119140625) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS002G026082E0AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G026082E0AtanP5_exact : (q11EdgeS002G026082E0AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS002G026082E0AtanP5 := by
  have hBridge1 : q11EdgeS002G026082E0AtanP5 = N3.frac (21358053076392891476407632627338658327017307615954636600680178519821039929379408187852574785080051422119140625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_7a42963ae1710c7d
  have hBridge2 : q11EdgeS002G026082E0AtanP4 = N3.frac (2908367809637147971363054191250116389774830039723776285962495549233637217089996337890625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_67520635c1764139
  have hBridge3 : q11EdgeS002G026082E0AtanDown = N3.frac (85695134775) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (85695134775 : Int) * (85695134775 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7343656124105414300625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G026082E0AtanDown * q11EdgeS002G026082E0AtanDown) = N3.frac (7343656124105414300625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G026082E0AtanDown ^ 2) = (q11EdgeS002G026082E0AtanDown * q11EdgeS002G026082E0AtanDown) := pow_two q11EdgeS002G026082E0AtanDown
  have hBridge10 : (q11EdgeS002G026082E0AtanDown ^ 2) = N3.frac (7343656124105414300625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2908367809637147971363054191250116389774830039723776285962495549233637217089996337890625 : Int) * (7343656124105414300625 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (21358053076392891476407632627338658327017307615954636600680178519821039929379408187852574785080051422119140625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G026082E0AtanP4 * (q11EdgeS002G026082E0AtanDown ^ 2)) = N3.frac (21358053076392891476407632627338658327017307615954636600680178519821039929379408187852574785080051422119140625) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (21358053076392891476407632627338658327017307615954636600680178519821039929379408187852574785080051422119140625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (21358053076392891476407632627338658327017307615954636600680178519821039929379408187852574785080051422119140625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G026082E0AtanP4 * (q11EdgeS002G026082E0AtanDown ^ 2)) = q11EdgeS002G026082E0AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G026082E0AtanDown ^ 2) 4 q11EdgeS002G026082E0AtanP4 q11EdgeS002G026082E0AtanP5 q11EdgeS002G026082E0AtanP4_exact hBridge19
private theorem root158SharedFracBridge_fac8b036dea81428 : q11EdgeS002G026082E0AtanP6 = N3.frac (156846197273421141548547899216804782325967081650465469203385879661483763679402701082535032934019981247854859413700163364410400390625) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS002G026082E0AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G026082E0AtanP6_exact : (q11EdgeS002G026082E0AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS002G026082E0AtanP6 := by
  have hBridge1 : q11EdgeS002G026082E0AtanP6 = N3.frac (156846197273421141548547899216804782325967081650465469203385879661483763679402701082535032934019981247854859413700163364410400390625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_fac8b036dea81428
  have hBridge2 : q11EdgeS002G026082E0AtanP5 = N3.frac (21358053076392891476407632627338658327017307615954636600680178519821039929379408187852574785080051422119140625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_7a42963ae1710c7d
  have hBridge3 : q11EdgeS002G026082E0AtanDown = N3.frac (85695134775) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (85695134775 : Int) * (85695134775 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7343656124105414300625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G026082E0AtanDown * q11EdgeS002G026082E0AtanDown) = N3.frac (7343656124105414300625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G026082E0AtanDown ^ 2) = (q11EdgeS002G026082E0AtanDown * q11EdgeS002G026082E0AtanDown) := pow_two q11EdgeS002G026082E0AtanDown
  have hBridge10 : (q11EdgeS002G026082E0AtanDown ^ 2) = N3.frac (7343656124105414300625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (21358053076392891476407632627338658327017307615954636600680178519821039929379408187852574785080051422119140625 : Int) * (7343656124105414300625 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (156846197273421141548547899216804782325967081650465469203385879661483763679402701082535032934019981247854859413700163364410400390625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G026082E0AtanP5 * (q11EdgeS002G026082E0AtanDown ^ 2)) = N3.frac (156846197273421141548547899216804782325967081650465469203385879661483763679402701082535032934019981247854859413700163364410400390625) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (156846197273421141548547899216804782325967081650465469203385879661483763679402701082535032934019981247854859413700163364410400390625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (156846197273421141548547899216804782325967081650465469203385879661483763679402701082535032934019981247854859413700163364410400390625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G026082E0AtanP5 * (q11EdgeS002G026082E0AtanDown ^ 2)) = q11EdgeS002G026082E0AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G026082E0AtanDown ^ 2) 5 q11EdgeS002G026082E0AtanP5 q11EdgeS002G026082E0AtanP6 q11EdgeS002G026082E0AtanP5_exact hBridge19
def q11EdgeS002G026082E0AtanSeries : QI := ⟨((267245924076983962795009418395333805690774101893388903277810409829313153061290533111953134802205299901475428498488454229976481688169452864087043579887706573525 : Rat) / (1001 * 2 ^ 520)), ((267245924080110903001101927596533336441119116154669258414822860461768198813661494331017487210257284409861058707139679983837002457486862998413793647070611633451 : Rat) / (1001 * 2 ^ 520))⟩
def q11EdgeS002G026082E0AtanShifted : QI := ⟨((267245924076983962795009418395333805690774101893388903277810409829313153061290533111953134802205299901475428498488454229976481688169452864087043579887706573525 : Rat) / (1001 * 2 ^ 520)), ((267245924080110903001101927596533336441119116154669258414822860461768198813661494331017487210257284409861058707139679983837002457486862998413793647070611633451 : Rat) / (1001 * 2 ^ 520))⟩
def q11EdgeS002G026082E0AtanPositive : QI := ⟨((489210619903176518871272974602342987874098903223789472781224491731751957160205862163885813771760713781316945294600513169967524184570591358200437193858472852064118770876031173 : Rat) / (95462799072265625 * 2 ^ 520)), ((489210619903474727129260155821985281953124860427748131158226179017276675210149843909193371280658935634460860061809233928185450666635276319668623366549073815758401923055607611 : Rat) / (95462799072265625 * 2 ^ 520))⟩
def q11EdgeS002G026082E0AtanValue : QI := ⟨((820793290463 : Rat) / 549755813888), ((25649790327 : Rat) / 17179869184)⟩
private theorem root158SharedFracBridge_80b9f848be3b39ab : q11EdgeS002G026082E0AtanSeries.lo = N3.frac (267245924076983962795009418395333805690774101893388903277810409829313153061290533111953134802205299901475428498488454229976481688169452864087043579887706573525) (((1001 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G026082E0AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_0e87301d5723d702 : q11EdgeS002G026082E0AtanSeries.hi = N3.frac (267245924080110903001101927596533336441119116154669258414822860461768198813661494331017487210257284409861058707139679983837002457486862998413793647070611633451) (((1001 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G026082E0AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G026082E0AtanSeries_exact : atser q11EdgeS002G026082E0AtanRatio = q11EdgeS002G026082E0AtanSeries := by
  refine q11Atser082_exact q11EdgeS002G026082E0AtanRatio q11EdgeS002G026082E0AtanDown q11EdgeS002G026082E0AtanUp q11EdgeS002G026082E0AtanH0 q11EdgeS002G026082E0AtanP6 q11EdgeS002G026082E0AtanSeries
    q11EdgeS002G026082E0AtanDown_exact q11EdgeS002G026082E0AtanUp_exact q11EdgeS002G026082E0AtanH0_exact q11EdgeS002G026082E0AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G026082E0AtanDown = N3.frac (85695134775) (1099511627776) := rfl
  have hBridge5 : q11EdgeS002G026082E0AtanUp = N3.frac (10711891847) (137438953472) := rfl
  have hBridge6 : q11EdgeS002G026082E0AtanH0 = N3.frac (198432095501834907508547447511123742433067587732359063870132288733321008479657924948355143761346672648884351025597477565577) (((77 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_16a6264c61455ff3
  have hBridge7 : q11EdgeS002G026082E0AtanP6 = N3.frac (156846197273421141548547899216804782325967081650465469203385879661483763679402701082535032934019981247854859413700163364410400390625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_fac8b036dea81428
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (85695134775 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 85695134775 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS002G026082E0AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((77 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt14 : (((77 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt15 : (85695134775 : Int) * (198432095501834907508547447511123742433067587732359063870132288733321008479657924948355143761346672648884351025597477565577 : Int) * (((77 * 2 ^ 440 : Nat) : Int) : Int) = (17004665167715413658744632978947987419504113347408646607043819580081157855003203724346128959193103548143950714526985314882159915640175 : Int) * 1099511627776 * ((77 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS002G026082E0AtanDown * q11EdgeS002G026082E0AtanH0) = N3.frac (17004665167715413658744632978947987419504113347408646607043819580081157855003203724346128959193103548143950714526985314882159915640175) (((77 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (85695134775 : Int) * (156846197273421141548547899216804782325967081650465469203385879661483763679402701082535032934019981247854859413700163364410400390625 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (13440956014292062250337164428927202766288287044250067824867764843922782504980664360766878045939905975577894857095712980952666699886322021484375 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS002G026082E0AtanDown * q11EdgeS002G026082E0AtanP6) = N3.frac (13440956014292062250337164428927202766288287044250067824867764843922782504980664360766878045939905975577894857095712980952666699886322021484375) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (13440956014292062250337164428927202766288287044250067824867764843922782504980664360766878045939905975577894857095712980952666699886322021484375 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (13440956014292062250337164428927202766288287044250067824867764843922782504980664360766878045939905975577894857095712980952666699886322021484375 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS002G026082E0AtanDown * q11EdgeS002G026082E0AtanP6) / (13 : Rat)) = N3.frac (13440956014292062250337164428927202766288287044250067824867764843922782504980664360766878045939905975577894857095712980952666699886322021484375) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((77 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt32 : ((17004665167715413658744632978947987419504113347408646607043819580081157855003203724346128959193103548143950714526985314882159915640175 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (13440956014292062250337164428927202766288287044250067824867764843922782504980664360766878045939905975577894857095712980952666699886322021484375 : Int) * ((77 * 2 ^ 440 : Nat) : Int)) * (((1001 * 2 ^ 520 : Nat) : Int) : Int) = (267245924076983962795009418395333805690774101893388903277810409829313153061290533111953134802205299901475428498488454229976481688169452864087043579887706573525 : Int) * ((77 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS002G026082E0AtanDown * q11EdgeS002G026082E0AtanH0) - ((q11EdgeS002G026082E0AtanDown * q11EdgeS002G026082E0AtanP6) / (13 : Rat))) = N3.frac (267245924076983962795009418395333805690774101893388903277810409829313153061290533111953134802205299901475428498488454229976481688169452864087043579887706573525) (((1001 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((77 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt37 : ((17004665167715413658744632978947987419504113347408646607043819580081157855003203724346128959193103548143950714526985314882159915640175 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (13440956014292062250337164428927202766288287044250067824867764843922782504980664360766878045939905975577894857095712980952666699886322021484375 : Int) * ((77 * 2 ^ 440 : Nat) : Int)) * (((1001 * 2 ^ 520 : Nat) : Int) : Int) = (267245924076986032702235619372920357614096156682614911674015224339758182697076497220458901824516858000694503244008693225784474427968519574758826073479015167275 : Int) * ((77 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS002G026082E0AtanDown * q11EdgeS002G026082E0AtanH0) + ((q11EdgeS002G026082E0AtanDown * q11EdgeS002G026082E0AtanP6) / (13 : Rat))) = N3.frac (267245924076986032702235619372920357614096156682614911674015224339758182697076497220458901824516858000694503244008693225784474427968519574758826073479015167275) (((1001 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((10711891847 : Int) * 1099511627776 - (85695134775 : Int) * 137438953472) * (1099511627776 : Int) = (1 : Int) * 137438953472 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS002G026082E0AtanUp - q11EdgeS002G026082E0AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt47 : ((267245924076986032702235619372920357614096156682614911674015224339758182697076497220458901824516858000694503244008693225784474427968519574758826073479015167275 : Int) * 1099511627776 + (1 : Int) * ((1001 * 2 ^ 520 : Nat) : Int)) * (((1001 * 2 ^ 520 : Nat) : Int) : Int) = (267245924080110903001101927596533336441119116154669258414822860461768198813661494331017487210257284409861058707139679983837002457486862998413793647070611633451 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS002G026082E0AtanDown * q11EdgeS002G026082E0AtanH0) + ((q11EdgeS002G026082E0AtanDown * q11EdgeS002G026082E0AtanP6) / (13 : Rat))) + (q11EdgeS002G026082E0AtanUp - q11EdgeS002G026082E0AtanDown)) = N3.frac (267245924080110903001101927596533336441119116154669258414822860461768198813661494331017487210257284409861058707139679983837002457486862998413793647070611633451) (((1001 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS002G026082E0AtanSeries.lo = N3.frac (267245924076983962795009418395333805690774101893388903277810409829313153061290533111953134802205299901475428498488454229976481688169452864087043579887706573525) (((1001 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_80b9f848be3b39ab
  have hBridge52 : q11EdgeS002G026082E0AtanSeries.hi = N3.frac (267245924080110903001101927596533336441119116154669258414822860461768198813661494331017487210257284409861058707139679983837002457486862998413793647070611633451) (((1001 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0e87301d5723d702
  have hInt53 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt54 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt55 : (267245924076983962795009418395333805690774101893388903277810409829313153061290533111953134802205299901475428498488454229976481688169452864087043579887706573525 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) = (267245924076983962795009418395333805690774101893388903277810409829313153061290533111953134802205299901475428498488454229976481688169452864087043579887706573525 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS002G026082E0AtanDown * q11EdgeS002G026082E0AtanH0) - ((q11EdgeS002G026082E0AtanDown * q11EdgeS002G026082E0AtanP6) / (13 : Rat))) = q11EdgeS002G026082E0AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt58 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt59 : (267245924080110903001101927596533336441119116154669258414822860461768198813661494331017487210257284409861058707139679983837002457486862998413793647070611633451 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) = (267245924080110903001101927596533336441119116154669258414822860461768198813661494331017487210257284409861058707139679983837002457486862998413793647070611633451 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS002G026082E0AtanDown * q11EdgeS002G026082E0AtanH0) + ((q11EdgeS002G026082E0AtanDown * q11EdgeS002G026082E0AtanP6) / (13 : Rat))) + (q11EdgeS002G026082E0AtanUp - q11EdgeS002G026082E0AtanDown)) = q11EdgeS002G026082E0AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_79e5427029cf11cb : q11EdgeS002G026082E0AtanShifted.lo = N3.frac (267245924076983962795009418395333805690774101893388903277810409829313153061290533111953134802205299901475428498488454229976481688169452864087043579887706573525) (((1001 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G026082E0AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_4331ff891644758e : q11EdgeS002G026082E0AtanShifted.hi = N3.frac (267245924080110903001101927596533336441119116154669258414822860461768198813661494331017487210257284409861058707139679983837002457486862998413793647070611633451) (((1001 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G026082E0AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G026082E0AtanShifted_exact : atanS q11EdgeS002G026082E0AtanReduced = q11EdgeS002G026082E0AtanShifted := by
  refine q11AtanS082_exact q11EdgeS002G026082E0AtanReduced q11EdgeS002G026082E0AtanRatio q11EdgeS002G026082E0AtanIndex q11EdgeS002G026082E0AtanSeries q11EdgeS002G026082E0AtanShifted
    q11EdgeS002G026082E0AtanIndex_exact q11EdgeS002G026082E0AtanRatio_exact q11EdgeS002G026082E0AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G026082E0AtanSeries.lo = N3.frac (267245924076983962795009418395333805690774101893388903277810409829313153061290533111953134802205299901475428498488454229976481688169452864087043579887706573525) (((1001 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_80b9f848be3b39ab
  have hBridge5 : q11EdgeS002G026082E0AtanSeries.hi = N3.frac (267245924080110903001101927596533336441119116154669258414822860461768198813661494331017487210257284409861058707139679983837002457486862998413793647070611633451) (((1001 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0e87301d5723d702
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt8 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt9 : ((0 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) + (267245924076983962795009418395333805690774101893388903277810409829313153061290533111953134802205299901475428498488454229976481688169452864087043579887706573525 : Int) * 1) * (((1001 * 2 ^ 520 : Nat) : Int) : Int) = (267245924076983962795009418395333805690774101893388903277810409829313153061290533111953134802205299901475428498488454229976481688169452864087043579887706573525 : Int) * 1 * ((1001 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS002G026082E0AtanSeries.lo) = N3.frac (267245924076983962795009418395333805690774101893388903277810409829313153061290533111953134802205299901475428498488454229976481688169452864087043579887706573525) (((1001 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt13 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt14 : ((0 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) + (267245924080110903001101927596533336441119116154669258414822860461768198813661494331017487210257284409861058707139679983837002457486862998413793647070611633451 : Int) * 1) * (((1001 * 2 ^ 520 : Nat) : Int) : Int) = (267245924080110903001101927596533336441119116154669258414822860461768198813661494331017487210257284409861058707139679983837002457486862998413793647070611633451 : Int) * 1 * ((1001 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS002G026082E0AtanSeries.hi) = N3.frac (267245924080110903001101927596533336441119116154669258414822860461768198813661494331017487210257284409861058707139679983837002457486862998413793647070611633451) (((1001 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS002G026082E0AtanShifted.lo = N3.frac (267245924076983962795009418395333805690774101893388903277810409829313153061290533111953134802205299901475428498488454229976481688169452864087043579887706573525) (((1001 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_79e5427029cf11cb
  have hBridge17 : q11EdgeS002G026082E0AtanShifted.hi = N3.frac (267245924080110903001101927596533336441119116154669258414822860461768198813661494331017487210257284409861058707139679983837002457486862998413793647070611633451) (((1001 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_4331ff891644758e
  have hInt18 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt19 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt20 : (267245924076983962795009418395333805690774101893388903277810409829313153061290533111953134802205299901475428498488454229976481688169452864087043579887706573525 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) = (267245924076983962795009418395333805690774101893388903277810409829313153061290533111953134802205299901475428498488454229976481688169452864087043579887706573525 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS002G026082E0AtanSeries.lo) = q11EdgeS002G026082E0AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt23 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt24 : (267245924080110903001101927596533336441119116154669258414822860461768198813661494331017487210257284409861058707139679983837002457486862998413793647070611633451 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) = (267245924080110903001101927596533336441119116154669258414822860461768198813661494331017487210257284409861058707139679983837002457486862998413793647070611633451 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS002G026082E0AtanSeries.hi) = q11EdgeS002G026082E0AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS002G026082E0AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_fba656964e1b0da2 : q11EdgeS002G026082E0AtanPositive.lo = N3.frac (489210619903176518871272974602342987874098903223789472781224491731751957160205862163885813771760713781316945294600513169967524184570591358200437193858472852064118770876031173) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G026082E0AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_d53a2b6e723f8183 : q11EdgeS002G026082E0AtanPositive.hi = N3.frac (489210619903474727129260155821985281953124860427748131158226179017276675210149843909193371280658935634460860061809233928185450666635276319668623366549073815758401923055607611) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G026082E0AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G026082E0AtanPositive_exact : atanP q11EdgeS002G026082E0AtanMagnitude = q11EdgeS002G026082E0AtanPositive := by
  refine q11AtanP082_exact q11EdgeS002G026082E0AtanMagnitude q11EdgeS002G026082E0AtanReduced q11EdgeS002G026082E0AtanShifted q11EdgeS002G026082E0AtanPositive
    q11EdgeS002G026082E0AtanReduced_exact q11EdgeS002G026082E0AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G026082E0AtanMagnitude = N3.frac (12026966687917551602929) (937373016550000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (937373016550000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 937373016549999999999 rfl
  have hInt7 : (1 : Int) * 937373016550000000000 < (12026966687917551602929 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11089593671367551602928 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS002G026082E0AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS002G026082E0AtanShifted.lo = N3.frac (267245924076983962795009418395333805690774101893388903277810409829313153061290533111953134802205299901475428498488454229976481688169452864087043579887706573525) (((1001 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_79e5427029cf11cb
  have hBridge24 : q11EdgeS002G026082E0AtanShifted.hi = N3.frac (267245924080110903001101927596533336441119116154669258414822860461768198813661494331017487210257284409861058707139679983837002457486862998413793647070611633451) (((1001 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_4331ff891644758e
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt32 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt33 : ((157079632679489661923 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) - (267245924080110903001101927596533336441119116154669258414822860461768198813661494331017487210257284409861058707139679983837002457486862998413793647070611633451 : Int) * 100000000000000000000) * (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) = (489210619903176518871272974602342987874098903223789472781224491731751957160205862163885813771760713781316945294600513169967524184570591358200437193858472852064118770876031173 : Int) * 100000000000000000000 * ((1001 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G026082E0AtanShifted.hi) = N3.frac (489210619903176518871272974602342987874098903223789472781224491731751957160205862163885813771760713781316945294600513169967524184570591358200437193858472852064118770876031173) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt42 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt43 : ((314159265358979323847 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) - (267245924076983962795009418395333805690774101893388903277810409829313153061290533111953134802205299901475428498488454229976481688169452864087043579887706573525 : Int) * 200000000000000000000) * (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) = (489210619903474727129260155821985281953124860427748131158226179017276675210149843909193371280658935634460860061809233928185450666635276319668623366549073815758401923055607611 : Int) * 200000000000000000000 * ((1001 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G026082E0AtanShifted.lo) = N3.frac (489210619903474727129260155821985281953124860427748131158226179017276675210149843909193371280658935634460860061809233928185450666635276319668623366549073815758401923055607611) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS002G026082E0AtanPositive.lo = N3.frac (489210619903176518871272974602342987874098903223789472781224491731751957160205862163885813771760713781316945294600513169967524184570591358200437193858472852064118770876031173) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_fba656964e1b0da2
  have hBridge46 : q11EdgeS002G026082E0AtanPositive.hi = N3.frac (489210619903474727129260155821985281953124860427748131158226179017276675210149843909193371280658935634460860061809233928185450666635276319668623366549073815758401923055607611) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d53a2b6e723f8183
  have hInt47 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt48 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt49 : (489210619903176518871272974602342987874098903223789472781224491731751957160205862163885813771760713781316945294600513169967524184570591358200437193858472852064118770876031173 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) = (489210619903176518871272974602342987874098903223789472781224491731751957160205862163885813771760713781316945294600513169967524184570591358200437193858472852064118770876031173 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G026082E0AtanShifted.hi) = q11EdgeS002G026082E0AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt52 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt53 : (489210619903474727129260155821985281953124860427748131158226179017276675210149843909193371280658935634460860061809233928185450666635276319668623366549073815758401923055607611 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) = (489210619903474727129260155821985281953124860427748131158226179017276675210149843909193371280658935634460860061809233928185450666635276319668623366549073815758401923055607611 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G026082E0AtanShifted.lo) = q11EdgeS002G026082E0AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS002G026082E0AtanValue_exact : atanI q11EdgeS002G026082E0AtanArgument = q11EdgeS002G026082E0AtanValue := by
  refine q11AtanI082_exact q11EdgeS002G026082E0AtanArgument q11EdgeS002G026082E0AtanMagnitude q11EdgeS002G026082E0AtanPositive q11EdgeS002G026082E0AtanValue
    q11EdgeS002G026082E0AtanMagnitude_exact q11EdgeS002G026082E0AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G026082E0AtanArgument = N3.frac (12026966687917551602929) (937373016550000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (937373016550000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 937373016549999999999 rfl
  have hInt7 : (0 : Int) * 937373016550000000000 ≤ (12026966687917551602929 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 12026966687917551602929 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS002G026082E0AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G026082E0AtanPositive.lo = N3.frac (489210619903176518871272974602342987874098903223789472781224491731751957160205862163885813771760713781316945294600513169967524184570591358200437193858472852064118770876031173) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_fba656964e1b0da2
  have hBridge10 : q11EdgeS002G026082E0AtanPositive.hi = N3.frac (489210619903474727129260155821985281953124860427748131158226179017276675210149843909193371280658935634460860061809233928185450666635276319668623366549073815758401923055607611) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d53a2b6e723f8183
  have hInt11 : 0 < ((95462799072265625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt12 : (1641586580926 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) ≤ (489210619903176518871272974602342987874098903223789472781224491731751957160205862163885813771760713781316945294600513169967524184570591358200437193858472852064118770876031173 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 291663904005972016298877884736492427700212933087345494742929749861237926210294162845737591750154702687262808664575359725610686746374545249096122686122653688901416527748661248 rfl
  have hInt13 : (489210619903176518871272974602342987874098903223789472781224491731751957160205862163885813771760713781316945294600513169967524184570591358200437193858472852064118770876031173 : Int) * 1099511627776 < ((1641586580926 : Int)+1) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 36002495844431784889442403915950247436672935721565290684347716085185066809813760098077744491668303443540948416593403382411960633868582595542062925573883911098583472251338751 rfl
  have hBridge14 : (rdn q11EdgeS002G026082E0AtanPositive.lo) = N3.frac (1641586580926) 1099511627776 := root129_rdn_cert (1641586580926 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((95462799072265625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt16 : ((1641586580928 : Int)-1) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) < (489210619903474727129260155821985281953124860427748131158226179017276675210149843909193371280658935634460860061809233928185450666635276319668623366549073815758401923055607611 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 291880951311299191261353343368766738444425167384658178921457909292170767588128246265337769570572645439123720394239871856027070674644634977716040281601663167319828135344603135 rfl
  have hInt17 : (489210619903474727129260155821985281953124860427748131158226179017276675210149843909193371280658935634460860061809233928185450666635276319668623366549073815758401923055607611 : Int) * 1099511627776 ≤ (1641586580928 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 35785448539104609926966945283675936692460701424252606505819556654252225431979676678477566671250360691680036686928891251995576705598492866922145330094874432680171864655396864 rfl
  have hBridge18 : (rup q11EdgeS002G026082E0AtanPositive.hi) = N3.frac (1641586580928) 1099511627776 := root129_rup_cert (1641586580928 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS002G026082E0AtanValue.lo = N3.frac (820793290463) (549755813888) := rfl
  have hBridge20 : q11EdgeS002G026082E0AtanValue.hi = N3.frac (25649790327) (17179869184) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1641586580926 : Int) * 549755813888 = (820793290463 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS002G026082E0AtanPositive.lo) = q11EdgeS002G026082E0AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1641586580928 : Int) * 17179869184 = (25649790327 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS002G026082E0AtanPositive.hi) = q11EdgeS002G026082E0AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS002G026082E0 : EV := ⟨⟨((-25151874889 : Rat) / 1099511627776), ((-12575937273 : Rat) / 549755813888)⟩, ⟨((961041035755 : Rat) / 1099511627776), ((480520517949 : Rat) / 549755813888)⟩, ⟨((820793290463 : Rat) / 549755813888), ((25649790327 : Rat) / 17179869184)⟩⟩
theorem q11EdgeS002G026082E0AtU_exact : edge q11EdgeS002G026082E0U q11EdgeS002G026082Y = q11EdgeS002G026082E0 := by
  refine q11Edge082_exact q11EdgeS002G026082E0U q11EdgeS002G026082Y q11EdgeS002G026082E0LogArgument q11EdgeS002G026082E0AtanArgument q11EdgeS002G026082E0LogValue q11EdgeS002G026082E0AtanValue q11EdgeS002G026082E0
    q11EdgeS002G026082E0LogArgument_exact q11EdgeS002G026082E0AtanArgument_exact q11EdgeS002G026082E0LogValue_exact q11EdgeS002G026082E0AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G026082E0U = N3.frac (12026966687917551602929) (5033510732905781605000) := rfl
  have hBridge5 : q11EdgeS002G026082Y = N3.frac (187474603310000000) (1006702146581156321) := rfl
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
  have hInt17 : 0 < (5033510732905781605000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5033510732905781604999 rfl
  have hInt18 : (0 : Int) * 5033510732905781605000 ≤ (12026966687917551602929 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 12026966687917551602929 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS002G026082E0U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1006702146581156321 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1006702146581156320 rfl
  have hInt22 : (0 : Int) * 1006702146581156321 ≤ (187474603310000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 187474603310000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS002G026082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS002G026082E0LogValue.lo = N3.frac (961041035755) (549755813888) := rfl
  have hBridge25 : q11EdgeS002G026082E0LogValue.hi = N3.frac (480520517949) (274877906944) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (961041035755 : Int) * (1099511627776 : Int) = (961041035755 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G026082E0LogValue.lo) = N3.frac (961041035755) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (480520517949 : Int) * (549755813888 : Int) = (480520517949 : Int) * 2 * 274877906944 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G026082E0LogValue.hi) = N3.frac (480520517949) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS002G026082E0AtanValue.lo = N3.frac (820793290463) (549755813888) := rfl
  have hBridge37 : q11EdgeS002G026082E0AtanValue.hi = N3.frac (25649790327) (17179869184) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((961041035755 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-138470592021 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G026082E0LogValue.lo) - (1 : Rat)) = N3.frac (-138470592021) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5033510732905781605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (5534403579365202698955107860480000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (12026966687917551602929 : Int) * (-138470592021 : Int) * (5534403579365202698955107860480000 : Int) = (-1665381197492788918094396147629509 : Int) * 5033510732905781605000 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS002G026082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G026082E0LogValue.lo) - (1 : Rat))) = N3.frac (-1665381197492788918094396147629509) (5534403579365202698955107860480000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1006702146581156321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (4323752796379064608558678016 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (187474603310000000 : Int) * (820793290463 : Int) * (4323752796379064608558678016 : Int) = (1202171066633285400254140625 : Int) * 1006702146581156321 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS002G026082Y * q11EdgeS002G026082E0AtanValue.lo) = N3.frac (1202171066633285400254140625) (4323752796379064608558678016) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (5534403579365202698955107860480000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (4323752796379064608558678016 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (5534403579365202698955107860480000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-1665381197492788918094396147629509 : Int) * 4323752796379064608558678016 + (1202171066633285400254140625 : Int) * 5534403579365202698955107860480000) * (5534403579365202698955107860480000 : Int) = (-126602232202183605769096147629509 : Int) * 5534403579365202698955107860480000 * 4323752796379064608558678016 := rfl
  have hBridge57 : ((q11EdgeS002G026082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G026082E0LogValue.lo) - (1 : Rat))) + (q11EdgeS002G026082Y * q11EdgeS002G026082E0AtanValue.lo)) = N3.frac (-126602232202183605769096147629509) (5534403579365202698955107860480000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((480520517949 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-69235295939 : Int) * 549755813888 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G026082E0LogValue.hi) - (1 : Rat)) = N3.frac (-69235295939) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5033510732905781605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (162776575863682432322209054720000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (12026966687917551602929 : Int) * (-69235295939 : Int) * (162776575863682432322209054720000 : Int) = (-48981799875674490638887831423843 : Int) * 5033510732905781605000 * 549755813888 := rfl
  have hBridge67 : (q11EdgeS002G026082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G026082E0LogValue.hi) - (1 : Rat))) = N3.frac (-48981799875674490638887831423843) (162776575863682432322209054720000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1006702146581156321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (135117274886845769017458688 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (187474603310000000 : Int) * (25649790327 : Int) * (135117274886845769017458688 : Int) = (37567845832335938924765625 : Int) * 1006702146581156321 * 17179869184 := rfl
  have hBridge72 : (q11EdgeS002G026082Y * q11EdgeS002G026082E0AtanValue.hi) = N3.frac (37567845832335938924765625) (135117274886845769017458688) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (162776575863682432322209054720000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (135117274886845769017458688 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (2767201789682601349477553930240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-48981799875674490638887831423843 : Int) * 135117274886845769017458688 + (37567845832335938924765625 : Int) * 162776575863682432322209054720000) * (2767201789682601349477553930240000 : Int) = (-63301115240226311681893134205331 : Int) * 162776575863682432322209054720000 * 135117274886845769017458688 := rfl
  have hBridge77 : ((q11EdgeS002G026082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G026082E0LogValue.hi) - (1 : Rat))) + (q11EdgeS002G026082Y * q11EdgeS002G026082E0AtanValue.hi)) = N3.frac (-63301115240226311681893134205331) (2767201789682601349477553930240000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (5534403579365202698955107860480000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-25151874889 : Int) * 5534403579365202698955107860480000 ≤ (-126602232202183605769096147629509 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4729338803444034257921183125078016 rfl
  have hInt80 : (-126602232202183605769096147629509 : Int) * 1099511627776 < ((-25151874889 : Int)+1) * 5534403579365202698955107860480000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 805064775921168441033924735401983 rfl
  have hBridge81 : (rdn ((q11EdgeS002G026082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G026082E0LogValue.lo) - (1 : Rat))) + (q11EdgeS002G026082Y * q11EdgeS002G026082E0AtanValue.lo))) = N3.frac (-25151874889) 1099511627776 := root129_rdn_cert (-25151874889 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (2767201789682601349477553930240000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-25151874546 : Int)-1) * 2767201789682601349477553930240000 < (-63301115240226311681893134205331 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2513274858689296150441357574406143 rfl
  have hInt84 : (-63301115240226311681893134205331 : Int) * 1099511627776 ≤ (-25151874546 : Int) * 2767201789682601349477553930240000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 253926930993305199036196355833856 rfl
  have hBridge85 : (rup ((q11EdgeS002G026082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G026082E0LogValue.hi) - (1 : Rat))) + (q11EdgeS002G026082Y * q11EdgeS002G026082E0AtanValue.hi))) = N3.frac (-25151874546) 1099511627776 := root129_rup_cert (-25151874546 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS002G026082E0.g.lo = N3.frac (-25151874889) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-25151874889 : Int) * 1099511627776 = (-25151874889 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS002G026082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G026082E0LogValue.lo) - (1 : Rat))) + (q11EdgeS002G026082Y * q11EdgeS002G026082E0AtanValue.lo))) = q11EdgeS002G026082E0.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS002G026082E0.g.hi = N3.frac (-12575937273) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-25151874546 : Int) * 549755813888 = (-12575937273 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS002G026082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G026082E0LogValue.hi) - (1 : Rat))) + (q11EdgeS002G026082Y * q11EdgeS002G026082E0AtanValue.hi))) = q11EdgeS002G026082E0.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS002G026082E0.l.lo = N3.frac (961041035755) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (961041035755 : Int) * 1099511627776 = (961041035755 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G026082E0LogValue.lo) = q11EdgeS002G026082E0.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS002G026082E0.l.hi = N3.frac (480520517949) (549755813888) := rfl
  have hInt102 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (480520517949 : Int) * 549755813888 = (480520517949 : Int) * 549755813888 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G026082E0LogValue.hi) = q11EdgeS002G026082E0.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS002G026082E0.a.lo = N3.frac (820793290463) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (820793290463 : Int) * 549755813888 = (820793290463 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS002G026082E0AtanValue.lo = q11EdgeS002G026082E0.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS002G026082E0.a.hi = N3.frac (25649790327) (17179869184) := rfl
  have hInt112 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (25649790327 : Int) * 17179869184 = (25649790327 : Int) * 17179869184 := rfl
  have hBridge115 : q11EdgeS002G026082E0AtanValue.hi = q11EdgeS002G026082E0.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS002G026082E0_exact : edge (q11EdgeS002G026082X) q11EdgeS002G026082Y = q11EdgeS002G026082E0 := by
  rw [q11EdgeS002G026082E0U_exact]
  exact q11EdgeS002G026082E0AtU_exact

end Li2Lean.P0.Q11Data
end
