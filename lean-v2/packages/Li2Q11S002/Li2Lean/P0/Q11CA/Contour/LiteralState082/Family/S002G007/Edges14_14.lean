/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S002G007.Coordinates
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
def q11EdgeS002G007082E0U : Rat := ((3007151833117309471849 : Rat) / 1255646916662387005000)
def q11EdgeS002G007082E0LogArgument : Rat := ((9079978392007324291762351010619491323478801 : Rat) / 1576649179323759456492209704392870025000000)
def q11EdgeS002G007082E0AtanArgument : Rat := ((3007151833117309471849 : Rat) / 192396061775000000000)
theorem q11EdgeS002G007082E0U_exact : q11EdgeS002G007082X = q11EdgeS002G007082E0U := by
  have hBridge1 : q11EdgeS002G007082X = N3.frac (3007151833117309471849) (1255646916662387005000) := rfl
  have hBridge2 : q11EdgeS002G007082E0U = N3.frac (3007151833117309471849) (1255646916662387005000) := rfl
  have hInt3 : (1255646916662387005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1255646916662387005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (3007151833117309471849 : Int) * 1255646916662387005000 = (3007151833117309471849 : Int) * 1255646916662387005000 := rfl
  have hBridge6 : q11EdgeS002G007082X = q11EdgeS002G007082E0U := by simpa only [hBridge1, hBridge2] using N3.eq hInt3 hInt4 hInt5
  exact hBridge6
theorem q11EdgeS002G007082E0LogArgument_exact : q11EdgeS002G007082E0U ^ 2 + q11EdgeS002G007082Y ^ 2 = q11EdgeS002G007082E0LogArgument := by
  have hBridge1 : q11EdgeS002G007082E0U = N3.frac (3007151833117309471849) (1255646916662387005000) := rfl
  have hInt2 : (1255646916662387005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1255646916662387005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1576649179323759456492209704392870025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (3007151833117309471849 : Int) * (3007151833117309471849 : Int) * (1576649179323759456492209704392870025000000 : Int) = (9042962147420794675611726010619491323478801 : Int) * 1255646916662387005000 * 1255646916662387005000 := rfl
  have hBridge6 : (q11EdgeS002G007082E0U * q11EdgeS002G007082E0U) = N3.frac (9042962147420794675611726010619491323478801) (1576649179323759456492209704392870025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G007082E0U ^ 2) = (q11EdgeS002G007082E0U * q11EdgeS002G007082E0U) := pow_two q11EdgeS002G007082E0U
  have hBridge8 : (q11EdgeS002G007082E0U ^ 2) = N3.frac (9042962147420794675611726010619491323478801) (1576649179323759456492209704392870025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G007082Y = N3.frac (38479212355000000) (251129383332477401) := rfl
  have hInt10 : (251129383332477401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (251129383332477401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (63065967172950378259688388175714801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (38479212355000000 : Int) * (38479212355000000 : Int) * (63065967172950378259688388175714801 : Int) = (1480649783461184646025000000000000 : Int) * 251129383332477401 * 251129383332477401 := rfl
  have hBridge14 : (q11EdgeS002G007082Y * q11EdgeS002G007082Y) = N3.frac (1480649783461184646025000000000000) (63065967172950378259688388175714801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS002G007082Y ^ 2) = (q11EdgeS002G007082Y * q11EdgeS002G007082Y) := pow_two q11EdgeS002G007082Y
  have hBridge16 : (q11EdgeS002G007082Y ^ 2) = N3.frac (1480649783461184646025000000000000) (63065967172950378259688388175714801) := hBridge15.trans hBridge14
  have hInt17 : (1576649179323759456492209704392870025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (63065967172950378259688388175714801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1576649179323759456492209704392870025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((9042962147420794675611726010619491323478801 : Int) * 63065967172950378259688388175714801 + (1480649783461184646025000000000000 : Int) * 1576649179323759456492209704392870025000000) * (1576649179323759456492209704392870025000000 : Int) = (9079978392007324291762351010619491323478801 : Int) * 1576649179323759456492209704392870025000000 * 63065967172950378259688388175714801 := rfl
  have hBridge21 : ((q11EdgeS002G007082E0U ^ 2) + (q11EdgeS002G007082Y ^ 2)) = N3.frac (9079978392007324291762351010619491323478801) (1576649179323759456492209704392870025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS002G007082E0LogArgument = N3.frac (9079978392007324291762351010619491323478801) (1576649179323759456492209704392870025000000) := rfl
  have hInt23 : (1576649179323759456492209704392870025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1576649179323759456492209704392870025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (9079978392007324291762351010619491323478801 : Int) * 1576649179323759456492209704392870025000000 = (9079978392007324291762351010619491323478801 : Int) * 1576649179323759456492209704392870025000000 := rfl
  have hBridge26 : ((q11EdgeS002G007082E0U ^ 2) + (q11EdgeS002G007082Y ^ 2)) = q11EdgeS002G007082E0LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS002G007082E0AtanArgument_exact : q11EdgeS002G007082E0U / q11EdgeS002G007082Y = q11EdgeS002G007082E0AtanArgument := by
  have hBridge1 : q11EdgeS002G007082E0U = N3.frac (3007151833117309471849) (1255646916662387005000) := rfl
  have hBridge2 : q11EdgeS002G007082Y = N3.frac (38479212355000000) (251129383332477401) := rfl
  have hInt3 : (1255646916662387005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (251129383332477401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (192396061775000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (38479212355000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (3007151833117309471849 : Int) * 251129383332477401 * (192396061775000000000 : Int) = (3007151833117309471849 : Int) * 1255646916662387005000 * (38479212355000000 : Int) := rfl
  have hBridge8 : (q11EdgeS002G007082E0U / q11EdgeS002G007082Y) = N3.frac (3007151833117309471849) (192396061775000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS002G007082E0AtanArgument = N3.frac (3007151833117309471849) (192396061775000000000) := rfl
  have hInt10 : (192396061775000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (192396061775000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3007151833117309471849 : Int) * 192396061775000000000 = (3007151833117309471849 : Int) * 192396061775000000000 := rfl
  have hBridge13 : (q11EdgeS002G007082E0U / q11EdgeS002G007082Y) = q11EdgeS002G007082E0AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS002G007082E0LogK : Int := 3
def q11EdgeS002G007082E0LogDown : Rat := ((197878948613 : Rat) / 274877906944)
def q11EdgeS002G007082E0LogUp : Rat := ((791515794453 : Rat) / 1099511627776)
def q11EdgeS002G007082E0LogY : Rat := ((-76998958331 : Rat) / 472756855557)
theorem q11EdgeS002G007082E0LogK_exact : logRed q11EdgeS002G007082E0LogArgument = q11EdgeS002G007082E0LogK := by
  have hBridge1 : q11EdgeS002G007082E0LogArgument = N3.frac (9079978392007324291762351010619491323478801) (1576649179323759456492209704392870025000000) := rfl
  have hInt2 : (1576649179323759456492209704392870025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-82038321816592609553382126972534371038799 : Int) * 9079978392007324291762351010619491323478801 + (472461597151689535436601091416275183804753 : Int) * 1576649179323759456492209704392870025000000 = 1 := rfl
  have hBridge4 : q11EdgeS002G007082E0LogArgument.num = (9079978392007324291762351010619491323478801 : Int) ∧ q11EdgeS002G007082E0LogArgument.den = (1576649179323759456492209704392870025000000 : Nat) := N3.canonical hInt2 (-82038321816592609553382126972534371038799) (472461597151689535436601091416275183804753) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 142 ≤ 9079978392007324291762351010619491323478801 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (9079978392007324291762351010619491323478801 : Nat) < 2 ^ (142 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 9079978392007324291762351010619491323478801 = 142 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 140 ≤ 1576649179323759456492209704392870025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (1576649179323759456492209704392870025000000 : Nat) < 2 ^ (140 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 1576649179323759456492209704392870025000000 = 140 := N3.log2 hInt8 hInt9
  have hBridge11 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt12 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt13 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge14 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := hBridge14
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge11
  have hInt17 : (1576649179323759456492209704392870025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (6306596717295037825968838817571480100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (9079978392007324291762351010619491323478801 : Int) * 1 * (6306596717295037825968838817571480100000000 : Int) = (9079978392007324291762351010619491323478801 : Int) * 1576649179323759456492209704392870025000000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS002G007082E0LogArgument / pow2z (2 : Int)) = N3.frac (9079978392007324291762351010619491323478801) (6306596717295037825968838817571480100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (6306596717295037825968838817571480100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6306596717295037825968838817571480099999999 rfl
  have hInt41 : (4 : Int) * 6306596717295037825968838817571480100000000 < (9079978392007324291762351010619491323478801 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2013548306841821571411697761572553570436402 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS002G007082E0LogArgument / pow2z (2 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (142 : Int) - 140 = 2 := rfl
  have he : (Nat.log2 q11EdgeS002G007082E0LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS002G007082E0LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 9079978392007324291762351010619491323478801 : Int) - (Nat.log2 1576649179323759456492209704392870025000000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS002G007082E0LogArgument (2) he hBridge42
theorem q11EdgeS002G007082E0LogDown_exact : rdn (q11EdgeS002G007082E0LogArgument / pow2z q11EdgeS002G007082E0LogK) = q11EdgeS002G007082E0LogDown := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G007082E0LogK = pow2z (3 : Int) := by simp only [q11EdgeS002G007082E0LogK]
  have hBridge8 : pow2z q11EdgeS002G007082E0LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G007082E0LogArgument = N3.frac (9079978392007324291762351010619491323478801) (1576649179323759456492209704392870025000000) := rfl
  have hInt10 : (1576649179323759456492209704392870025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (12613193434590075651937677635142960200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9079978392007324291762351010619491323478801 : Int) * 1 * (12613193434590075651937677635142960200000000 : Int) = (9079978392007324291762351010619491323478801 : Int) * 1576649179323759456492209704392870025000000 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS002G007082E0LogArgument / pow2z q11EdgeS002G007082E0LogK) = N3.frac (9079978392007324291762351010619491323478801) (12613193434590075651937677635142960200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (12613193434590075651937677635142960200000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (791515794452 : Int) * 12613193434590075651937677635142960200000000 ≤ (9079978392007324291762351010619491323478801 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10565933551696160866862829933268244138776576 rfl
  have hInt18 : (9079978392007324291762351010619491323478801 : Int) * 1099511627776 < ((791515794452 : Int)+1) * 12613193434590075651937677635142960200000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2047259882893914785074847701874716061223423 rfl
  have hBridge19 : (rdn (q11EdgeS002G007082E0LogArgument / pow2z q11EdgeS002G007082E0LogK)) = N3.frac (791515794452) 1099511627776 := root129_rdn_cert (791515794452 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G007082E0LogDown = N3.frac (197878948613) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (791515794452 : Int) * 274877906944 = (197878948613 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS002G007082E0LogArgument / pow2z q11EdgeS002G007082E0LogK)) = q11EdgeS002G007082E0LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G007082E0LogUp_exact : rup (q11EdgeS002G007082E0LogArgument / pow2z q11EdgeS002G007082E0LogK) = q11EdgeS002G007082E0LogUp := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G007082E0LogK = pow2z (3 : Int) := by simp only [q11EdgeS002G007082E0LogK]
  have hBridge8 : pow2z q11EdgeS002G007082E0LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G007082E0LogArgument = N3.frac (9079978392007324291762351010619491323478801) (1576649179323759456492209704392870025000000) := rfl
  have hInt10 : (1576649179323759456492209704392870025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (12613193434590075651937677635142960200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9079978392007324291762351010619491323478801 : Int) * 1 * (12613193434590075651937677635142960200000000 : Int) = (9079978392007324291762351010619491323478801 : Int) * 1576649179323759456492209704392870025000000 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS002G007082E0LogArgument / pow2z q11EdgeS002G007082E0LogK) = N3.frac (9079978392007324291762351010619491323478801) (12613193434590075651937677635142960200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (12613193434590075651937677635142960200000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((791515794453 : Int)-1) * 12613193434590075651937677635142960200000000 < (9079978392007324291762351010619491323478801 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10565933551696160866862829933268244138776575 rfl
  have hInt18 : (9079978392007324291762351010619491323478801 : Int) * 1099511627776 ≤ (791515794453 : Int) * 12613193434590075651937677635142960200000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2047259882893914785074847701874716061223424 rfl
  have hBridge19 : (rup (q11EdgeS002G007082E0LogArgument / pow2z q11EdgeS002G007082E0LogK)) = N3.frac (791515794453) 1099511627776 := root129_rup_cert (791515794453 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G007082E0LogUp = N3.frac (791515794453) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (791515794453 : Int) * 1099511627776 = (791515794453 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS002G007082E0LogArgument / pow2z q11EdgeS002G007082E0LogK)) = q11EdgeS002G007082E0LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G007082E0LogY_exact : logCoordinate q11EdgeS002G007082E0LogDown = q11EdgeS002G007082E0LogY := by
  have hBridge1 : q11EdgeS002G007082E0LogDown = N3.frac (197878948613) (274877906944) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((197878948613 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (-76998958331 : Int) * 274877906944 * 1 := rfl
  have hBridge7 : (q11EdgeS002G007082E0LogDown - (1 : Rat)) = N3.frac (-76998958331) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((197878948613 : Int) * 1 + (1 : Int) * 274877906944) * (274877906944 : Int) = (472756855557 : Int) * 274877906944 * 1 := rfl
  have hBridge13 : (q11EdgeS002G007082E0LogDown + (1 : Rat)) = N3.frac (472756855557) (274877906944) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (472756855557 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (472756855557 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-76998958331 : Int) * 274877906944 * (472756855557 : Int) = (-76998958331 : Int) * 274877906944 * (472756855557 : Int) := rfl
  have hBridge19 : ((q11EdgeS002G007082E0LogDown - (1 : Rat)) / (q11EdgeS002G007082E0LogDown + (1 : Rat))) = N3.frac (-76998958331) (472756855557) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS002G007082E0LogDown = ((q11EdgeS002G007082E0LogDown - (1 : Rat)) / (q11EdgeS002G007082E0LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS002G007082E0LogDown = N3.frac (-76998958331) (472756855557) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS002G007082E0LogY = N3.frac (-76998958331) (472756855557) := rfl
  have hInt23 : (472756855557 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (472756855557 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-76998958331 : Int) * 472756855557 = (-76998958331 : Int) * 472756855557 := rfl
  have hBridge26 : logCoordinate q11EdgeS002G007082E0LogDown = q11EdgeS002G007082E0LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS002G007082E0LogH0 : Rat := ((10315847012728623877222224959636516494662032675344709437877016166559140162738391374745223120370712669114947950401069308 : Rat) / 10223975225748485124975150537889432085121911383703496287816206199266036513794245647401155695126023504697379605922564565)
def q11EdgeS002G007082E0LogH1 : Rat := ((15495745107888443059227093594830357041518891801978586824073158520910216387305628678206636230463 : Rat) / 45745051168842304178690220834190687609582207356308199480909705407305880013097156762842178406685)
def q11EdgeS002G007082E0LogH2 : Rat := ((41727342217103348189690493466979347537429364463599416659330325767160288 : Rat) / 204676719205058830722803904068035732335186003712097968605542726980934565)
def q11EdgeS002G007082E0LogH3 : Rat := ((26716809077480705891010414784491610908867581675 : Rat) / 183156683899744764581787570425162975738210507337)
def q11EdgeS002G007082E0LogH4 : Rat := ((93031446129410942530844 : Rat) / 819496496412521259860913)
def q11EdgeS002G007082E0LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G007082E0LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G007082E0LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G007082E0LogP1 : Rat := ((5928839584059074305561 : Rat) / 223499044476142161780249)
def q11EdgeS002G007082E0LogP2 : Rat := ((35151138813505777218418226026825514395524721 : Rat) / 49951822881748572158669337388680811564966502001)
def q11EdgeS002G007082E0LogP3 : Rat := ((208405463222268374900329559611941786530749051735588295579283273481 : Rat) / 11164184683912299857607485676438312672828327475205343742120512380778249)
def q11EdgeS002G007082E0LogP4 : Rat := ((1235602559886352339395399977310977114411299424782481491961986022514396037502992922127841 : Rat) / 2495184609209580227928557500046764778704484037616810880776893022216684364350754005245937004001)
def q11EdgeS002G007082E0LogP5 : Rat := ((7325689367218928654353130192525174029897290015703018018142264401154055964690919412224192648591944357539223801 : Rat) / 557671375949917370453190029339423568279376984565645252062702156323601991661504308040063037915964918438038887595776249)
def q11EdgeS002G007082E0LogP6 : Rat := ((43432837100888256212124751927859108070733899388254889074060561899589847054413056719641452857693480045663449321384120724863037857361 : Rat) / 124639019656501978683041436260259647313567088462953977970318549501948454260793146831782374806856275901923282548649742277656357679050911506001)
theorem q11EdgeS002G007082E0LogH6_exact : hsum (q11EdgeS002G007082E0LogY ^ 2) 6 0 = q11EdgeS002G007082E0LogH6 := by
  have hBridge1 : q11EdgeS002G007082E0LogY = N3.frac (-76998958331) (472756855557) := rfl
  have hInt2 : (472756855557 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (472756855557 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (223499044476142161780249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-76998958331 : Int) * (-76998958331 : Int) * (223499044476142161780249 : Int) = (5928839584059074305561 : Int) * 472756855557 * 472756855557 := rfl
  have hBridge6 : (q11EdgeS002G007082E0LogY * q11EdgeS002G007082E0LogY) = N3.frac (5928839584059074305561) (223499044476142161780249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G007082E0LogY ^ 2) = (q11EdgeS002G007082E0LogY * q11EdgeS002G007082E0LogY) := pow_two q11EdgeS002G007082E0LogY
  have hBridge8 : (q11EdgeS002G007082E0LogY ^ 2) = N3.frac (5928839584059074305561) (223499044476142161780249) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G007082E0LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS002G007082E0LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS002G007082E0LogH5_exact : hsum (q11EdgeS002G007082E0LogY ^ 2) 5 1 = q11EdgeS002G007082E0LogH5 := by
  have hBridge1 : q11EdgeS002G007082E0LogY = N3.frac (-76998958331) (472756855557) := rfl
  have hInt2 : (472756855557 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (472756855557 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (223499044476142161780249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-76998958331 : Int) * (-76998958331 : Int) * (223499044476142161780249 : Int) = (5928839584059074305561 : Int) * 472756855557 * 472756855557 := rfl
  have hBridge6 : (q11EdgeS002G007082E0LogY * q11EdgeS002G007082E0LogY) = N3.frac (5928839584059074305561) (223499044476142161780249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G007082E0LogY ^ 2) = (q11EdgeS002G007082E0LogY * q11EdgeS002G007082E0LogY) := pow_two q11EdgeS002G007082E0LogY
  have hBridge8 : (q11EdgeS002G007082E0LogY ^ 2) = N3.frac (5928839584059074305561) (223499044476142161780249) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G007082E0LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G007082E0LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (223499044476142161780249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (5928839584059074305561 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 223499044476142161780249 * 1 := rfl
  have hBridge23 : ((q11EdgeS002G007082E0LogY ^ 2) * q11EdgeS002G007082E0LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G007082E0LogY ^ 2) * q11EdgeS002G007082E0LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G007082E0LogY ^ 2) * q11EdgeS002G007082E0LogH6)) = q11EdgeS002G007082E0LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G007082E0LogY ^ 2) 5 0 q11EdgeS002G007082E0LogH6 q11EdgeS002G007082E0LogH5 q11EdgeS002G007082E0LogH6_exact hBridge32
theorem q11EdgeS002G007082E0LogH4_exact : hsum (q11EdgeS002G007082E0LogY ^ 2) 4 2 = q11EdgeS002G007082E0LogH4 := by
  have hBridge1 : q11EdgeS002G007082E0LogY = N3.frac (-76998958331) (472756855557) := rfl
  have hInt2 : (472756855557 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (472756855557 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (223499044476142161780249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-76998958331 : Int) * (-76998958331 : Int) * (223499044476142161780249 : Int) = (5928839584059074305561 : Int) * 472756855557 * 472756855557 := rfl
  have hBridge6 : (q11EdgeS002G007082E0LogY * q11EdgeS002G007082E0LogY) = N3.frac (5928839584059074305561) (223499044476142161780249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G007082E0LogY ^ 2) = (q11EdgeS002G007082E0LogY * q11EdgeS002G007082E0LogY) := pow_two q11EdgeS002G007082E0LogY
  have hBridge8 : (q11EdgeS002G007082E0LogY ^ 2) = N3.frac (5928839584059074305561) (223499044476142161780249) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G007082E0LogH4 = N3.frac (93031446129410942530844) (819496496412521259860913) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G007082E0LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (223499044476142161780249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2458489489237563779582739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (5928839584059074305561 : Int) * (1 : Int) * (2458489489237563779582739 : Int) = (5928839584059074305561 : Int) * 223499044476142161780249 * 11 := rfl
  have hBridge23 : ((q11EdgeS002G007082E0LogY ^ 2) * q11EdgeS002G007082E0LogH5) = N3.frac (5928839584059074305561) (2458489489237563779582739) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2458489489237563779582739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (819496496412521259860913 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2458489489237563779582739 + (5928839584059074305561 : Int) * 9) * (819496496412521259860913 : Int) = (93031446129410942530844 : Int) * 9 * 2458489489237563779582739 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G007082E0LogY ^ 2) * q11EdgeS002G007082E0LogH5)) = N3.frac (93031446129410942530844) (819496496412521259860913) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (819496496412521259860913 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (819496496412521259860913 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (93031446129410942530844 : Int) * 819496496412521259860913 = (93031446129410942530844 : Int) * 819496496412521259860913 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G007082E0LogY ^ 2) * q11EdgeS002G007082E0LogH5)) = q11EdgeS002G007082E0LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G007082E0LogY ^ 2) 4 1 q11EdgeS002G007082E0LogH5 q11EdgeS002G007082E0LogH4 q11EdgeS002G007082E0LogH5_exact hBridge32
theorem q11EdgeS002G007082E0LogH3_exact : hsum (q11EdgeS002G007082E0LogY ^ 2) 3 3 = q11EdgeS002G007082E0LogH3 := by
  have hBridge1 : q11EdgeS002G007082E0LogY = N3.frac (-76998958331) (472756855557) := rfl
  have hInt2 : (472756855557 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (472756855557 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (223499044476142161780249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-76998958331 : Int) * (-76998958331 : Int) * (223499044476142161780249 : Int) = (5928839584059074305561 : Int) * 472756855557 * 472756855557 := rfl
  have hBridge6 : (q11EdgeS002G007082E0LogY * q11EdgeS002G007082E0LogY) = N3.frac (5928839584059074305561) (223499044476142161780249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G007082E0LogY ^ 2) = (q11EdgeS002G007082E0LogY * q11EdgeS002G007082E0LogY) := pow_two q11EdgeS002G007082E0LogY
  have hBridge8 : (q11EdgeS002G007082E0LogY ^ 2) = N3.frac (5928839584059074305561) (223499044476142161780249) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G007082E0LogH3 = N3.frac (26716809077480705891010414784491610908867581675) (183156683899744764581787570425162975738210507337) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G007082E0LogH4 = N3.frac (93031446129410942530844) (819496496412521259860913) := rfl
  have hInt19 : (223499044476142161780249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (819496496412521259860913 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (183156683899744764581787570425162975738210507337 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (5928839584059074305561 : Int) * (93031446129410942530844 : Int) * (183156683899744764581787570425162975738210507337 : Int) = (551568520374310950755047580896900089123223484 : Int) * 223499044476142161780249 * 819496496412521259860913 := rfl
  have hBridge23 : ((q11EdgeS002G007082E0LogY ^ 2) * q11EdgeS002G007082E0LogH4) = N3.frac (551568520374310950755047580896900089123223484) (183156683899744764581787570425162975738210507337) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (183156683899744764581787570425162975738210507337 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (183156683899744764581787570425162975738210507337 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 183156683899744764581787570425162975738210507337 + (551568520374310950755047580896900089123223484 : Int) * 7) * (183156683899744764581787570425162975738210507337 : Int) = (26716809077480705891010414784491610908867581675 : Int) * 7 * 183156683899744764581787570425162975738210507337 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G007082E0LogY ^ 2) * q11EdgeS002G007082E0LogH4)) = N3.frac (26716809077480705891010414784491610908867581675) (183156683899744764581787570425162975738210507337) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (183156683899744764581787570425162975738210507337 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (183156683899744764581787570425162975738210507337 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (26716809077480705891010414784491610908867581675 : Int) * 183156683899744764581787570425162975738210507337 = (26716809077480705891010414784491610908867581675 : Int) * 183156683899744764581787570425162975738210507337 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G007082E0LogY ^ 2) * q11EdgeS002G007082E0LogH4)) = q11EdgeS002G007082E0LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G007082E0LogY ^ 2) 3 2 q11EdgeS002G007082E0LogH4 q11EdgeS002G007082E0LogH3 q11EdgeS002G007082E0LogH4_exact hBridge32
theorem q11EdgeS002G007082E0LogH2_exact : hsum (q11EdgeS002G007082E0LogY ^ 2) 2 4 = q11EdgeS002G007082E0LogH2 := by
  have hBridge1 : q11EdgeS002G007082E0LogY = N3.frac (-76998958331) (472756855557) := rfl
  have hInt2 : (472756855557 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (472756855557 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (223499044476142161780249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-76998958331 : Int) * (-76998958331 : Int) * (223499044476142161780249 : Int) = (5928839584059074305561 : Int) * 472756855557 * 472756855557 := rfl
  have hBridge6 : (q11EdgeS002G007082E0LogY * q11EdgeS002G007082E0LogY) = N3.frac (5928839584059074305561) (223499044476142161780249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G007082E0LogY ^ 2) = (q11EdgeS002G007082E0LogY * q11EdgeS002G007082E0LogY) := pow_two q11EdgeS002G007082E0LogY
  have hBridge8 : (q11EdgeS002G007082E0LogY ^ 2) = N3.frac (5928839584059074305561) (223499044476142161780249) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G007082E0LogH2 = N3.frac (41727342217103348189690493466979347537429364463599416659330325767160288) (204676719205058830722803904068035732335186003712097968605542726980934565) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G007082E0LogH3 = N3.frac (26716809077480705891010414784491610908867581675) (183156683899744764581787570425162975738210507337) := rfl
  have hInt19 : (223499044476142161780249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (183156683899744764581787570425162975738210507337 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (40935343841011766144560780813607146467037200742419593721108545396186913 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (5928839584059074305561 : Int) * (26716809077480705891010414784491610908867581675 : Int) * (40935343841011766144560780813607146467037200742419593721108545396186913 : Int) = (158399675218316409025942530674440214078432744235964587644356074194675 : Int) * 223499044476142161780249 * 183156683899744764581787570425162975738210507337 := rfl
  have hBridge23 : ((q11EdgeS002G007082E0LogY ^ 2) * q11EdgeS002G007082E0LogH3) = N3.frac (158399675218316409025942530674440214078432744235964587644356074194675) (40935343841011766144560780813607146467037200742419593721108545396186913) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (40935343841011766144560780813607146467037200742419593721108545396186913 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (204676719205058830722803904068035732335186003712097968605542726980934565 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 40935343841011766144560780813607146467037200742419593721108545396186913 + (158399675218316409025942530674440214078432744235964587644356074194675 : Int) * 5) * (204676719205058830722803904068035732335186003712097968605542726980934565 : Int) = (41727342217103348189690493466979347537429364463599416659330325767160288 : Int) * 5 * 40935343841011766144560780813607146467037200742419593721108545396186913 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G007082E0LogY ^ 2) * q11EdgeS002G007082E0LogH3)) = N3.frac (41727342217103348189690493466979347537429364463599416659330325767160288) (204676719205058830722803904068035732335186003712097968605542726980934565) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (204676719205058830722803904068035732335186003712097968605542726980934565 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (204676719205058830722803904068035732335186003712097968605542726980934565 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (41727342217103348189690493466979347537429364463599416659330325767160288 : Int) * 204676719205058830722803904068035732335186003712097968605542726980934565 = (41727342217103348189690493466979347537429364463599416659330325767160288 : Int) * 204676719205058830722803904068035732335186003712097968605542726980934565 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G007082E0LogY ^ 2) * q11EdgeS002G007082E0LogH3)) = q11EdgeS002G007082E0LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G007082E0LogY ^ 2) 2 3 q11EdgeS002G007082E0LogH3 q11EdgeS002G007082E0LogH2 q11EdgeS002G007082E0LogH3_exact hBridge32
theorem q11EdgeS002G007082E0LogH1_exact : hsum (q11EdgeS002G007082E0LogY ^ 2) 1 5 = q11EdgeS002G007082E0LogH1 := by
  have hBridge1 : q11EdgeS002G007082E0LogY = N3.frac (-76998958331) (472756855557) := rfl
  have hInt2 : (472756855557 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (472756855557 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (223499044476142161780249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-76998958331 : Int) * (-76998958331 : Int) * (223499044476142161780249 : Int) = (5928839584059074305561 : Int) * 472756855557 * 472756855557 := rfl
  have hBridge6 : (q11EdgeS002G007082E0LogY * q11EdgeS002G007082E0LogY) = N3.frac (5928839584059074305561) (223499044476142161780249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G007082E0LogY ^ 2) = (q11EdgeS002G007082E0LogY * q11EdgeS002G007082E0LogY) := pow_two q11EdgeS002G007082E0LogY
  have hBridge8 : (q11EdgeS002G007082E0LogY ^ 2) = N3.frac (5928839584059074305561) (223499044476142161780249) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G007082E0LogH1 = N3.frac (15495745107888443059227093594830357041518891801978586824073158520910216387305628678206636230463) (45745051168842304178690220834190687609582207356308199480909705407305880013097156762842178406685) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G007082E0LogH2 = N3.frac (41727342217103348189690493466979347537429364463599416659330325767160288) (204676719205058830722803904068035732335186003712097968605542726980934565) := rfl
  have hInt19 : (223499044476142161780249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (204676719205058830722803904068035732335186003712097968605542726980934565 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (45745051168842304178690220834190687609582207356308199480909705407305880013097156762842178406685 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (5928839584059074305561 : Int) * (41727342217103348189690493466979347537429364463599416659330325767160288 : Int) * (45745051168842304178690220834190687609582207356308199480909705407305880013097156762842178406685 : Int) = (247394718274341666330353316766794504991489349875853663769923385141589716273243090592576761568 : Int) * 223499044476142161780249 * 204676719205058830722803904068035732335186003712097968605542726980934565 := rfl
  have hBridge23 : ((q11EdgeS002G007082E0LogY ^ 2) * q11EdgeS002G007082E0LogH2) = N3.frac (247394718274341666330353316766794504991489349875853663769923385141589716273243090592576761568) (45745051168842304178690220834190687609582207356308199480909705407305880013097156762842178406685) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (45745051168842304178690220834190687609582207356308199480909705407305880013097156762842178406685 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (45745051168842304178690220834190687609582207356308199480909705407305880013097156762842178406685 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 45745051168842304178690220834190687609582207356308199480909705407305880013097156762842178406685 + (247394718274341666330353316766794504991489349875853663769923385141589716273243090592576761568 : Int) * 3) * (45745051168842304178690220834190687609582207356308199480909705407305880013097156762842178406685 : Int) = (15495745107888443059227093594830357041518891801978586824073158520910216387305628678206636230463 : Int) * 3 * 45745051168842304178690220834190687609582207356308199480909705407305880013097156762842178406685 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G007082E0LogY ^ 2) * q11EdgeS002G007082E0LogH2)) = N3.frac (15495745107888443059227093594830357041518891801978586824073158520910216387305628678206636230463) (45745051168842304178690220834190687609582207356308199480909705407305880013097156762842178406685) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (45745051168842304178690220834190687609582207356308199480909705407305880013097156762842178406685 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (45745051168842304178690220834190687609582207356308199480909705407305880013097156762842178406685 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (15495745107888443059227093594830357041518891801978586824073158520910216387305628678206636230463 : Int) * 45745051168842304178690220834190687609582207356308199480909705407305880013097156762842178406685 = (15495745107888443059227093594830357041518891801978586824073158520910216387305628678206636230463 : Int) * 45745051168842304178690220834190687609582207356308199480909705407305880013097156762842178406685 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G007082E0LogY ^ 2) * q11EdgeS002G007082E0LogH2)) = q11EdgeS002G007082E0LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G007082E0LogY ^ 2) 1 4 q11EdgeS002G007082E0LogH2 q11EdgeS002G007082E0LogH1 q11EdgeS002G007082E0LogH2_exact hBridge32
theorem q11EdgeS002G007082E0LogH0_exact : hsum (q11EdgeS002G007082E0LogY ^ 2) 0 6 = q11EdgeS002G007082E0LogH0 := by
  have hBridge1 : q11EdgeS002G007082E0LogY = N3.frac (-76998958331) (472756855557) := rfl
  have hInt2 : (472756855557 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (472756855557 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (223499044476142161780249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-76998958331 : Int) * (-76998958331 : Int) * (223499044476142161780249 : Int) = (5928839584059074305561 : Int) * 472756855557 * 472756855557 := rfl
  have hBridge6 : (q11EdgeS002G007082E0LogY * q11EdgeS002G007082E0LogY) = N3.frac (5928839584059074305561) (223499044476142161780249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G007082E0LogY ^ 2) = (q11EdgeS002G007082E0LogY * q11EdgeS002G007082E0LogY) := pow_two q11EdgeS002G007082E0LogY
  have hBridge8 : (q11EdgeS002G007082E0LogY ^ 2) = N3.frac (5928839584059074305561) (223499044476142161780249) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G007082E0LogH0 = N3.frac (10315847012728623877222224959636516494662032675344709437877016166559140162738391374745223120370712669114947950401069308) (10223975225748485124975150537889432085121911383703496287816206199266036513794245647401155695126023504697379605922564565) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G007082E0LogH1 = N3.frac (15495745107888443059227093594830357041518891801978586824073158520910216387305628678206636230463) (45745051168842304178690220834190687609582207356308199480909705407305880013097156762842178406685) := rfl
  have hInt19 : (223499044476142161780249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (45745051168842304178690220834190687609582207356308199480909705407305880013097156762842178406685 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (10223975225748485124975150537889432085121911383703496287816206199266036513794245647401155695126023504697379605922564565 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (5928839584059074305561 : Int) * (15495745107888443059227093594830357041518891801978586824073158520910216387305628678206636230463 : Int) * (10223975225748485124975150537889432085121911383703496287816206199266036513794245647401155695126023504697379605922564565 : Int) = (91871786980138752247074421747084409540121291641213150060809967293103648944145727344067425244689164417568344478504743 : Int) * 223499044476142161780249 * 45745051168842304178690220834190687609582207356308199480909705407305880013097156762842178406685 := rfl
  have hBridge23 : ((q11EdgeS002G007082E0LogY ^ 2) * q11EdgeS002G007082E0LogH1) = N3.frac (91871786980138752247074421747084409540121291641213150060809967293103648944145727344067425244689164417568344478504743) (10223975225748485124975150537889432085121911383703496287816206199266036513794245647401155695126023504697379605922564565) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (10223975225748485124975150537889432085121911383703496287816206199266036513794245647401155695126023504697379605922564565 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (10223975225748485124975150537889432085121911383703496287816206199266036513794245647401155695126023504697379605922564565 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 10223975225748485124975150537889432085121911383703496287816206199266036513794245647401155695126023504697379605922564565 + (91871786980138752247074421747084409540121291641213150060809967293103648944145727344067425244689164417568344478504743 : Int) * 1) * (10223975225748485124975150537889432085121911383703496287816206199266036513794245647401155695126023504697379605922564565 : Int) = (10315847012728623877222224959636516494662032675344709437877016166559140162738391374745223120370712669114947950401069308 : Int) * 1 * 10223975225748485124975150537889432085121911383703496287816206199266036513794245647401155695126023504697379605922564565 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G007082E0LogY ^ 2) * q11EdgeS002G007082E0LogH1)) = N3.frac (10315847012728623877222224959636516494662032675344709437877016166559140162738391374745223120370712669114947950401069308) (10223975225748485124975150537889432085121911383703496287816206199266036513794245647401155695126023504697379605922564565) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (10223975225748485124975150537889432085121911383703496287816206199266036513794245647401155695126023504697379605922564565 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (10223975225748485124975150537889432085121911383703496287816206199266036513794245647401155695126023504697379605922564565 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (10315847012728623877222224959636516494662032675344709437877016166559140162738391374745223120370712669114947950401069308 : Int) * 10223975225748485124975150537889432085121911383703496287816206199266036513794245647401155695126023504697379605922564565 = (10315847012728623877222224959636516494662032675344709437877016166559140162738391374745223120370712669114947950401069308 : Int) * 10223975225748485124975150537889432085121911383703496287816206199266036513794245647401155695126023504697379605922564565 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G007082E0LogY ^ 2) * q11EdgeS002G007082E0LogH1)) = q11EdgeS002G007082E0LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G007082E0LogY ^ 2) 0 5 q11EdgeS002G007082E0LogH1 q11EdgeS002G007082E0LogH0 q11EdgeS002G007082E0LogH1_exact hBridge32
theorem q11EdgeS002G007082E0LogP0_exact : (q11EdgeS002G007082E0LogY ^ 2) ^ (0 : Nat) = q11EdgeS002G007082E0LogP0 := by
  have hBridge1 : q11EdgeS002G007082E0LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G007082E0LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS002G007082E0LogP1_exact : (q11EdgeS002G007082E0LogY ^ 2) ^ (1 : Nat) = q11EdgeS002G007082E0LogP1 := by
  have hBridge1 : q11EdgeS002G007082E0LogP1 = N3.frac (5928839584059074305561) (223499044476142161780249) := rfl
  have hBridge2 : q11EdgeS002G007082E0LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G007082E0LogY = N3.frac (-76998958331) (472756855557) := rfl
  have hInt4 : (472756855557 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (472756855557 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (223499044476142161780249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-76998958331 : Int) * (-76998958331 : Int) * (223499044476142161780249 : Int) = (5928839584059074305561 : Int) * 472756855557 * 472756855557 := rfl
  have hBridge8 : (q11EdgeS002G007082E0LogY * q11EdgeS002G007082E0LogY) = N3.frac (5928839584059074305561) (223499044476142161780249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G007082E0LogY ^ 2) = (q11EdgeS002G007082E0LogY * q11EdgeS002G007082E0LogY) := pow_two q11EdgeS002G007082E0LogY
  have hBridge10 : (q11EdgeS002G007082E0LogY ^ 2) = N3.frac (5928839584059074305561) (223499044476142161780249) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (223499044476142161780249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (223499044476142161780249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (5928839584059074305561 : Int) * (223499044476142161780249 : Int) = (5928839584059074305561 : Int) * 1 * 223499044476142161780249 := rfl
  have hBridge15 : (q11EdgeS002G007082E0LogP0 * (q11EdgeS002G007082E0LogY ^ 2)) = N3.frac (5928839584059074305561) (223499044476142161780249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (223499044476142161780249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (223499044476142161780249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (5928839584059074305561 : Int) * 223499044476142161780249 = (5928839584059074305561 : Int) * 223499044476142161780249 := rfl
  have hBridge19 : (q11EdgeS002G007082E0LogP0 * (q11EdgeS002G007082E0LogY ^ 2)) = q11EdgeS002G007082E0LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G007082E0LogY ^ 2) 0 q11EdgeS002G007082E0LogP0 q11EdgeS002G007082E0LogP1 q11EdgeS002G007082E0LogP0_exact hBridge19
theorem q11EdgeS002G007082E0LogP2_exact : (q11EdgeS002G007082E0LogY ^ 2) ^ (2 : Nat) = q11EdgeS002G007082E0LogP2 := by
  have hBridge1 : q11EdgeS002G007082E0LogP2 = N3.frac (35151138813505777218418226026825514395524721) (49951822881748572158669337388680811564966502001) := rfl
  have hBridge2 : q11EdgeS002G007082E0LogP1 = N3.frac (5928839584059074305561) (223499044476142161780249) := rfl
  have hBridge3 : q11EdgeS002G007082E0LogY = N3.frac (-76998958331) (472756855557) := rfl
  have hInt4 : (472756855557 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (472756855557 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (223499044476142161780249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-76998958331 : Int) * (-76998958331 : Int) * (223499044476142161780249 : Int) = (5928839584059074305561 : Int) * 472756855557 * 472756855557 := rfl
  have hBridge8 : (q11EdgeS002G007082E0LogY * q11EdgeS002G007082E0LogY) = N3.frac (5928839584059074305561) (223499044476142161780249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G007082E0LogY ^ 2) = (q11EdgeS002G007082E0LogY * q11EdgeS002G007082E0LogY) := pow_two q11EdgeS002G007082E0LogY
  have hBridge10 : (q11EdgeS002G007082E0LogY ^ 2) = N3.frac (5928839584059074305561) (223499044476142161780249) := hBridge9.trans hBridge8
  have hInt11 : (223499044476142161780249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (223499044476142161780249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (49951822881748572158669337388680811564966502001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5928839584059074305561 : Int) * (5928839584059074305561 : Int) * (49951822881748572158669337388680811564966502001 : Int) = (35151138813505777218418226026825514395524721 : Int) * 223499044476142161780249 * 223499044476142161780249 := rfl
  have hBridge15 : (q11EdgeS002G007082E0LogP1 * (q11EdgeS002G007082E0LogY ^ 2)) = N3.frac (35151138813505777218418226026825514395524721) (49951822881748572158669337388680811564966502001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (49951822881748572158669337388680811564966502001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (49951822881748572158669337388680811564966502001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (35151138813505777218418226026825514395524721 : Int) * 49951822881748572158669337388680811564966502001 = (35151138813505777218418226026825514395524721 : Int) * 49951822881748572158669337388680811564966502001 := rfl
  have hBridge19 : (q11EdgeS002G007082E0LogP1 * (q11EdgeS002G007082E0LogY ^ 2)) = q11EdgeS002G007082E0LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G007082E0LogY ^ 2) 1 q11EdgeS002G007082E0LogP1 q11EdgeS002G007082E0LogP2 q11EdgeS002G007082E0LogP1_exact hBridge19
theorem q11EdgeS002G007082E0LogP3_exact : (q11EdgeS002G007082E0LogY ^ 2) ^ (3 : Nat) = q11EdgeS002G007082E0LogP3 := by
  have hBridge1 : q11EdgeS002G007082E0LogP3 = N3.frac (208405463222268374900329559611941786530749051735588295579283273481) (11164184683912299857607485676438312672828327475205343742120512380778249) := rfl
  have hBridge2 : q11EdgeS002G007082E0LogP2 = N3.frac (35151138813505777218418226026825514395524721) (49951822881748572158669337388680811564966502001) := rfl
  have hBridge3 : q11EdgeS002G007082E0LogY = N3.frac (-76998958331) (472756855557) := rfl
  have hInt4 : (472756855557 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (472756855557 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (223499044476142161780249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-76998958331 : Int) * (-76998958331 : Int) * (223499044476142161780249 : Int) = (5928839584059074305561 : Int) * 472756855557 * 472756855557 := rfl
  have hBridge8 : (q11EdgeS002G007082E0LogY * q11EdgeS002G007082E0LogY) = N3.frac (5928839584059074305561) (223499044476142161780249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G007082E0LogY ^ 2) = (q11EdgeS002G007082E0LogY * q11EdgeS002G007082E0LogY) := pow_two q11EdgeS002G007082E0LogY
  have hBridge10 : (q11EdgeS002G007082E0LogY ^ 2) = N3.frac (5928839584059074305561) (223499044476142161780249) := hBridge9.trans hBridge8
  have hInt11 : (49951822881748572158669337388680811564966502001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (223499044476142161780249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (11164184683912299857607485676438312672828327475205343742120512380778249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (35151138813505777218418226026825514395524721 : Int) * (5928839584059074305561 : Int) * (11164184683912299857607485676438312672828327475205343742120512380778249 : Int) = (208405463222268374900329559611941786530749051735588295579283273481 : Int) * 49951822881748572158669337388680811564966502001 * 223499044476142161780249 := rfl
  have hBridge15 : (q11EdgeS002G007082E0LogP2 * (q11EdgeS002G007082E0LogY ^ 2)) = N3.frac (208405463222268374900329559611941786530749051735588295579283273481) (11164184683912299857607485676438312672828327475205343742120512380778249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (11164184683912299857607485676438312672828327475205343742120512380778249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (11164184683912299857607485676438312672828327475205343742120512380778249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (208405463222268374900329559611941786530749051735588295579283273481 : Int) * 11164184683912299857607485676438312672828327475205343742120512380778249 = (208405463222268374900329559611941786530749051735588295579283273481 : Int) * 11164184683912299857607485676438312672828327475205343742120512380778249 := rfl
  have hBridge19 : (q11EdgeS002G007082E0LogP2 * (q11EdgeS002G007082E0LogY ^ 2)) = q11EdgeS002G007082E0LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G007082E0LogY ^ 2) 2 q11EdgeS002G007082E0LogP2 q11EdgeS002G007082E0LogP3 q11EdgeS002G007082E0LogP2_exact hBridge19
theorem q11EdgeS002G007082E0LogP4_exact : (q11EdgeS002G007082E0LogY ^ 2) ^ (4 : Nat) = q11EdgeS002G007082E0LogP4 := by
  have hBridge1 : q11EdgeS002G007082E0LogP4 = N3.frac (1235602559886352339395399977310977114411299424782481491961986022514396037502992922127841) (2495184609209580227928557500046764778704484037616810880776893022216684364350754005245937004001) := rfl
  have hBridge2 : q11EdgeS002G007082E0LogP3 = N3.frac (208405463222268374900329559611941786530749051735588295579283273481) (11164184683912299857607485676438312672828327475205343742120512380778249) := rfl
  have hBridge3 : q11EdgeS002G007082E0LogY = N3.frac (-76998958331) (472756855557) := rfl
  have hInt4 : (472756855557 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (472756855557 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (223499044476142161780249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-76998958331 : Int) * (-76998958331 : Int) * (223499044476142161780249 : Int) = (5928839584059074305561 : Int) * 472756855557 * 472756855557 := rfl
  have hBridge8 : (q11EdgeS002G007082E0LogY * q11EdgeS002G007082E0LogY) = N3.frac (5928839584059074305561) (223499044476142161780249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G007082E0LogY ^ 2) = (q11EdgeS002G007082E0LogY * q11EdgeS002G007082E0LogY) := pow_two q11EdgeS002G007082E0LogY
  have hBridge10 : (q11EdgeS002G007082E0LogY ^ 2) = N3.frac (5928839584059074305561) (223499044476142161780249) := hBridge9.trans hBridge8
  have hInt11 : (11164184683912299857607485676438312672828327475205343742120512380778249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (223499044476142161780249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2495184609209580227928557500046764778704484037616810880776893022216684364350754005245937004001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (208405463222268374900329559611941786530749051735588295579283273481 : Int) * (5928839584059074305561 : Int) * (2495184609209580227928557500046764778704484037616810880776893022216684364350754005245937004001 : Int) = (1235602559886352339395399977310977114411299424782481491961986022514396037502992922127841 : Int) * 11164184683912299857607485676438312672828327475205343742120512380778249 * 223499044476142161780249 := rfl
  have hBridge15 : (q11EdgeS002G007082E0LogP3 * (q11EdgeS002G007082E0LogY ^ 2)) = N3.frac (1235602559886352339395399977310977114411299424782481491961986022514396037502992922127841) (2495184609209580227928557500046764778704484037616810880776893022216684364350754005245937004001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2495184609209580227928557500046764778704484037616810880776893022216684364350754005245937004001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2495184609209580227928557500046764778704484037616810880776893022216684364350754005245937004001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1235602559886352339395399977310977114411299424782481491961986022514396037502992922127841 : Int) * 2495184609209580227928557500046764778704484037616810880776893022216684364350754005245937004001 = (1235602559886352339395399977310977114411299424782481491961986022514396037502992922127841 : Int) * 2495184609209580227928557500046764778704484037616810880776893022216684364350754005245937004001 := rfl
  have hBridge19 : (q11EdgeS002G007082E0LogP3 * (q11EdgeS002G007082E0LogY ^ 2)) = q11EdgeS002G007082E0LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G007082E0LogY ^ 2) 3 q11EdgeS002G007082E0LogP3 q11EdgeS002G007082E0LogP4 q11EdgeS002G007082E0LogP3_exact hBridge19
theorem q11EdgeS002G007082E0LogP5_exact : (q11EdgeS002G007082E0LogY ^ 2) ^ (5 : Nat) = q11EdgeS002G007082E0LogP5 := by
  have hBridge1 : q11EdgeS002G007082E0LogP5 = N3.frac (7325689367218928654353130192525174029897290015703018018142264401154055964690919412224192648591944357539223801) (557671375949917370453190029339423568279376984565645252062702156323601991661504308040063037915964918438038887595776249) := rfl
  have hBridge2 : q11EdgeS002G007082E0LogP4 = N3.frac (1235602559886352339395399977310977114411299424782481491961986022514396037502992922127841) (2495184609209580227928557500046764778704484037616810880776893022216684364350754005245937004001) := rfl
  have hBridge3 : q11EdgeS002G007082E0LogY = N3.frac (-76998958331) (472756855557) := rfl
  have hInt4 : (472756855557 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (472756855557 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (223499044476142161780249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-76998958331 : Int) * (-76998958331 : Int) * (223499044476142161780249 : Int) = (5928839584059074305561 : Int) * 472756855557 * 472756855557 := rfl
  have hBridge8 : (q11EdgeS002G007082E0LogY * q11EdgeS002G007082E0LogY) = N3.frac (5928839584059074305561) (223499044476142161780249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G007082E0LogY ^ 2) = (q11EdgeS002G007082E0LogY * q11EdgeS002G007082E0LogY) := pow_two q11EdgeS002G007082E0LogY
  have hBridge10 : (q11EdgeS002G007082E0LogY ^ 2) = N3.frac (5928839584059074305561) (223499044476142161780249) := hBridge9.trans hBridge8
  have hInt11 : (2495184609209580227928557500046764778704484037616810880776893022216684364350754005245937004001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (223499044476142161780249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (557671375949917370453190029339423568279376984565645252062702156323601991661504308040063037915964918438038887595776249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1235602559886352339395399977310977114411299424782481491961986022514396037502992922127841 : Int) * (5928839584059074305561 : Int) * (557671375949917370453190029339423568279376984565645252062702156323601991661504308040063037915964918438038887595776249 : Int) = (7325689367218928654353130192525174029897290015703018018142264401154055964690919412224192648591944357539223801 : Int) * 2495184609209580227928557500046764778704484037616810880776893022216684364350754005245937004001 * 223499044476142161780249 := rfl
  have hBridge15 : (q11EdgeS002G007082E0LogP4 * (q11EdgeS002G007082E0LogY ^ 2)) = N3.frac (7325689367218928654353130192525174029897290015703018018142264401154055964690919412224192648591944357539223801) (557671375949917370453190029339423568279376984565645252062702156323601991661504308040063037915964918438038887595776249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (557671375949917370453190029339423568279376984565645252062702156323601991661504308040063037915964918438038887595776249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (557671375949917370453190029339423568279376984565645252062702156323601991661504308040063037915964918438038887595776249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (7325689367218928654353130192525174029897290015703018018142264401154055964690919412224192648591944357539223801 : Int) * 557671375949917370453190029339423568279376984565645252062702156323601991661504308040063037915964918438038887595776249 = (7325689367218928654353130192525174029897290015703018018142264401154055964690919412224192648591944357539223801 : Int) * 557671375949917370453190029339423568279376984565645252062702156323601991661504308040063037915964918438038887595776249 := rfl
  have hBridge19 : (q11EdgeS002G007082E0LogP4 * (q11EdgeS002G007082E0LogY ^ 2)) = q11EdgeS002G007082E0LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G007082E0LogY ^ 2) 4 q11EdgeS002G007082E0LogP4 q11EdgeS002G007082E0LogP5 q11EdgeS002G007082E0LogP4_exact hBridge19
theorem q11EdgeS002G007082E0LogP6_exact : (q11EdgeS002G007082E0LogY ^ 2) ^ (6 : Nat) = q11EdgeS002G007082E0LogP6 := by
  have hBridge1 : q11EdgeS002G007082E0LogP6 = N3.frac (43432837100888256212124751927859108070733899388254889074060561899589847054413056719641452857693480045663449321384120724863037857361) (124639019656501978683041436260259647313567088462953977970318549501948454260793146831782374806856275901923282548649742277656357679050911506001) := rfl
  have hBridge2 : q11EdgeS002G007082E0LogP5 = N3.frac (7325689367218928654353130192525174029897290015703018018142264401154055964690919412224192648591944357539223801) (557671375949917370453190029339423568279376984565645252062702156323601991661504308040063037915964918438038887595776249) := rfl
  have hBridge3 : q11EdgeS002G007082E0LogY = N3.frac (-76998958331) (472756855557) := rfl
  have hInt4 : (472756855557 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (472756855557 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (223499044476142161780249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-76998958331 : Int) * (-76998958331 : Int) * (223499044476142161780249 : Int) = (5928839584059074305561 : Int) * 472756855557 * 472756855557 := rfl
  have hBridge8 : (q11EdgeS002G007082E0LogY * q11EdgeS002G007082E0LogY) = N3.frac (5928839584059074305561) (223499044476142161780249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G007082E0LogY ^ 2) = (q11EdgeS002G007082E0LogY * q11EdgeS002G007082E0LogY) := pow_two q11EdgeS002G007082E0LogY
  have hBridge10 : (q11EdgeS002G007082E0LogY ^ 2) = N3.frac (5928839584059074305561) (223499044476142161780249) := hBridge9.trans hBridge8
  have hInt11 : (557671375949917370453190029339423568279376984565645252062702156323601991661504308040063037915964918438038887595776249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (223499044476142161780249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (124639019656501978683041436260259647313567088462953977970318549501948454260793146831782374806856275901923282548649742277656357679050911506001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7325689367218928654353130192525174029897290015703018018142264401154055964690919412224192648591944357539223801 : Int) * (5928839584059074305561 : Int) * (124639019656501978683041436260259647313567088462953977970318549501948454260793146831782374806856275901923282548649742277656357679050911506001 : Int) = (43432837100888256212124751927859108070733899388254889074060561899589847054413056719641452857693480045663449321384120724863037857361 : Int) * 557671375949917370453190029339423568279376984565645252062702156323601991661504308040063037915964918438038887595776249 * 223499044476142161780249 := rfl
  have hBridge15 : (q11EdgeS002G007082E0LogP5 * (q11EdgeS002G007082E0LogY ^ 2)) = N3.frac (43432837100888256212124751927859108070733899388254889074060561899589847054413056719641452857693480045663449321384120724863037857361) (124639019656501978683041436260259647313567088462953977970318549501948454260793146831782374806856275901923282548649742277656357679050911506001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (124639019656501978683041436260259647313567088462953977970318549501948454260793146831782374806856275901923282548649742277656357679050911506001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (124639019656501978683041436260259647313567088462953977970318549501948454260793146831782374806856275901923282548649742277656357679050911506001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (43432837100888256212124751927859108070733899388254889074060561899589847054413056719641452857693480045663449321384120724863037857361 : Int) * 124639019656501978683041436260259647313567088462953977970318549501948454260793146831782374806856275901923282548649742277656357679050911506001 = (43432837100888256212124751927859108070733899388254889074060561899589847054413056719641452857693480045663449321384120724863037857361 : Int) * 124639019656501978683041436260259647313567088462953977970318549501948454260793146831782374806856275901923282548649742277656357679050911506001 := rfl
  have hBridge19 : (q11EdgeS002G007082E0LogP5 * (q11EdgeS002G007082E0LogY ^ 2)) = q11EdgeS002G007082E0LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G007082E0LogY ^ 2) 5 q11EdgeS002G007082E0LogP5 q11EdgeS002G007082E0LogP6 q11EdgeS002G007082E0LogP5_exact hBridge19
def q11EdgeS002G007082E0LogPositive : QI := ⟨((1924991961929 : Rat) / 1099511627776), ((481247990547 : Rat) / 274877906944)⟩
theorem q11EdgeS002G007082E0LogPositive_exact : logPos q11EdgeS002G007082E0LogArgument q11EdgeS002G007082E0LogK = q11EdgeS002G007082E0LogPositive := by
  refine q11LogPos082_exact q11EdgeS002G007082E0LogArgument q11EdgeS002G007082E0LogK q11EdgeS002G007082E0LogDown q11EdgeS002G007082E0LogUp q11EdgeS002G007082E0LogY q11EdgeS002G007082E0LogH0 q11EdgeS002G007082E0LogP6 q11EdgeS002G007082E0LogPositive
    q11EdgeS002G007082E0LogDown_exact q11EdgeS002G007082E0LogUp_exact q11EdgeS002G007082E0LogY_exact q11EdgeS002G007082E0LogH0_exact q11EdgeS002G007082E0LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G007082E0LogDown = N3.frac (197878948613) (274877906944) := rfl
  have hBridge5 : q11EdgeS002G007082E0LogUp = N3.frac (791515794453) (1099511627776) := rfl
  have hBridge6 : q11EdgeS002G007082E0LogY = N3.frac (-76998958331) (472756855557) := rfl
  have hBridge7 : q11EdgeS002G007082E0LogH0 = N3.frac (10315847012728623877222224959636516494662032675344709437877016166559140162738391374745223120370712669114947950401069308) (10223975225748485124975150537889432085121911383703496287816206199266036513794245647401155695126023504697379605922564565) := rfl
  have hBridge8 : q11EdgeS002G007082E0LogP6 = N3.frac (43432837100888256212124751927859108070733899388254889074060561899589847054413056719641452857693480045663449321384120724863037857361) (124639019656501978683041436260259647313567088462953977970318549501948454260793146831782374806856275901923282548649742277656357679050911506001) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt11 : (0 : Int) * 274877906944 < (197878948613 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 197878948612 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS002G007082E0LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (472756855557 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 472756855556 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-76998958331 : Int) * 1 < (0 : Int) * 472756855557 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 76998958330 rfl
  have hBridge16 : q11EdgeS002G007082E0LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS002G007082E0LogY) = N3.frac (76998958331) (472756855557) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-76998958331) (472756855557))
  have hInt18 : (472756855557 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (10223975225748485124975150537889432085121911383703496287816206199266036513794245647401155695126023504697379605922564565 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4833454379017523049439440336055325099902740788761267798255011893110141583567714027546204115395561422922006001353531437782711537705 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-76998958331 : Int) * (10315847012728623877222224959636516494662032675344709437877016166559140162738391374745223120370712669114947950401069308 : Int) * (4833454379017523049439440336055325099902740788761267798255011893110141583567714027546204115395561422922006001353531437782711537705 : Int) = (-794309474282062136533205759694160290478476037896627733068394800911500589037881956317977240786722302081955667882165790384535004948 : Int) * 472756855557 * 10223975225748485124975150537889432085121911383703496287816206199266036513794245647401155695126023504697379605922564565 := rfl
  have hBridge22 : (q11EdgeS002G007082E0LogY * q11EdgeS002G007082E0LogH0) = N3.frac (-794309474282062136533205759694160290478476037896627733068394800911500589037881956317977240786722302081955667882165790384535004948) (4833454379017523049439440336055325099902740788761267798255011893110141583567714027546204115395561422922006001353531437782711537705) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (4833454379017523049439440336055325099902740788761267798255011893110141583567714027546204115395561422922006001353531437782711537705 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4833454379017523049439440336055325099902740788761267798255011893110141583567714027546204115395561422922006001353531437782711537705 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-794309474282062136533205759694160290478476037896627733068394800911500589037881956317977240786722302081955667882165790384535004948 : Int) * (4833454379017523049439440336055325099902740788761267798255011893110141583567714027546204115395561422922006001353531437782711537705 : Int) = (-1588618948564124273066411519388320580956952075793255466136789601823001178075763912635954481573444604163911335764331580769070009896 : Int) * 1 * 4833454379017523049439440336055325099902740788761267798255011893110141583567714027546204115395561422922006001353531437782711537705 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS002G007082E0LogY * q11EdgeS002G007082E0LogH0)) = N3.frac (-1588618948564124273066411519388320580956952075793255466136789601823001178075763912635954481573444604163911335764331580769070009896) (4833454379017523049439440336055325099902740788761267798255011893110141583567714027546204115395561422922006001353531437782711537705) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (472756855557 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (124639019656501978683041436260259647313567088462953977970318549501948454260793146831782374806856275901923282548649742277656357679050911506001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (58923951012514989692143313367537392344335799126909774908852446540170399681029206925008432343423388199824485186347305035343262875757799535691704095697557 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (76998958331 : Int) * (43432837100888256212124751927859108070733899388254889074060561899589847054413056719641452857693480045663449321384120724863037857361 : Int) * (58923951012514989692143313367537392344335799126909774908852446540170399681029206925008432343423388199824485186347305035343262875757799535691704095697557 : Int) = (3344283214128405683164645670666935380377265319585384594620616378676964839333414044018011777849841142806419911546986138938802567661015160624491 : Int) * 472756855557 * 124639019656501978683041436260259647313567088462953977970318549501948454260793146831782374806856275901923282548649742277656357679050911506001 := rfl
  have hBridge32 : ((-q11EdgeS002G007082E0LogY) * q11EdgeS002G007082E0LogP6) = N3.frac (3344283214128405683164645670666935380377265319585384594620616378676964839333414044018011777849841142806419911546986138938802567661015160624491) (58923951012514989692143313367537392344335799126909774908852446540170399681029206925008432343423388199824485186347305035343262875757799535691704095697557) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (472756855557 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (472756855557 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (223499044476142161780249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-76998958331 : Int) * (-76998958331 : Int) * (223499044476142161780249 : Int) = (5928839584059074305561 : Int) * 472756855557 * 472756855557 := rfl
  have hBridge37 : (q11EdgeS002G007082E0LogY * q11EdgeS002G007082E0LogY) = N3.frac (5928839584059074305561) (223499044476142161780249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS002G007082E0LogY ^ 2) = (q11EdgeS002G007082E0LogY * q11EdgeS002G007082E0LogY) := pow_two q11EdgeS002G007082E0LogY
  have hBridge39 : (q11EdgeS002G007082E0LogY ^ 2) = N3.frac (5928839584059074305561) (223499044476142161780249) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (223499044476142161780249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (223499044476142161780249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 223499044476142161780249 - (5928839584059074305561 : Int) * 1) * (223499044476142161780249 : Int) = (217570204892083087474688 : Int) * 1 * 223499044476142161780249 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS002G007082E0LogY ^ 2)) = N3.frac (217570204892083087474688) (223499044476142161780249) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (58923951012514989692143313367537392344335799126909774908852446540170399681029206925008432343423388199824485186347305035343262875757799535691704095697557 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (223499044476142161780249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (57360854158875202638722394592693373078455667221154209406540328253250869650065171409802414912334382446274562974053238855424557003866477276977803804278784 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (217570204892083087474688 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (3344283214128405683164645670666935380377265319585384594620616378676964839333414044018011777849841142806419911546986138938802567661015160624491 : Int) * 223499044476142161780249 * (57360854158875202638722394592693373078455667221154209406540328253250869650065171409802414912334382446274562974053238855424557003866477276977803804278784 : Int) = (3344283214128405683164645670666935380377265319585384594620616378676964839333414044018011777849841142806419911546986138938802567661015160624491 : Int) * 58923951012514989692143313367537392344335799126909774908852446540170399681029206925008432343423388199824485186347305035343262875757799535691704095697557 * (217570204892083087474688 : Int) := rfl
  have hBridge50 : (((-q11EdgeS002G007082E0LogY) * q11EdgeS002G007082E0LogP6) / ((1 : Rat) - (q11EdgeS002G007082E0LogY ^ 2))) = N3.frac (3344283214128405683164645670666935380377265319585384594620616378676964839333414044018011777849841142806419911546986138938802567661015160624491) (57360854158875202638722394592693373078455667221154209406540328253250869650065171409802414912334382446274562974053238855424557003866477276977803804278784) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (57360854158875202638722394592693373078455667221154209406540328253250869650065171409802414912334382446274562974053238855424557003866477276977803804278784 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (28680427079437601319361197296346686539227833610577104703270164126625434825032585704901207456167191223137281487026619427712278501933238638488901902139392 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (3344283214128405683164645670666935380377265319585384594620616378676964839333414044018011777849841142806419911546986138938802567661015160624491 : Int) * (28680427079437601319361197296346686539227833610577104703270164126625434825032585704901207456167191223137281487026619427712278501933238638488901902139392 : Int) = (3344283214128405683164645670666935380377265319585384594620616378676964839333414044018011777849841142806419911546986138938802567661015160624491 : Int) * 1 * 57360854158875202638722394592693373078455667221154209406540328253250869650065171409802414912334382446274562974053238855424557003866477276977803804278784 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS002G007082E0LogY) * q11EdgeS002G007082E0LogP6) / ((1 : Rat) - (q11EdgeS002G007082E0LogY ^ 2)))) = N3.frac (3344283214128405683164645670666935380377265319585384594620616378676964839333414044018011777849841142806419911546986138938802567661015160624491) (28680427079437601319361197296346686539227833610577104703270164126625434825032585704901207456167191223137281487026619427712278501933238638488901902139392) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge61 : (q11EdgeS002G007082E0LogK : Rat) = (3 : Rat) := by simp only [q11EdgeS002G007082E0LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS002G007082E0LogK : Rat) = N3.frac (3) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (3 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS002G007082E0LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((791515794453 : Int) * 274877906944 - (197878948613 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge71 : (q11EdgeS002G007082E0LogUp - q11EdgeS002G007082E0LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (791515794452 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (197878948613 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 274877906944 * (791515794452 : Int) = (1 : Int) * 1099511627776 * (197878948613 : Int) := rfl
  have hBridge77 : ((q11EdgeS002G007082E0LogUp - q11EdgeS002G007082E0LogDown) / q11EdgeS002G007082E0LogDown) = N3.frac (1) (791515794452) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (4833454379017523049439440336055325099902740788761267798255011893110141583567714027546204115395561422922006001353531437782711537705 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (28680427079437601319361197296346686539227833610577104703270164126625434825032585704901207456167191223137281487026619427712278501933238638488901902139392 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (1577423489369068072564865851299067759657530848581740758679859026964398915376792213769566410089195517272550481786464068524175317606328125116889604617666560 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-1588618948564124273066411519388320580956952075793255466136789601823001178075763912635954481573444604163911335764331580769070009896 : Int) * 28680427079437601319361197296346686539227833610577104703270164126625434825032585704901207456167191223137281487026619427712278501933238638488901902139392 - (3344283214128405683164645670666935380377265319585384594620616378676964839333414044018011777849841142806419911546986138938802567661015160624491 : Int) * 4833454379017523049439440336055325099902740788761267798255011893110141583567714027546204115395561422922006001353531437782711537705) * (1577423489369068072564865851299067759657530848581740758679859026964398915376792213769566410089195517272550481786464068524175317606328125116889604617666560 : Int) = (-518454225385748759219493427943039358653448503825264185691439226512317732596465640634333425285826724959991981977345798058883543879707506336234634548615677 : Int) * 4833454379017523049439440336055325099902740788761267798255011893110141583567714027546204115395561422922006001353531437782711537705 * 28680427079437601319361197296346686539227833610577104703270164126625434825032585704901207456167191223137281487026619427712278501933238638488901902139392 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS002G007082E0LogY * q11EdgeS002G007082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS002G007082E0LogY) * q11EdgeS002G007082E0LogP6) / ((1 : Rat) - (q11EdgeS002G007082E0LogY ^ 2))))) = N3.frac (-518454225385748759219493427943039358653448503825264185691439226512317732596465640634333425285826724959991981977345798058883543879707506336234634548615677) (1577423489369068072564865851299067759657530848581740758679859026964398915376792213769566410089195517272550481786464068524175317606328125116889604617666560) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (3 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (2079441541679835928251 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS002G007082E0LogK : Rat) * L2.lo) = N3.frac (2079441541679835928251) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (1577423489369068072564865851299067759657530848581740758679859026964398915376792213769566410089195517272550481786464068524175317606328125116889604617666560 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (150434826790720755821692071084887290921929440363096309535966780373039142167739125611263886460227538802390144518515021183412105332024395476998291456000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-518454225385748759219493427943039358653448503825264185691439226512317732596465640634333425285826724959991981977345798058883543879707506336234634548615677 : Int) * 1000000000000000000000 + (2079441541679835928251 : Int) * 1577423489369068072564865851299067759657530848581740758679859026964398915376792213769566410089195517272550481786464068524175317606328125116889604617666560) * (150434826790720755821692071084887290921929440363096309535966780373039142167739125611263886460227538802390144518515021183412105332024395476998291456000000000000000000000 : Int) = (263376780245766871783146177652312656190816701965552610045294896097932381350283005844964437626139674486571357255916971023723148642535274523509208138938398607608097245331 : Int) * 1577423489369068072564865851299067759657530848581740758679859026964398915376792213769566410089195517272550481786464068524175317606328125116889604617666560 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS002G007082E0LogY * q11EdgeS002G007082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS002G007082E0LogY) * q11EdgeS002G007082E0LogP6) / ((1 : Rat) - (q11EdgeS002G007082E0LogY ^ 2))))) + ((q11EdgeS002G007082E0LogK : Rat) * L2.lo)) = N3.frac (263376780245766871783146177652312656190816701965552610045294896097932381350283005844964437626139674486571357255916971023723148642535274523509208138938398607608097245331) (150434826790720755821692071084887290921929440363096309535966780373039142167739125611263886460227538802390144518515021183412105332024395476998291456000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (4833454379017523049439440336055325099902740788761267798255011893110141583567714027546204115395561422922006001353531437782711537705 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (28680427079437601319361197296346686539227833610577104703270164126625434825032585704901207456167191223137281487026619427712278501933238638488901902139392 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (1577423489369068072564865851299067759657530848581740758679859026964398915376792213769566410089195517272550481786464068524175317606328125116889604617666560 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-1588618948564124273066411519388320580956952075793255466136789601823001178075763912635954481573444604163911335764331580769070009896 : Int) * 28680427079437601319361197296346686539227833610577104703270164126625434825032585704901207456167191223137281487026619427712278501933238638488901902139392 + (3344283214128405683164645670666935380377265319585384594620616378676964839333414044018011777849841142806419911546986138938802567661015160624491 : Int) * 4833454379017523049439440336055325099902740788761267798255011893110141583567714027546204115395561422922006001353531437782711537705) * (1577423489369068072564865851299067759657530848581740758679859026964398915376792213769566410089195517272550481786464068524175317606328125116889604617666560 : Int) = (-518454225017877605665368802794928334880085611983765000537046921104049930941999508307657880443845429396509456268639607788715068596439223893522966879921667 : Int) * 4833454379017523049439440336055325099902740788761267798255011893110141583567714027546204115395561422922006001353531437782711537705 * 28680427079437601319361197296346686539227833610577104703270164126625434825032585704901207456167191223137281487026619427712278501933238638488901902139392 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS002G007082E0LogY * q11EdgeS002G007082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS002G007082E0LogY) * q11EdgeS002G007082E0LogP6) / ((1 : Rat) - (q11EdgeS002G007082E0LogY ^ 2))))) = N3.frac (-518454225017877605665368802794928334880085611983765000537046921104049930941999508307657880443845429396509456268639607788715068596439223893522966879921667) (1577423489369068072564865851299067759657530848581740758679859026964398915376792213769566410089195517272550481786464068524175317606328125116889604617666560) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (1577423489369068072564865851299067759657530848581740758679859026964398915376792213769566410089195517272550481786464068524175317606328125116889604617666560 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (791515794452 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (1577423489369068072564865851299067759657530848581740758679859026964398915376792213769566410089195517272550481786464068524175317606328125116889604617666560 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-518454225017877605665368802794928334880085611983765000537046921104049930941999508307657880443845429396509456268639607788715068596439223893522966879921667 : Int) * 791515794452 + (1 : Int) * 1577423489369068072564865851299067759657530848581740758679859026964398915376792213769566410089195517272550481786464068524175317606328125116889604617666560) * (1577423489369068072564865851299067759657530848581740758679859026964398915376792213769566410089195517272550481786464068524175317606328125116889604617666560 : Int) = (-518454225015884690930848330784534550491999128372494900908071411707729623554895594148231994099865455975271259812798720697400270267538301831893061673936387 : Int) * 1577423489369068072564865851299067759657530848581740758679859026964398915376792213769566410089195517272550481786464068524175317606328125116889604617666560 * 791515794452 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS002G007082E0LogY * q11EdgeS002G007082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS002G007082E0LogY) * q11EdgeS002G007082E0LogP6) / ((1 : Rat) - (q11EdgeS002G007082E0LogY ^ 2))))) + ((q11EdgeS002G007082E0LogUp - q11EdgeS002G007082E0LogDown) / q11EdgeS002G007082E0LogDown)) = N3.frac (-518454225015884690930848330784534550491999128372494900908071411707729623554895594148231994099865455975271259812798720697400270267538301831893061673936387) (1577423489369068072564865851299067759657530848581740758679859026964398915376792213769566410089195517272550481786464068524175317606328125116889604617666560) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (3 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (1039720770839917964127 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS002G007082E0LogK : Rat) * L2.hi) = N3.frac (1039720770839917964127) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (1577423489369068072564865851299067759657530848581740758679859026964398915376792213769566410089195517272550481786464068524175317606328125116889604617666560 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (150434826790720755821692071084887290921929440363096309535966780373039142167739125611263886460227538802390144518515021183412105332024395476998291456000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-518454225015884690930848330784534550491999128372494900908071411707729623554895594148231994099865455975271259812798720697400270267538301831893061673936387 : Int) * 500000000000000000000 + (1039720770839917964127 : Int) * 1577423489369068072564865851299067759657530848581740758679859026964398915376792213769566410089195517272550481786464068524175317606328125116889604617666560) * (150434826790720755821692071084887290921929440363096309535966780373039142167739125611263886460227538802390144518515021183412105332024395476998291456000000000000000000000 : Int) = (263376780281039858032438300266850087180954181080720846592988187509364011610522571080769436780430030705484380383931980323316208664653709115748025242085740753084502275949 : Int) * 1577423489369068072564865851299067759657530848581740758679859026964398915376792213769566410089195517272550481786464068524175317606328125116889604617666560 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS002G007082E0LogY * q11EdgeS002G007082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS002G007082E0LogY) * q11EdgeS002G007082E0LogP6) / ((1 : Rat) - (q11EdgeS002G007082E0LogY ^ 2))))) + ((q11EdgeS002G007082E0LogUp - q11EdgeS002G007082E0LogDown) / q11EdgeS002G007082E0LogDown)) + ((q11EdgeS002G007082E0LogK : Rat) * L2.hi)) = N3.frac (263376780281039858032438300266850087180954181080720846592988187509364011610522571080769436780430030705484380383931980323316208664653709115748025242085740753084502275949) (150434826790720755821692071084887290921929440363096309535966780373039142167739125611263886460227538802390144518515021183412105332024395476998291456000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (150434826790720755821692071084887290921929440363096309535966780373039142167739125611263886460227538802390144518515021183412105332024395476998291456000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1924991961929 : Int) * 150434826790720755821692071084887290921929440363096309535966780373039142167739125611263886460227538802390144518515021183412105332024395476998291456000000000000000000000 ≤ (263376780245766871783146177652312656190816701965552610045294896097932381350283005844964437626139674486571357255916971023723148642535274523509208138938398607608097245331 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 106136086521769058846245125608371066330841927447396158516354548642359174185130928730345874896870738440821724283800282303921440285497358902548243017910900091989425913856 rfl
  have hInt115 : (263376780245766871783146177652312656190816701965552610045294896097932381350283005844964437626139674486571357255916971023723148642535274523509208138938398607608097245331 : Int) * 1099511627776 < ((1924991961929 : Int)+1) * 150434826790720755821692071084887290921929440363096309535966780373039142167739125611263886460227538802390144518515021183412105332024395476998291456000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 44298740268951696975446945476516224591087512915700151019612231730679967982608196880918011563356800361568420234714738879490665046527036574450048438089099908010574086143 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS002G007082E0LogY * q11EdgeS002G007082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS002G007082E0LogY) * q11EdgeS002G007082E0LogP6) / ((1 : Rat) - (q11EdgeS002G007082E0LogY ^ 2))))) + ((q11EdgeS002G007082E0LogK : Rat) * L2.lo))) = N3.frac (1924991961929) 1099511627776 := root129_rdn_cert (1924991961929 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (150434826790720755821692071084887290921929440363096309535966780373039142167739125611263886460227538802390144518515021183412105332024395476998291456000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1924991962188 : Int)-1) * 150434826790720755821692071084887290921929440363096309535966780373039142167739125611263886460227538802390144518515021183412105332024395476998291456000000000000000000000 < (263376780281039858032438300266850087180954181080720846592988187509364011610522571080769436780430030705484380383931980323316208664653709115748025242085740753084502275949 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 77009301995460720493922534954777072416878252414213796015237534367643359046932418876356108554108384273082541262267896295908846992691935051272102510681190307461725159423 rfl
  have hInt119 : (263376780281039858032438300266850087180954181080720846592988187509364011610522571080769436780430030705484380383931980323316208664653709115748025242085740753084502275949 : Int) * 1099511627776 ≤ (1924991962188 : Int) * 150434826790720755821692071084887290921929440363096309535966780373039142167739125611263886460227538802390144518515021183412105332024395476998291456000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 73425524795260035327769536130110218505051187948882513520729246005395783120806706734907777906119154529307603256247124887503258339332460425726188945318809692538274840576 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS002G007082E0LogY * q11EdgeS002G007082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS002G007082E0LogY) * q11EdgeS002G007082E0LogP6) / ((1 : Rat) - (q11EdgeS002G007082E0LogY ^ 2))))) + ((q11EdgeS002G007082E0LogUp - q11EdgeS002G007082E0LogDown) / q11EdgeS002G007082E0LogDown)) + ((q11EdgeS002G007082E0LogK : Rat) * L2.hi))) = N3.frac (1924991962188) 1099511627776 := root129_rup_cert (1924991962188 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS002G007082E0LogPositive.lo = N3.frac (1924991961929) (1099511627776) := rfl
  have hBridge122 : q11EdgeS002G007082E0LogPositive.hi = N3.frac (481247990547) (274877906944) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1924991961929 : Int) * 1099511627776 = (1924991961929 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS002G007082E0LogY * q11EdgeS002G007082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS002G007082E0LogY) * q11EdgeS002G007082E0LogP6) / ((1 : Rat) - (q11EdgeS002G007082E0LogY ^ 2))))) + ((q11EdgeS002G007082E0LogK : Rat) * L2.lo))) = q11EdgeS002G007082E0LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1924991962188 : Int) * 274877906944 = (481247990547 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS002G007082E0LogY * q11EdgeS002G007082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS002G007082E0LogY) * q11EdgeS002G007082E0LogP6) / ((1 : Rat) - (q11EdgeS002G007082E0LogY ^ 2))))) + ((q11EdgeS002G007082E0LogUp - q11EdgeS002G007082E0LogDown) / q11EdgeS002G007082E0LogDown)) + ((q11EdgeS002G007082E0LogK : Rat) * L2.hi))) = q11EdgeS002G007082E0LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS002G007082E0LogValue : QI := ⟨((1924991961929 : Rat) / 1099511627776), ((481247990547 : Rat) / 274877906944)⟩
theorem q11EdgeS002G007082E0LogValue_exact : logI q11EdgeS002G007082E0LogArgument = q11EdgeS002G007082E0LogValue := by
  refine q11LogI082_exact q11EdgeS002G007082E0LogArgument q11EdgeS002G007082E0LogK q11EdgeS002G007082E0LogPositive q11EdgeS002G007082E0LogValue q11EdgeS002G007082E0LogK_exact q11EdgeS002G007082E0LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G007082E0LogArgument = N3.frac (9079978392007324291762351010619491323478801) (1576649179323759456492209704392870025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1576649179323759456492209704392870025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1576649179323759456492209704392870024999999 rfl
  have hInt7 : (0 : Int) * 1576649179323759456492209704392870025000000 < (9079978392007324291762351010619491323478801 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9079978392007324291762351010619491323478800 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS002G007082E0LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G007082E0LogPositive.lo = N3.frac (1924991961929) (1099511627776) := rfl
  have hBridge10 : q11EdgeS002G007082E0LogPositive.hi = N3.frac (481247990547) (274877906944) := rfl
  have hBridge11 : q11EdgeS002G007082E0LogValue.lo = N3.frac (1924991961929) (1099511627776) := rfl
  have hBridge12 : q11EdgeS002G007082E0LogValue.hi = N3.frac (481247990547) (274877906944) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1924991961929 : Int) * 1099511627776 = (1924991961929 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS002G007082E0LogPositive.lo = q11EdgeS002G007082E0LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (481247990547 : Int) * 274877906944 = (481247990547 : Int) * 274877906944 := rfl
  have hBridge20 : q11EdgeS002G007082E0LogPositive.hi = q11EdgeS002G007082E0LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS002G007082E0AtanMagnitude : Rat := ((3007151833117309471849 : Rat) / 192396061775000000000)
def q11EdgeS002G007082E0AtanReduced : Rat := ((192396061775000000000 : Rat) / 3007151833117309471849)
def q11EdgeS002G007082E0AtanRatio : Rat := ((192396061775000000000 : Rat) / 3007151833117309471849)
def q11EdgeS002G007082E0AtanDown : Rat := ((70346200923 : Rat) / 1099511627776)
def q11EdgeS002G007082E0AtanUp : Rat := ((17586550231 : Rat) / 274877906944)
def q11EdgeS002G007082E0AtanIndex : Nat := 0
theorem q11EdgeS002G007082E0AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS002G007082E0AtanArgument = q11EdgeS002G007082E0AtanMagnitude := by
  have hBridge1 : q11EdgeS002G007082E0AtanArgument = N3.frac (3007151833117309471849) (192396061775000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (192396061775000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 192396061774999999999 rfl
  have hInt5 : (0 : Int) * 192396061775000000000 ≤ (3007151833117309471849 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3007151833117309471849 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS002G007082E0AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS002G007082E0AtanMagnitude = N3.frac (3007151833117309471849) (192396061775000000000) := rfl
  have hInt8 : (192396061775000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (192396061775000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (3007151833117309471849 : Int) * 192396061775000000000 = (3007151833117309471849 : Int) * 192396061775000000000 := rfl
  have hBridge11 : q11EdgeS002G007082E0AtanArgument = q11EdgeS002G007082E0AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS002G007082E0AtanReduced_exact : q11AtanPArg082 q11EdgeS002G007082E0AtanMagnitude = q11EdgeS002G007082E0AtanReduced := by
  have hBridge1 : q11EdgeS002G007082E0AtanMagnitude = N3.frac (3007151833117309471849) (192396061775000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (192396061775000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 192396061774999999999 rfl
  have hInt5 : (1 : Int) * 192396061775000000000 < (3007151833117309471849 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2814755771342309471848 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS002G007082E0AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (192396061775000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (3007151833117309471849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (3007151833117309471849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 192396061775000000000 * (3007151833117309471849 : Int) = (192396061775000000000 : Int) * 1 * (3007151833117309471849 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS002G007082E0AtanMagnitude) = N3.frac (192396061775000000000) (3007151833117309471849) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS002G007082E0AtanReduced = N3.frac (192396061775000000000) (3007151833117309471849) := rfl
  have hInt14 : (3007151833117309471849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3007151833117309471849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (192396061775000000000 : Int) * 3007151833117309471849 = (192396061775000000000 : Int) * 3007151833117309471849 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS002G007082E0AtanMagnitude) = q11EdgeS002G007082E0AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS002G007082E0AtanIndex_exact : atIdx q11EdgeS002G007082E0AtanReduced = q11EdgeS002G007082E0AtanIndex := by
  have hBridge1 : q11EdgeS002G007082E0AtanReduced = N3.frac (192396061775000000000) (3007151833117309471849) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (3007151833117309471849 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3007151833117309471848 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (192396061775000000000 : Int) * 8 < (1 : Int) * 3007151833117309471849 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1467983338917309471848 rfl
  have hBridge13 : q11EdgeS002G007082E0AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS002G007082E0AtanIndex]
theorem q11EdgeS002G007082E0AtanRatio_exact : (q11EdgeS002G007082E0AtanReduced - (q11EdgeS002G007082E0AtanIndex : Rat) / 4) / (1 + q11EdgeS002G007082E0AtanReduced * ((q11EdgeS002G007082E0AtanIndex : Rat) / 4)) = q11EdgeS002G007082E0AtanRatio := by
  have hBridge1 : q11EdgeS002G007082E0AtanReduced = N3.frac (192396061775000000000) (3007151833117309471849) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS002G007082E0AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS002G007082E0AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS002G007082E0AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS002G007082E0AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (3007151833117309471849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3007151833117309471849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((192396061775000000000 : Int) * 1 - (0 : Int) * 3007151833117309471849) * (3007151833117309471849 : Int) = (192396061775000000000 : Int) * 3007151833117309471849 * 1 := rfl
  have hBridge16 : (q11EdgeS002G007082E0AtanReduced - ((q11EdgeS002G007082E0AtanIndex : Rat) / (4 : Rat))) = N3.frac (192396061775000000000) (3007151833117309471849) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (3007151833117309471849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (192396061775000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3007151833117309471849 * 1 := rfl
  have hBridge22 : (q11EdgeS002G007082E0AtanReduced * ((q11EdgeS002G007082E0AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS002G007082E0AtanReduced * ((q11EdgeS002G007082E0AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (3007151833117309471849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3007151833117309471849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (192396061775000000000 : Int) * 1 * (3007151833117309471849 : Int) = (192396061775000000000 : Int) * 3007151833117309471849 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS002G007082E0AtanReduced - ((q11EdgeS002G007082E0AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G007082E0AtanReduced * ((q11EdgeS002G007082E0AtanIndex : Rat) / (4 : Rat))))) = N3.frac (192396061775000000000) (3007151833117309471849) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS002G007082E0AtanRatio = N3.frac (192396061775000000000) (3007151833117309471849) := rfl
  have hInt35 : (3007151833117309471849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (3007151833117309471849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (192396061775000000000 : Int) * 3007151833117309471849 = (192396061775000000000 : Int) * 3007151833117309471849 := rfl
  have hBridge38 : ((q11EdgeS002G007082E0AtanReduced - ((q11EdgeS002G007082E0AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G007082E0AtanReduced * ((q11EdgeS002G007082E0AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS002G007082E0AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS002G007082E0AtanDown_exact : rdn q11EdgeS002G007082E0AtanRatio = q11EdgeS002G007082E0AtanDown := by
  have hBridge1 : q11EdgeS002G007082E0AtanRatio = N3.frac (192396061775000000000) (3007151833117309471849) := rfl
  have hInt2 : 0 < (3007151833117309471849 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (70346200923 : Int) * 3007151833117309471849 ≤ (192396061775000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1484084326539233683373 rfl
  have hInt4 : (192396061775000000000 : Int) * 1099511627776 < ((70346200923 : Int)+1) * 3007151833117309471849 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1523067506578075788475 rfl
  have hBridge5 : (rdn q11EdgeS002G007082E0AtanRatio) = N3.frac (70346200923) 1099511627776 := root129_rdn_cert (70346200923 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G007082E0AtanDown = N3.frac (70346200923) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (70346200923 : Int) * 1099511627776 = (70346200923 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS002G007082E0AtanRatio) = q11EdgeS002G007082E0AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS002G007082E0AtanUp_exact : rup q11EdgeS002G007082E0AtanRatio = q11EdgeS002G007082E0AtanUp := by
  have hBridge1 : q11EdgeS002G007082E0AtanRatio = N3.frac (192396061775000000000) (3007151833117309471849) := rfl
  have hInt2 : 0 < (3007151833117309471849 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((70346200924 : Int)-1) * 3007151833117309471849 < (192396061775000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1484084326539233683372 rfl
  have hInt4 : (192396061775000000000 : Int) * 1099511627776 ≤ (70346200924 : Int) * 3007151833117309471849 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1523067506578075788476 rfl
  have hBridge5 : (rup q11EdgeS002G007082E0AtanRatio) = N3.frac (70346200924) 1099511627776 := root129_rup_cert (70346200924 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G007082E0AtanUp = N3.frac (17586550231) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (70346200924 : Int) * 274877906944 = (17586550231 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS002G007082E0AtanRatio) = q11EdgeS002G007082E0AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS002G007082E0AtanH0 : Rat := ((992813026243721281033918064991324632187605827379782441790570829174065475347988807272106326287395546753565591195498022526517 : Rat) / (385 * 2 ^ 400))
def q11EdgeS002G007082E0AtanH1 : Rat := ((820341170470381465672177798568237033499535720320055017668659255819142721901623435976575095642608201 : Rat) / (1155 * 2 ^ 320))
def q11EdgeS002G007082E0AtanH2 : Rat := ((135650705855113703059286940696089176386312960474896808797613102318373345157 : Rat) / (385 * 2 ^ 240))
def q11EdgeS002G007082E0AtanH3 : Rat := ((16025506026364117364312731066524122729531663426711 : Rat) / (77 * 2 ^ 160))
def q11EdgeS002G007082E0AtanH4 : Rat := ((13253646723902229147300575 : Rat) / (99 * 2 ^ 80))
def q11EdgeS002G007082E0AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G007082E0AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G007082E0AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G007082E0AtanP1 : Rat := ((4948587984299086051929 : Rat) / (1 * 2 ^ 80))
def q11EdgeS002G007082E0AtanP2 : Rat := ((24488523038349291541605151308730476484621041 : Rat) / (1 * 2 ^ 160))
def q11EdgeS002G007082E0AtanP3 : Rat := ((121183610860806650990812336907338388974727109887115626038412038089 : Rat) / (1 * 2 ^ 240))
def q11EdgeS002G007082E0AtanP4 : Rat := ((599687760599764017371274571227681151000414708332498416888625287585527569948585379923681 : Rat) / (1 * 2 ^ 320))
def q11EdgeS002G007082E0AtanP5 : Rat := ((2967607646435219094306983351026705756507061258681430866270942774936147778320516766702906420449048249622830649 : Rat) / (1 * 2 ^ 400))
def q11EdgeS002G007082E0AtanP6 : Rat := ((14685467541263415699141522027953200940546984909219318622024276838538171908413545026462522068202832700101423833993642098150786771921 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS002G007082E0AtanH6_exact : hsum (-q11EdgeS002G007082E0AtanDown ^ 2) 6 0 = q11EdgeS002G007082E0AtanH6 := by
  have hBridge1 : q11EdgeS002G007082E0AtanDown = N3.frac (70346200923) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (70346200923 : Int) * (70346200923 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4948587984299086051929 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G007082E0AtanDown * q11EdgeS002G007082E0AtanDown) = N3.frac (4948587984299086051929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G007082E0AtanDown ^ 2) = (q11EdgeS002G007082E0AtanDown * q11EdgeS002G007082E0AtanDown) := pow_two q11EdgeS002G007082E0AtanDown
  have hBridge8 : (q11EdgeS002G007082E0AtanDown ^ 2) = N3.frac (4948587984299086051929) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G007082E0AtanDown ^ 2)) = N3.frac (-4948587984299086051929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4948587984299086051929) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G007082E0AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS002G007082E0AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS002G007082E0AtanH5_exact : hsum (-q11EdgeS002G007082E0AtanDown ^ 2) 5 1 = q11EdgeS002G007082E0AtanH5 := by
  have hBridge1 : q11EdgeS002G007082E0AtanDown = N3.frac (70346200923) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (70346200923 : Int) * (70346200923 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4948587984299086051929 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G007082E0AtanDown * q11EdgeS002G007082E0AtanDown) = N3.frac (4948587984299086051929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G007082E0AtanDown ^ 2) = (q11EdgeS002G007082E0AtanDown * q11EdgeS002G007082E0AtanDown) := pow_two q11EdgeS002G007082E0AtanDown
  have hBridge8 : (q11EdgeS002G007082E0AtanDown ^ 2) = N3.frac (4948587984299086051929) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G007082E0AtanDown ^ 2)) = N3.frac (-4948587984299086051929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4948587984299086051929) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G007082E0AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G007082E0AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-4948587984299086051929 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS002G007082E0AtanDown ^ 2)) * q11EdgeS002G007082E0AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G007082E0AtanDown ^ 2)) * q11EdgeS002G007082E0AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G007082E0AtanDown ^ 2)) * q11EdgeS002G007082E0AtanH6)) = q11EdgeS002G007082E0AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G007082E0AtanDown ^ 2) 5 0 q11EdgeS002G007082E0AtanH6 q11EdgeS002G007082E0AtanH5 q11EdgeS002G007082E0AtanH6_exact hBridge33
private theorem root158SharedFracBridge_d5059c94af732c0f : q11EdgeS002G007082E0AtanH4 = N3.frac (13253646723902229147300575) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS002G007082E0AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G007082E0AtanH4_exact : hsum (-q11EdgeS002G007082E0AtanDown ^ 2) 4 2 = q11EdgeS002G007082E0AtanH4 := by
  have hBridge1 : q11EdgeS002G007082E0AtanDown = N3.frac (70346200923) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (70346200923 : Int) * (70346200923 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4948587984299086051929 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G007082E0AtanDown * q11EdgeS002G007082E0AtanDown) = N3.frac (4948587984299086051929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G007082E0AtanDown ^ 2) = (q11EdgeS002G007082E0AtanDown * q11EdgeS002G007082E0AtanDown) := pow_two q11EdgeS002G007082E0AtanDown
  have hBridge8 : (q11EdgeS002G007082E0AtanDown ^ 2) = N3.frac (4948587984299086051929) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G007082E0AtanDown ^ 2)) = N3.frac (-4948587984299086051929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4948587984299086051929) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G007082E0AtanH4 = N3.frac (13253646723902229147300575) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_d5059c94af732c0f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G007082E0AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-4948587984299086051929 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-4948587984299086051929 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS002G007082E0AtanDown ^ 2)) * q11EdgeS002G007082E0AtanH5) = N3.frac (-4948587984299086051929) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-4948587984299086051929 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13253646723902229147300575 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G007082E0AtanDown ^ 2)) * q11EdgeS002G007082E0AtanH5)) = N3.frac (13253646723902229147300575) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13253646723902229147300575 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13253646723902229147300575 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G007082E0AtanDown ^ 2)) * q11EdgeS002G007082E0AtanH5)) = q11EdgeS002G007082E0AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G007082E0AtanDown ^ 2) 4 1 q11EdgeS002G007082E0AtanH5 q11EdgeS002G007082E0AtanH4 q11EdgeS002G007082E0AtanH5_exact hBridge33
private theorem root158SharedFracBridge_19f83556857b3f82 : q11EdgeS002G007082E0AtanH3 = N3.frac (16025506026364117364312731066524122729531663426711) (((77 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS002G007082E0AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G007082E0AtanH3_exact : hsum (-q11EdgeS002G007082E0AtanDown ^ 2) 3 3 = q11EdgeS002G007082E0AtanH3 := by
  have hBridge1 : q11EdgeS002G007082E0AtanDown = N3.frac (70346200923) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (70346200923 : Int) * (70346200923 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4948587984299086051929 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G007082E0AtanDown * q11EdgeS002G007082E0AtanDown) = N3.frac (4948587984299086051929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G007082E0AtanDown ^ 2) = (q11EdgeS002G007082E0AtanDown * q11EdgeS002G007082E0AtanDown) := pow_two q11EdgeS002G007082E0AtanDown
  have hBridge8 : (q11EdgeS002G007082E0AtanDown ^ 2) = N3.frac (4948587984299086051929) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G007082E0AtanDown ^ 2)) = N3.frac (-4948587984299086051929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4948587984299086051929) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G007082E0AtanH3 = N3.frac (16025506026364117364312731066524122729531663426711) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_19f83556857b3f82
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G007082E0AtanH4 = N3.frac (13253646723902229147300575) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_d5059c94af732c0f
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-4948587984299086051929 : Int) * (13253646723902229147300575 : Int) * (((11 * 2 ^ 160 : Nat) : Int) : Int) = (-7287426325116390846828870479284355240513506575 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G007082E0AtanDown ^ 2)) * q11EdgeS002G007082E0AtanH4) = N3.frac (-7287426325116390846828870479284355240513506575) (((11 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 160 : Nat) : Int) + (-7287426325116390846828870479284355240513506575 : Int) * 7) * (((77 * 2 ^ 160 : Nat) : Int) : Int) = (16025506026364117364312731066524122729531663426711 : Int) * 7 * ((11 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G007082E0AtanDown ^ 2)) * q11EdgeS002G007082E0AtanH4)) = N3.frac (16025506026364117364312731066524122729531663426711) (((77 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (16025506026364117364312731066524122729531663426711 : Int) * ((77 * 2 ^ 160 : Nat) : Int) = (16025506026364117364312731066524122729531663426711 : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G007082E0AtanDown ^ 2)) * q11EdgeS002G007082E0AtanH4)) = q11EdgeS002G007082E0AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G007082E0AtanDown ^ 2) 3 2 q11EdgeS002G007082E0AtanH4 q11EdgeS002G007082E0AtanH3 q11EdgeS002G007082E0AtanH4_exact hBridge33
private theorem root158SharedFracBridge_2db695bb6cc74782 : q11EdgeS002G007082E0AtanH2 = N3.frac (135650705855113703059286940696089176386312960474896808797613102318373345157) (((385 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS002G007082E0AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G007082E0AtanH2_exact : hsum (-q11EdgeS002G007082E0AtanDown ^ 2) 2 4 = q11EdgeS002G007082E0AtanH2 := by
  have hBridge1 : q11EdgeS002G007082E0AtanDown = N3.frac (70346200923) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (70346200923 : Int) * (70346200923 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4948587984299086051929 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G007082E0AtanDown * q11EdgeS002G007082E0AtanDown) = N3.frac (4948587984299086051929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G007082E0AtanDown ^ 2) = (q11EdgeS002G007082E0AtanDown * q11EdgeS002G007082E0AtanDown) := pow_two q11EdgeS002G007082E0AtanDown
  have hBridge8 : (q11EdgeS002G007082E0AtanDown ^ 2) = N3.frac (4948587984299086051929) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G007082E0AtanDown ^ 2)) = N3.frac (-4948587984299086051929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4948587984299086051929) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G007082E0AtanH2 = N3.frac (135650705855113703059286940696089176386312960474896808797613102318373345157) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_2db695bb6cc74782
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G007082E0AtanH3 = N3.frac (16025506026364117364312731066524122729531663426711) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_19f83556857b3f82
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-4948587984299086051929 : Int) * (16025506026364117364312731066524122729531663426711 : Int) * (((77 * 2 ^ 240 : Nat) : Int) : Int) = (-79303626564378063725393372223109866480659916905170195550115036231675519 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G007082E0AtanDown ^ 2)) * q11EdgeS002G007082E0AtanH3) = N3.frac (-79303626564378063725393372223109866480659916905170195550115036231675519) (((77 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 240 : Nat) : Int) + (-79303626564378063725393372223109866480659916905170195550115036231675519 : Int) * 5) * (((385 * 2 ^ 240 : Nat) : Int) : Int) = (135650705855113703059286940696089176386312960474896808797613102318373345157 : Int) * 5 * ((77 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G007082E0AtanDown ^ 2)) * q11EdgeS002G007082E0AtanH3)) = N3.frac (135650705855113703059286940696089176386312960474896808797613102318373345157) (((385 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (135650705855113703059286940696089176386312960474896808797613102318373345157 : Int) * ((385 * 2 ^ 240 : Nat) : Int) = (135650705855113703059286940696089176386312960474896808797613102318373345157 : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G007082E0AtanDown ^ 2)) * q11EdgeS002G007082E0AtanH3)) = q11EdgeS002G007082E0AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G007082E0AtanDown ^ 2) 2 3 q11EdgeS002G007082E0AtanH3 q11EdgeS002G007082E0AtanH2 q11EdgeS002G007082E0AtanH3_exact hBridge33
private theorem root158SharedFracBridge_2738a00ff08e864a : q11EdgeS002G007082E0AtanH1 = N3.frac (820341170470381465672177798568237033499535720320055017668659255819142721901623435976575095642608201) (((1155 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS002G007082E0AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G007082E0AtanH1_exact : hsum (-q11EdgeS002G007082E0AtanDown ^ 2) 1 5 = q11EdgeS002G007082E0AtanH1 := by
  have hBridge1 : q11EdgeS002G007082E0AtanDown = N3.frac (70346200923) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (70346200923 : Int) * (70346200923 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4948587984299086051929 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G007082E0AtanDown * q11EdgeS002G007082E0AtanDown) = N3.frac (4948587984299086051929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G007082E0AtanDown ^ 2) = (q11EdgeS002G007082E0AtanDown * q11EdgeS002G007082E0AtanDown) := pow_two q11EdgeS002G007082E0AtanDown
  have hBridge8 : (q11EdgeS002G007082E0AtanDown ^ 2) = N3.frac (4948587984299086051929) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G007082E0AtanDown ^ 2)) = N3.frac (-4948587984299086051929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4948587984299086051929) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G007082E0AtanH1 = N3.frac (820341170470381465672177798568237033499535720320055017668659255819142721901623435976575095642608201) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_2738a00ff08e864a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G007082E0AtanH2 = N3.frac (135650705855113703059286940696089176386312960474896808797613102318373345157) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_2db695bb6cc74782
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-4948587984299086051929 : Int) * (135650705855113703059286940696089176386312960474896808797613102318373345157 : Int) * (((385 * 2 ^ 320 : Nat) : Int) : Int) = (-671279453056305349968519435680176874168506929085432920317254397470624174641058594088435942657853 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G007082E0AtanDown ^ 2)) * q11EdgeS002G007082E0AtanH2) = N3.frac (-671279453056305349968519435680176874168506929085432920317254397470624174641058594088435942657853) (((385 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 320 : Nat) : Int) + (-671279453056305349968519435680176874168506929085432920317254397470624174641058594088435942657853 : Int) * 3) * (((1155 * 2 ^ 320 : Nat) : Int) : Int) = (820341170470381465672177798568237033499535720320055017668659255819142721901623435976575095642608201 : Int) * 3 * ((385 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G007082E0AtanDown ^ 2)) * q11EdgeS002G007082E0AtanH2)) = N3.frac (820341170470381465672177798568237033499535720320055017668659255819142721901623435976575095642608201) (((1155 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (820341170470381465672177798568237033499535720320055017668659255819142721901623435976575095642608201 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) = (820341170470381465672177798568237033499535720320055017668659255819142721901623435976575095642608201 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G007082E0AtanDown ^ 2)) * q11EdgeS002G007082E0AtanH2)) = q11EdgeS002G007082E0AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G007082E0AtanDown ^ 2) 1 4 q11EdgeS002G007082E0AtanH2 q11EdgeS002G007082E0AtanH1 q11EdgeS002G007082E0AtanH2_exact hBridge33
private theorem root158SharedFracBridge_65d90d788dae0bda : q11EdgeS002G007082E0AtanH0 = N3.frac (992813026243721281033918064991324632187605827379782441790570829174065475347988807272106326287395546753565591195498022526517) (((385 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS002G007082E0AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G007082E0AtanH0_exact : hsum (-q11EdgeS002G007082E0AtanDown ^ 2) 0 6 = q11EdgeS002G007082E0AtanH0 := by
  have hBridge1 : q11EdgeS002G007082E0AtanDown = N3.frac (70346200923) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (70346200923 : Int) * (70346200923 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4948587984299086051929 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G007082E0AtanDown * q11EdgeS002G007082E0AtanDown) = N3.frac (4948587984299086051929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G007082E0AtanDown ^ 2) = (q11EdgeS002G007082E0AtanDown * q11EdgeS002G007082E0AtanDown) := pow_two q11EdgeS002G007082E0AtanDown
  have hBridge8 : (q11EdgeS002G007082E0AtanDown ^ 2) = N3.frac (4948587984299086051929) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G007082E0AtanDown ^ 2)) = N3.frac (-4948587984299086051929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4948587984299086051929) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G007082E0AtanH0 = N3.frac (992813026243721281033918064991324632187605827379782441790570829174065475347988807272106326287395546753565591195498022526517) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_65d90d788dae0bda
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G007082E0AtanH1 = N3.frac (820341170470381465672177798568237033499535720320055017668659255819142721901623435976575095642608201) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_2738a00ff08e864a
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-4948587984299086051929 : Int) * (820341170470381465672177798568237033499535720320055017668659255819142721901623435976575095642608201 : Int) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (-1353176819738525983610816229834939429330902859468610649233023094083859128495052660307134725457518349257130014009762423243 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G007082E0AtanDown ^ 2)) * q11EdgeS002G007082E0AtanH1) = N3.frac (-1353176819738525983610816229834939429330902859468610649233023094083859128495052660307134725457518349257130014009762423243) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 400 : Nat) : Int) + (-1353176819738525983610816229834939429330902859468610649233023094083859128495052660307134725457518349257130014009762423243 : Int) * 1) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (992813026243721281033918064991324632187605827379782441790570829174065475347988807272106326287395546753565591195498022526517 : Int) * 1 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G007082E0AtanDown ^ 2)) * q11EdgeS002G007082E0AtanH1)) = N3.frac (992813026243721281033918064991324632187605827379782441790570829174065475347988807272106326287395546753565591195498022526517) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (992813026243721281033918064991324632187605827379782441790570829174065475347988807272106326287395546753565591195498022526517 : Int) * ((385 * 2 ^ 400 : Nat) : Int) = (992813026243721281033918064991324632187605827379782441790570829174065475347988807272106326287395546753565591195498022526517 : Int) * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G007082E0AtanDown ^ 2)) * q11EdgeS002G007082E0AtanH1)) = q11EdgeS002G007082E0AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G007082E0AtanDown ^ 2) 0 5 q11EdgeS002G007082E0AtanH1 q11EdgeS002G007082E0AtanH0 q11EdgeS002G007082E0AtanH1_exact hBridge33
theorem q11EdgeS002G007082E0AtanP0_exact : (q11EdgeS002G007082E0AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS002G007082E0AtanP0 := by
  have hBridge1 : q11EdgeS002G007082E0AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G007082E0AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_2f880271c0042c19 : q11EdgeS002G007082E0AtanP1 = N3.frac (4948587984299086051929) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS002G007082E0AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G007082E0AtanP1_exact : (q11EdgeS002G007082E0AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS002G007082E0AtanP1 := by
  have hBridge1 : q11EdgeS002G007082E0AtanP1 = N3.frac (4948587984299086051929) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_2f880271c0042c19
  have hBridge2 : q11EdgeS002G007082E0AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G007082E0AtanDown = N3.frac (70346200923) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (70346200923 : Int) * (70346200923 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4948587984299086051929 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G007082E0AtanDown * q11EdgeS002G007082E0AtanDown) = N3.frac (4948587984299086051929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G007082E0AtanDown ^ 2) = (q11EdgeS002G007082E0AtanDown * q11EdgeS002G007082E0AtanDown) := pow_two q11EdgeS002G007082E0AtanDown
  have hBridge10 : (q11EdgeS002G007082E0AtanDown ^ 2) = N3.frac (4948587984299086051929) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (4948587984299086051929 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4948587984299086051929 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G007082E0AtanP0 * (q11EdgeS002G007082E0AtanDown ^ 2)) = N3.frac (4948587984299086051929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4948587984299086051929 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (4948587984299086051929 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G007082E0AtanP0 * (q11EdgeS002G007082E0AtanDown ^ 2)) = q11EdgeS002G007082E0AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G007082E0AtanDown ^ 2) 0 q11EdgeS002G007082E0AtanP0 q11EdgeS002G007082E0AtanP1 q11EdgeS002G007082E0AtanP0_exact hBridge19
private theorem root158SharedFracBridge_3618eaed9c466f84 : q11EdgeS002G007082E0AtanP2 = N3.frac (24488523038349291541605151308730476484621041) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS002G007082E0AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G007082E0AtanP2_exact : (q11EdgeS002G007082E0AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS002G007082E0AtanP2 := by
  have hBridge1 : q11EdgeS002G007082E0AtanP2 = N3.frac (24488523038349291541605151308730476484621041) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_3618eaed9c466f84
  have hBridge2 : q11EdgeS002G007082E0AtanP1 = N3.frac (4948587984299086051929) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_2f880271c0042c19
  have hBridge3 : q11EdgeS002G007082E0AtanDown = N3.frac (70346200923) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (70346200923 : Int) * (70346200923 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4948587984299086051929 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G007082E0AtanDown * q11EdgeS002G007082E0AtanDown) = N3.frac (4948587984299086051929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G007082E0AtanDown ^ 2) = (q11EdgeS002G007082E0AtanDown * q11EdgeS002G007082E0AtanDown) := pow_two q11EdgeS002G007082E0AtanDown
  have hBridge10 : (q11EdgeS002G007082E0AtanDown ^ 2) = N3.frac (4948587984299086051929) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (4948587984299086051929 : Int) * (4948587984299086051929 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (24488523038349291541605151308730476484621041 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G007082E0AtanP1 * (q11EdgeS002G007082E0AtanDown ^ 2)) = N3.frac (24488523038349291541605151308730476484621041) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (24488523038349291541605151308730476484621041 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (24488523038349291541605151308730476484621041 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G007082E0AtanP1 * (q11EdgeS002G007082E0AtanDown ^ 2)) = q11EdgeS002G007082E0AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G007082E0AtanDown ^ 2) 1 q11EdgeS002G007082E0AtanP1 q11EdgeS002G007082E0AtanP2 q11EdgeS002G007082E0AtanP1_exact hBridge19
private theorem root158SharedFracBridge_95d9487aaf29b144 : q11EdgeS002G007082E0AtanP3 = N3.frac (121183610860806650990812336907338388974727109887115626038412038089) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS002G007082E0AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G007082E0AtanP3_exact : (q11EdgeS002G007082E0AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS002G007082E0AtanP3 := by
  have hBridge1 : q11EdgeS002G007082E0AtanP3 = N3.frac (121183610860806650990812336907338388974727109887115626038412038089) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_95d9487aaf29b144
  have hBridge2 : q11EdgeS002G007082E0AtanP2 = N3.frac (24488523038349291541605151308730476484621041) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_3618eaed9c466f84
  have hBridge3 : q11EdgeS002G007082E0AtanDown = N3.frac (70346200923) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (70346200923 : Int) * (70346200923 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4948587984299086051929 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G007082E0AtanDown * q11EdgeS002G007082E0AtanDown) = N3.frac (4948587984299086051929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G007082E0AtanDown ^ 2) = (q11EdgeS002G007082E0AtanDown * q11EdgeS002G007082E0AtanDown) := pow_two q11EdgeS002G007082E0AtanDown
  have hBridge10 : (q11EdgeS002G007082E0AtanDown ^ 2) = N3.frac (4948587984299086051929) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (24488523038349291541605151308730476484621041 : Int) * (4948587984299086051929 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (121183610860806650990812336907338388974727109887115626038412038089 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G007082E0AtanP2 * (q11EdgeS002G007082E0AtanDown ^ 2)) = N3.frac (121183610860806650990812336907338388974727109887115626038412038089) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (121183610860806650990812336907338388974727109887115626038412038089 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (121183610860806650990812336907338388974727109887115626038412038089 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G007082E0AtanP2 * (q11EdgeS002G007082E0AtanDown ^ 2)) = q11EdgeS002G007082E0AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G007082E0AtanDown ^ 2) 2 q11EdgeS002G007082E0AtanP2 q11EdgeS002G007082E0AtanP3 q11EdgeS002G007082E0AtanP2_exact hBridge19
private theorem root158SharedFracBridge_6ecf7571bec7ca34 : q11EdgeS002G007082E0AtanP4 = N3.frac (599687760599764017371274571227681151000414708332498416888625287585527569948585379923681) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS002G007082E0AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G007082E0AtanP4_exact : (q11EdgeS002G007082E0AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS002G007082E0AtanP4 := by
  have hBridge1 : q11EdgeS002G007082E0AtanP4 = N3.frac (599687760599764017371274571227681151000414708332498416888625287585527569948585379923681) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_6ecf7571bec7ca34
  have hBridge2 : q11EdgeS002G007082E0AtanP3 = N3.frac (121183610860806650990812336907338388974727109887115626038412038089) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_95d9487aaf29b144
  have hBridge3 : q11EdgeS002G007082E0AtanDown = N3.frac (70346200923) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (70346200923 : Int) * (70346200923 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4948587984299086051929 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G007082E0AtanDown * q11EdgeS002G007082E0AtanDown) = N3.frac (4948587984299086051929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G007082E0AtanDown ^ 2) = (q11EdgeS002G007082E0AtanDown * q11EdgeS002G007082E0AtanDown) := pow_two q11EdgeS002G007082E0AtanDown
  have hBridge10 : (q11EdgeS002G007082E0AtanDown ^ 2) = N3.frac (4948587984299086051929) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (121183610860806650990812336907338388974727109887115626038412038089 : Int) * (4948587984299086051929 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (599687760599764017371274571227681151000414708332498416888625287585527569948585379923681 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G007082E0AtanP3 * (q11EdgeS002G007082E0AtanDown ^ 2)) = N3.frac (599687760599764017371274571227681151000414708332498416888625287585527569948585379923681) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (599687760599764017371274571227681151000414708332498416888625287585527569948585379923681 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (599687760599764017371274571227681151000414708332498416888625287585527569948585379923681 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G007082E0AtanP3 * (q11EdgeS002G007082E0AtanDown ^ 2)) = q11EdgeS002G007082E0AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G007082E0AtanDown ^ 2) 3 q11EdgeS002G007082E0AtanP3 q11EdgeS002G007082E0AtanP4 q11EdgeS002G007082E0AtanP3_exact hBridge19
private theorem root158SharedFracBridge_8d0b211e1d1e4134 : q11EdgeS002G007082E0AtanP5 = N3.frac (2967607646435219094306983351026705756507061258681430866270942774936147778320516766702906420449048249622830649) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS002G007082E0AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G007082E0AtanP5_exact : (q11EdgeS002G007082E0AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS002G007082E0AtanP5 := by
  have hBridge1 : q11EdgeS002G007082E0AtanP5 = N3.frac (2967607646435219094306983351026705756507061258681430866270942774936147778320516766702906420449048249622830649) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_8d0b211e1d1e4134
  have hBridge2 : q11EdgeS002G007082E0AtanP4 = N3.frac (599687760599764017371274571227681151000414708332498416888625287585527569948585379923681) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_6ecf7571bec7ca34
  have hBridge3 : q11EdgeS002G007082E0AtanDown = N3.frac (70346200923) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (70346200923 : Int) * (70346200923 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4948587984299086051929 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G007082E0AtanDown * q11EdgeS002G007082E0AtanDown) = N3.frac (4948587984299086051929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G007082E0AtanDown ^ 2) = (q11EdgeS002G007082E0AtanDown * q11EdgeS002G007082E0AtanDown) := pow_two q11EdgeS002G007082E0AtanDown
  have hBridge10 : (q11EdgeS002G007082E0AtanDown ^ 2) = N3.frac (4948587984299086051929) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (599687760599764017371274571227681151000414708332498416888625287585527569948585379923681 : Int) * (4948587984299086051929 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (2967607646435219094306983351026705756507061258681430866270942774936147778320516766702906420449048249622830649 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G007082E0AtanP4 * (q11EdgeS002G007082E0AtanDown ^ 2)) = N3.frac (2967607646435219094306983351026705756507061258681430866270942774936147778320516766702906420449048249622830649) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2967607646435219094306983351026705756507061258681430866270942774936147778320516766702906420449048249622830649 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (2967607646435219094306983351026705756507061258681430866270942774936147778320516766702906420449048249622830649 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G007082E0AtanP4 * (q11EdgeS002G007082E0AtanDown ^ 2)) = q11EdgeS002G007082E0AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G007082E0AtanDown ^ 2) 4 q11EdgeS002G007082E0AtanP4 q11EdgeS002G007082E0AtanP5 q11EdgeS002G007082E0AtanP4_exact hBridge19
private theorem root158SharedFracBridge_bfafe04408b1796c : q11EdgeS002G007082E0AtanP6 = N3.frac (14685467541263415699141522027953200940546984909219318622024276838538171908413545026462522068202832700101423833993642098150786771921) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS002G007082E0AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G007082E0AtanP6_exact : (q11EdgeS002G007082E0AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS002G007082E0AtanP6 := by
  have hBridge1 : q11EdgeS002G007082E0AtanP6 = N3.frac (14685467541263415699141522027953200940546984909219318622024276838538171908413545026462522068202832700101423833993642098150786771921) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_bfafe04408b1796c
  have hBridge2 : q11EdgeS002G007082E0AtanP5 = N3.frac (2967607646435219094306983351026705756507061258681430866270942774936147778320516766702906420449048249622830649) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_8d0b211e1d1e4134
  have hBridge3 : q11EdgeS002G007082E0AtanDown = N3.frac (70346200923) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (70346200923 : Int) * (70346200923 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4948587984299086051929 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G007082E0AtanDown * q11EdgeS002G007082E0AtanDown) = N3.frac (4948587984299086051929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G007082E0AtanDown ^ 2) = (q11EdgeS002G007082E0AtanDown * q11EdgeS002G007082E0AtanDown) := pow_two q11EdgeS002G007082E0AtanDown
  have hBridge10 : (q11EdgeS002G007082E0AtanDown ^ 2) = N3.frac (4948587984299086051929) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2967607646435219094306983351026705756507061258681430866270942774936147778320516766702906420449048249622830649 : Int) * (4948587984299086051929 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (14685467541263415699141522027953200940546984909219318622024276838538171908413545026462522068202832700101423833993642098150786771921 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G007082E0AtanP5 * (q11EdgeS002G007082E0AtanDown ^ 2)) = N3.frac (14685467541263415699141522027953200940546984909219318622024276838538171908413545026462522068202832700101423833993642098150786771921) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (14685467541263415699141522027953200940546984909219318622024276838538171908413545026462522068202832700101423833993642098150786771921 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (14685467541263415699141522027953200940546984909219318622024276838538171908413545026462522068202832700101423833993642098150786771921 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G007082E0AtanP5 * (q11EdgeS002G007082E0AtanDown ^ 2)) = q11EdgeS002G007082E0AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G007082E0AtanDown ^ 2) 5 q11EdgeS002G007082E0AtanP5 q11EdgeS002G007082E0AtanP6 q11EdgeS002G007082E0AtanP5_exact hBridge19
def q11EdgeS002G007082E0AtanSeries : QI := ⟨((1097617746743620533821607742937077888156246454374685663894039008503145481509412277984407784606551118739114182623469889914771111272521291552695423569929116448053 : Rat) / (5005 * 2 ^ 520)), ((1097617746759245680777414019606638993924522188363205167225376207372344762810296293574933130802919557589692551059968375803843649883376305292200677663522424752843 : Rat) / (5005 * 2 ^ 520))⟩
def q11EdgeS002G007082E0AtanShifted : QI := ⟨((1097617746743620533821607742937077888156246454374685663894039008503145481509412277984407784606551118739114182623469889914771111272521291552695423569929116448053 : Rat) / (5005 * 2 ^ 520)), ((1097617746759245680777414019606638993924522188363205167225376207372344762810296293574933130802919557589692551059968375803843649883376305292200677663522424752843 : Rat) / (5005 * 2 ^ 520))⟩
def q11EdgeS002G007082E0AtanPositive : QI := ⟨((493761780212802312981153338417193369501774405856124012668628706494182076317196126638376061598305797103071643904443386249560064208451702688230273668693499276746964840211968673 : Rat) / (95462799072265625 * 2 ^ 520)), ((493761780213100339009628185398088323416931471585971452166813311292732536946391001203950411102369052607732477185774924183066571294388075788047449399750471071075555853719670111 : Rat) / (95462799072265625 * 2 ^ 520))⟩
def q11EdgeS002G007082E0AtanValue : QI := ⟨((828429187343 : Rat) / 549755813888), ((51776824209 : Rat) / 34359738368)⟩
private theorem root158SharedFracBridge_cb0d254f090b7fa9 : q11EdgeS002G007082E0AtanSeries.lo = N3.frac (1097617746743620533821607742937077888156246454374685663894039008503145481509412277984407784606551118739114182623469889914771111272521291552695423569929116448053) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G007082E0AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_be20c33aa021309a : q11EdgeS002G007082E0AtanSeries.hi = N3.frac (1097617746759245680777414019606638993924522188363205167225376207372344762810296293574933130802919557589692551059968375803843649883376305292200677663522424752843) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G007082E0AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G007082E0AtanSeries_exact : atser q11EdgeS002G007082E0AtanRatio = q11EdgeS002G007082E0AtanSeries := by
  refine q11Atser082_exact q11EdgeS002G007082E0AtanRatio q11EdgeS002G007082E0AtanDown q11EdgeS002G007082E0AtanUp q11EdgeS002G007082E0AtanH0 q11EdgeS002G007082E0AtanP6 q11EdgeS002G007082E0AtanSeries
    q11EdgeS002G007082E0AtanDown_exact q11EdgeS002G007082E0AtanUp_exact q11EdgeS002G007082E0AtanH0_exact q11EdgeS002G007082E0AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G007082E0AtanDown = N3.frac (70346200923) (1099511627776) := rfl
  have hBridge5 : q11EdgeS002G007082E0AtanUp = N3.frac (17586550231) (274877906944) := rfl
  have hBridge6 : q11EdgeS002G007082E0AtanH0 = N3.frac (992813026243721281033918064991324632187605827379782441790570829174065475347988807272106326287395546753565591195498022526517) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_65d90d788dae0bda
  have hBridge7 : q11EdgeS002G007082E0AtanP6 = N3.frac (14685467541263415699141522027953200940546984909219318622024276838538171908413545026462522068202832700101423833993642098150786771921) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_bfafe04408b1796c
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (70346200923 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 70346200923 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS002G007082E0AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (70346200923 : Int) * (992813026243721281033918064991324632187605827379782441790570829174065475347988807272106326287395546753565591195498022526517 : Int) * (((385 * 2 ^ 440 : Nat) : Int) : Int) = (69840624623112489202822949377799094827788392563183830278227047435941520069587123980318715162432523774301765444897783665699544977375191 : Int) * 1099511627776 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS002G007082E0AtanDown * q11EdgeS002G007082E0AtanH0) = N3.frac (69840624623112489202822949377799094827788392563183830278227047435941520069587123980318715162432523774301765444897783665699544977375191) (((385 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (70346200923 : Int) * (14685467541263415699141522027953200940546984909219318622024276838538171908413545026462522068202832700101423833993642098150786771921 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (1033066850305911034041082027190426295804710777945791102858075271467581470674373592606239929339117978639089363504497744541066533008085240683083 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS002G007082E0AtanDown * q11EdgeS002G007082E0AtanP6) = N3.frac (1033066850305911034041082027190426295804710777945791102858075271467581470674373592606239929339117978639089363504497744541066533008085240683083) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1033066850305911034041082027190426295804710777945791102858075271467581470674373592606239929339117978639089363504497744541066533008085240683083 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (1033066850305911034041082027190426295804710777945791102858075271467581470674373592606239929339117978639089363504497744541066533008085240683083 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS002G007082E0AtanDown * q11EdgeS002G007082E0AtanP6) / (13 : Rat)) = N3.frac (1033066850305911034041082027190426295804710777945791102858075271467581470674373592606239929339117978639089363504497744541066533008085240683083) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : ((69840624623112489202822949377799094827788392563183830278227047435941520069587123980318715162432523774301765444897783665699544977375191 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (1033066850305911034041082027190426295804710777945791102858075271467581470674373592606239929339117978639089363504497744541066533008085240683083 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (1097617746743620533821607742937077888156246454374685663894039008503145481509412277984407784606551118739114182623469889914771111272521291552695423569929116448053 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS002G007082E0AtanDown * q11EdgeS002G007082E0AtanH0) - ((q11EdgeS002G007082E0AtanDown * q11EdgeS002G007082E0AtanP6) / (13 : Rat))) = N3.frac (1097617746743620533821607742937077888156246454374685663894039008503145481509412277984407784606551118739114182623469889914771111272521291552695423569929116448053) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt37 : ((69840624623112489202822949377799094827788392563183830278227047435941520069587123980318715162432523774301765444897783665699544977375191 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (1033066850305911034041082027190426295804710777945791102858075271467581470674373592606239929339117978639089363504497744541066533008085240683083 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (1097617746743621329283082478488574099789407391002933433521338026762294682227371308022140203874217425543859773744313442013581009735784588173925839795564442421963 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS002G007082E0AtanDown * q11EdgeS002G007082E0AtanH0) + ((q11EdgeS002G007082E0AtanDown * q11EdgeS002G007082E0AtanP6) / (13 : Rat))) = N3.frac (1097617746743621329283082478488574099789407391002933433521338026762294682227371308022140203874217425543859773744313442013581009735784588173925839795564442421963) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((17586550231 : Int) * 1099511627776 - (70346200923 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS002G007082E0AtanUp - q11EdgeS002G007082E0AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt47 : ((1097617746743621329283082478488574099789407391002933433521338026762294682227371308022140203874217425543859773744313442013581009735784588173925839795564442421963 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 520 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (1097617746759245680777414019606638993924522188363205167225376207372344762810296293574933130802919557589692551059968375803843649883376305292200677663522424752843 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS002G007082E0AtanDown * q11EdgeS002G007082E0AtanH0) + ((q11EdgeS002G007082E0AtanDown * q11EdgeS002G007082E0AtanP6) / (13 : Rat))) + (q11EdgeS002G007082E0AtanUp - q11EdgeS002G007082E0AtanDown)) = N3.frac (1097617746759245680777414019606638993924522188363205167225376207372344762810296293574933130802919557589692551059968375803843649883376305292200677663522424752843) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS002G007082E0AtanSeries.lo = N3.frac (1097617746743620533821607742937077888156246454374685663894039008503145481509412277984407784606551118739114182623469889914771111272521291552695423569929116448053) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_cb0d254f090b7fa9
  have hBridge52 : q11EdgeS002G007082E0AtanSeries.hi = N3.frac (1097617746759245680777414019606638993924522188363205167225376207372344762810296293574933130802919557589692551059968375803843649883376305292200677663522424752843) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_be20c33aa021309a
  have hInt53 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt54 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (1097617746743620533821607742937077888156246454374685663894039008503145481509412277984407784606551118739114182623469889914771111272521291552695423569929116448053 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (1097617746743620533821607742937077888156246454374685663894039008503145481509412277984407784606551118739114182623469889914771111272521291552695423569929116448053 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS002G007082E0AtanDown * q11EdgeS002G007082E0AtanH0) - ((q11EdgeS002G007082E0AtanDown * q11EdgeS002G007082E0AtanP6) / (13 : Rat))) = q11EdgeS002G007082E0AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt58 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (1097617746759245680777414019606638993924522188363205167225376207372344762810296293574933130802919557589692551059968375803843649883376305292200677663522424752843 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (1097617746759245680777414019606638993924522188363205167225376207372344762810296293574933130802919557589692551059968375803843649883376305292200677663522424752843 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS002G007082E0AtanDown * q11EdgeS002G007082E0AtanH0) + ((q11EdgeS002G007082E0AtanDown * q11EdgeS002G007082E0AtanP6) / (13 : Rat))) + (q11EdgeS002G007082E0AtanUp - q11EdgeS002G007082E0AtanDown)) = q11EdgeS002G007082E0AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_63112cb0f6c72bf0 : q11EdgeS002G007082E0AtanShifted.lo = N3.frac (1097617746743620533821607742937077888156246454374685663894039008503145481509412277984407784606551118739114182623469889914771111272521291552695423569929116448053) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G007082E0AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_0fdfcc387e6064b0 : q11EdgeS002G007082E0AtanShifted.hi = N3.frac (1097617746759245680777414019606638993924522188363205167225376207372344762810296293574933130802919557589692551059968375803843649883376305292200677663522424752843) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G007082E0AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G007082E0AtanShifted_exact : atanS q11EdgeS002G007082E0AtanReduced = q11EdgeS002G007082E0AtanShifted := by
  refine q11AtanS082_exact q11EdgeS002G007082E0AtanReduced q11EdgeS002G007082E0AtanRatio q11EdgeS002G007082E0AtanIndex q11EdgeS002G007082E0AtanSeries q11EdgeS002G007082E0AtanShifted
    q11EdgeS002G007082E0AtanIndex_exact q11EdgeS002G007082E0AtanRatio_exact q11EdgeS002G007082E0AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G007082E0AtanSeries.lo = N3.frac (1097617746743620533821607742937077888156246454374685663894039008503145481509412277984407784606551118739114182623469889914771111272521291552695423569929116448053) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_cb0d254f090b7fa9
  have hBridge5 : q11EdgeS002G007082E0AtanSeries.hi = N3.frac (1097617746759245680777414019606638993924522188363205167225376207372344762810296293574933130802919557589692551059968375803843649883376305292200677663522424752843) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_be20c33aa021309a
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt8 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt9 : ((0 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (1097617746743620533821607742937077888156246454374685663894039008503145481509412277984407784606551118739114182623469889914771111272521291552695423569929116448053 : Int) * 1) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (1097617746743620533821607742937077888156246454374685663894039008503145481509412277984407784606551118739114182623469889914771111272521291552695423569929116448053 : Int) * 1 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS002G007082E0AtanSeries.lo) = N3.frac (1097617746743620533821607742937077888156246454374685663894039008503145481509412277984407784606551118739114182623469889914771111272521291552695423569929116448053) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt13 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt14 : ((0 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (1097617746759245680777414019606638993924522188363205167225376207372344762810296293574933130802919557589692551059968375803843649883376305292200677663522424752843 : Int) * 1) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (1097617746759245680777414019606638993924522188363205167225376207372344762810296293574933130802919557589692551059968375803843649883376305292200677663522424752843 : Int) * 1 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS002G007082E0AtanSeries.hi) = N3.frac (1097617746759245680777414019606638993924522188363205167225376207372344762810296293574933130802919557589692551059968375803843649883376305292200677663522424752843) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS002G007082E0AtanShifted.lo = N3.frac (1097617746743620533821607742937077888156246454374685663894039008503145481509412277984407784606551118739114182623469889914771111272521291552695423569929116448053) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_63112cb0f6c72bf0
  have hBridge17 : q11EdgeS002G007082E0AtanShifted.hi = N3.frac (1097617746759245680777414019606638993924522188363205167225376207372344762810296293574933130802919557589692551059968375803843649883376305292200677663522424752843) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0fdfcc387e6064b0
  have hInt18 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt19 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt20 : (1097617746743620533821607742937077888156246454374685663894039008503145481509412277984407784606551118739114182623469889914771111272521291552695423569929116448053 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (1097617746743620533821607742937077888156246454374685663894039008503145481509412277984407784606551118739114182623469889914771111272521291552695423569929116448053 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS002G007082E0AtanSeries.lo) = q11EdgeS002G007082E0AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt23 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt24 : (1097617746759245680777414019606638993924522188363205167225376207372344762810296293574933130802919557589692551059968375803843649883376305292200677663522424752843 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (1097617746759245680777414019606638993924522188363205167225376207372344762810296293574933130802919557589692551059968375803843649883376305292200677663522424752843 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS002G007082E0AtanSeries.hi) = q11EdgeS002G007082E0AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS002G007082E0AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_fc6cc540748b0cbf : q11EdgeS002G007082E0AtanPositive.lo = N3.frac (493761780212802312981153338417193369501774405856124012668628706494182076317196126638376061598305797103071643904443386249560064208451702688230273668693499276746964840211968673) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G007082E0AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_63b71905522b1cca : q11EdgeS002G007082E0AtanPositive.hi = N3.frac (493761780213100339009628185398088323416931471585971452166813311292732536946391001203950411102369052607732477185774924183066571294388075788047449399750471071075555853719670111) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G007082E0AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G007082E0AtanPositive_exact : atanP q11EdgeS002G007082E0AtanMagnitude = q11EdgeS002G007082E0AtanPositive := by
  refine q11AtanP082_exact q11EdgeS002G007082E0AtanMagnitude q11EdgeS002G007082E0AtanReduced q11EdgeS002G007082E0AtanShifted q11EdgeS002G007082E0AtanPositive
    q11EdgeS002G007082E0AtanReduced_exact q11EdgeS002G007082E0AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G007082E0AtanMagnitude = N3.frac (3007151833117309471849) (192396061775000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (192396061775000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 192396061774999999999 rfl
  have hInt7 : (1 : Int) * 192396061775000000000 < (3007151833117309471849 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2814755771342309471848 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS002G007082E0AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS002G007082E0AtanShifted.lo = N3.frac (1097617746743620533821607742937077888156246454374685663894039008503145481509412277984407784606551118739114182623469889914771111272521291552695423569929116448053) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_63112cb0f6c72bf0
  have hBridge24 : q11EdgeS002G007082E0AtanShifted.hi = N3.frac (1097617746759245680777414019606638993924522188363205167225376207372344762810296293574933130802919557589692551059968375803843649883376305292200677663522424752843) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0fdfcc387e6064b0
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt33 : ((157079632679489661923 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) - (1097617746759245680777414019606638993924522188363205167225376207372344762810296293574933130802919557589692551059968375803843649883376305292200677663522424752843 : Int) * 100000000000000000000) * (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) = (493761780212802312981153338417193369501774405856124012668628706494182076317196126638376061598305797103071643904443386249560064208451702688230273668693499276746964840211968673 : Int) * 100000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G007082E0AtanShifted.hi) = N3.frac (493761780212802312981153338417193369501774405856124012668628706494182076317196126638376061598305797103071643904443386249560064208451702688230273668693499276746964840211968673) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt42 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt43 : ((314159265358979323847 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) - (1097617746743620533821607742937077888156246454374685663894039008503145481509412277984407784606551118739114182623469889914771111272521291552695423569929116448053 : Int) * 200000000000000000000) * (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) = (493761780213100339009628185398088323416931471585971452166813311292732536946391001203950411102369052607732477185774924183066571294388075788047449399750471071075555853719670111 : Int) * 200000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G007082E0AtanShifted.lo) = N3.frac (493761780213100339009628185398088323416931471585971452166813311292732536946391001203950411102369052607732477185774924183066571294388075788047449399750471071075555853719670111) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS002G007082E0AtanPositive.lo = N3.frac (493761780212802312981153338417193369501774405856124012668628706494182076317196126638376061598305797103071643904443386249560064208451702688230273668693499276746964840211968673) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_fc6cc540748b0cbf
  have hBridge46 : q11EdgeS002G007082E0AtanPositive.hi = N3.frac (493761780213100339009628185398088323416931471585971452166813311292732536946391001203950411102369052607732477185774924183066571294388075788047449399750471071075555853719670111) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_63b71905522b1cca
  have hInt47 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt48 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt49 : (493761780212802312981153338417193369501774405856124012668628706494182076317196126638376061598305797103071643904443386249560064208451702688230273668693499276746964840211968673 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) = (493761780212802312981153338417193369501774405856124012668628706494182076317196126638376061598305797103071643904443386249560064208451702688230273668693499276746964840211968673 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G007082E0AtanShifted.hi) = q11EdgeS002G007082E0AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt52 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt53 : (493761780213100339009628185398088323416931471585971452166813311292732536946391001203950411102369052607732477185774924183066571294388075788047449399750471071075555853719670111 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) = (493761780213100339009628185398088323416931471585971452166813311292732536946391001203950411102369052607732477185774924183066571294388075788047449399750471071075555853719670111 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G007082E0AtanShifted.lo) = q11EdgeS002G007082E0AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS002G007082E0AtanValue_exact : atanI q11EdgeS002G007082E0AtanArgument = q11EdgeS002G007082E0AtanValue := by
  refine q11AtanI082_exact q11EdgeS002G007082E0AtanArgument q11EdgeS002G007082E0AtanMagnitude q11EdgeS002G007082E0AtanPositive q11EdgeS002G007082E0AtanValue
    q11EdgeS002G007082E0AtanMagnitude_exact q11EdgeS002G007082E0AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G007082E0AtanArgument = N3.frac (3007151833117309471849) (192396061775000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (192396061775000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 192396061774999999999 rfl
  have hInt7 : (0 : Int) * 192396061775000000000 ≤ (3007151833117309471849 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3007151833117309471849 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS002G007082E0AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G007082E0AtanPositive.lo = N3.frac (493761780212802312981153338417193369501774405856124012668628706494182076317196126638376061598305797103071643904443386249560064208451702688230273668693499276746964840211968673) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_fc6cc540748b0cbf
  have hBridge10 : q11EdgeS002G007082E0AtanPositive.hi = N3.frac (493761780213100339009628185398088323416931471585971452166813311292732536946391001203950411102369052607732477185774924183066571294388075788047449399750471071075555853719670111) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_63b71905522b1cca
  have hInt11 : 0 < ((95462799072265625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt12 : (1656858374686 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) ≤ (493761780212802312981153338417193369501774405856124012668628706494182076317196126638376061598305797103071643904443386249560064208451702688230273668693499276746964840211968673 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 783242729093469860337215163587940989233370390158489236364034488236775401891895837793821049361962595135594059920576009283971226728705859624722015846823928901416527748661248 rfl
  have hInt13 : (493761780212802312981153338417193369501774405856124012668628706494182076317196126638376061598305797103071643904443386249560064208451702688230273668693499276746964840211968673 : Int) * 1099511627776 < ((1656858374686 : Int)+1) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 326883157121310331327983073488854734147652498418752296190913431458186217618216027106021515192461043535668163021248187098738676153514421985013463595849713671098583472251338751 rfl
  have hBridge14 : (rdn q11EdgeS002G007082E0AtanPositive.lo) = N3.frac (1656858374686) 1099511627776 := root129_rdn_cert (1656858374686 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((95462799072265625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt16 : ((1656858374688 : Int)-1) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) < (493761780213100339009628185398088323416931471585971452166813311292732536946391001203950411102369052607732477185774924183066571294388075788047449399750471071075555853719670111 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 799926566685199308346879029994805184731172375879122806564100222471464292577848458906870806964112413726462973982670447241227992127394072480390979698876607319828135344603135 rfl
  have hInt17 : (493761780213100339009628185398088323416931471585971452166813311292732536946391001203950411102369052607732477185774924183066571294388075788047449399750471071075555853719670111 : Int) * 1099511627776 ≤ (1656858374688 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 326866473283718601879973409622447869952154696433031662620713365723951528727530074484908465434858893717077294107186092660781419388115733772157794631997660992680171864655396864 rfl
  have hBridge18 : (rup q11EdgeS002G007082E0AtanPositive.hi) = N3.frac (1656858374688) 1099511627776 := root129_rup_cert (1656858374688 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS002G007082E0AtanValue.lo = N3.frac (828429187343) (549755813888) := rfl
  have hBridge20 : q11EdgeS002G007082E0AtanValue.hi = N3.frac (51776824209) (34359738368) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1656858374686 : Int) * 549755813888 = (828429187343 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS002G007082E0AtanPositive.lo) = q11EdgeS002G007082E0AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1656858374688 : Int) * 34359738368 = (51776824209 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS002G007082E0AtanPositive.hi) = q11EdgeS002G007082E0AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS002G007082E0 : EV := ⟨⟨((-9283444457 : Rat) / 137438953472), ((-4641722209 : Rat) / 68719476736)⟩, ⟨((1924991961929 : Rat) / 2199023255552), ((481247990547 : Rat) / 549755813888)⟩, ⟨((828429187343 : Rat) / 549755813888), ((51776824209 : Rat) / 34359738368)⟩⟩
theorem q11EdgeS002G007082E0AtU_exact : edge q11EdgeS002G007082E0U q11EdgeS002G007082Y = q11EdgeS002G007082E0 := by
  refine q11Edge082_exact q11EdgeS002G007082E0U q11EdgeS002G007082Y q11EdgeS002G007082E0LogArgument q11EdgeS002G007082E0AtanArgument q11EdgeS002G007082E0LogValue q11EdgeS002G007082E0AtanValue q11EdgeS002G007082E0
    q11EdgeS002G007082E0LogArgument_exact q11EdgeS002G007082E0AtanArgument_exact q11EdgeS002G007082E0LogValue_exact q11EdgeS002G007082E0AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G007082E0U = N3.frac (3007151833117309471849) (1255646916662387005000) := rfl
  have hBridge5 : q11EdgeS002G007082Y = N3.frac (38479212355000000) (251129383332477401) := rfl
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
  have hInt17 : 0 < (1255646916662387005000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1255646916662387004999 rfl
  have hInt18 : (0 : Int) * 1255646916662387005000 ≤ (3007151833117309471849 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3007151833117309471849 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS002G007082E0U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (251129383332477401 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 251129383332477400 rfl
  have hInt22 : (0 : Int) * 251129383332477401 ≤ (38479212355000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 38479212355000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS002G007082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS002G007082E0LogValue.lo = N3.frac (1924991961929) (1099511627776) := rfl
  have hBridge25 : q11EdgeS002G007082E0LogValue.hi = N3.frac (481247990547) (274877906944) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1924991961929 : Int) * (2199023255552 : Int) = (1924991961929 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G007082E0LogValue.lo) = N3.frac (1924991961929) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (481247990547 : Int) * (549755813888 : Int) = (481247990547 : Int) * 2 * 274877906944 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G007082E0LogValue.hi) = N3.frac (481247990547) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS002G007082E0AtanValue.lo = N3.frac (828429187343) (549755813888) := rfl
  have hBridge37 : q11EdgeS002G007082E0AtanValue.hi = N3.frac (51776824209) (34359738368) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1924991961929 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-274031293623 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G007082E0LogValue.lo) - (1 : Rat)) = N3.frac (-274031293623) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (1255646916662387005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (2761196770502753105802438901760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3007151833117309471849 : Int) * (-274031293623 : Int) * (2761196770502753105802438901760000 : Int) = (-824053706949912127284012371718927 : Int) * 1255646916662387005000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS002G007082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G007082E0LogValue.lo) - (1 : Rat))) = N3.frac (-824053706949912127284012371718927) (2761196770502753105802438901760000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (251129383332477401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (2157184976955275863908155392 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (38479212355000000 : Int) * (828429187343 : Int) * (2157184976955275863908155392 : Int) = (498082853450802737855703125 : Int) * 251129383332477401 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS002G007082Y * q11EdgeS002G007082E0AtanValue.lo) = N3.frac (498082853450802737855703125) (2157184976955275863908155392) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (2761196770502753105802438901760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2157184976955275863908155392 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (2761196770502753105802438901760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-824053706949912127284012371718927 : Int) * 2157184976955275863908155392 + (498082853450802737855703125 : Int) * 2761196770502753105802438901760000) * (2761196770502753105802438901760000 : Int) = (-186507654532884622828712371718927 : Int) * 2761196770502753105802438901760000 * 2157184976955275863908155392 := rfl
  have hBridge57 : ((q11EdgeS002G007082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G007082E0LogValue.lo) - (1 : Rat))) + (q11EdgeS002G007082Y * q11EdgeS002G007082E0AtanValue.lo)) = N3.frac (-186507654532884622828712371718927) (2761196770502753105802438901760000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((481247990547 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-68507823341 : Int) * 549755813888 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G007082E0LogValue.hi) - (1 : Rat)) = N3.frac (-68507823341) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (1255646916662387005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (690299192625688276450609725440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (3007151833117309471849 : Int) * (-68507823341 : Int) * (690299192625688276450609725440000 : Int) = (-206013426542764950626657304627509 : Int) * 1255646916662387005000 * 549755813888 := rfl
  have hBridge67 : (q11EdgeS002G007082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G007082E0LogValue.hi) - (1 : Rat))) = N3.frac (-206013426542764950626657304627509) (690299192625688276450609725440000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (251129383332477401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (134824061059704741494259712 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (38479212355000000 : Int) * (51776824209 : Int) * (134824061059704741494259712 : Int) = (31130178340712748471796875 : Int) * 251129383332477401 * 34359738368 := rfl
  have hBridge72 : (q11EdgeS002G007082Y * q11EdgeS002G007082E0AtanValue.hi) = N3.frac (31130178340712748471796875) (134824061059704741494259712) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (690299192625688276450609725440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (134824061059704741494259712 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (690299192625688276450609725440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-206013426542764950626657304627509 : Int) * 134824061059704741494259712 + (31130178340712748471796875 : Int) * 690299192625688276450609725440000) * (690299192625688276450609725440000 : Int) = (-46626913438315678451057304627509 : Int) * 690299192625688276450609725440000 * 134824061059704741494259712 := rfl
  have hBridge77 : ((q11EdgeS002G007082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G007082E0LogValue.hi) - (1 : Rat))) + (q11EdgeS002G007082Y * q11EdgeS002G007082E0AtanValue.hi)) = N3.frac (-46626913438315678451057304627509) (690299192625688276450609725440000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (2761196770502753105802438901760000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-74267555656 : Int) * 2761196770502753105802438901760000 ≤ (-186507654532884622828712371718927 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2344838819212138218213303436443648 rfl
  have hInt80 : (-186507654532884622828712371718927 : Int) * 1099511627776 < ((-74267555656 : Int)+1) * 2761196770502753105802438901760000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 416357951290614887589135465316351 rfl
  have hBridge81 : (rdn ((q11EdgeS002G007082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G007082E0LogValue.lo) - (1 : Rat))) + (q11EdgeS002G007082Y * q11EdgeS002G007082E0AtanValue.lo))) = N3.frac (-74267555656) 1099511627776 := root129_rdn_cert (-74267555656 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (690299192625688276450609725440000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-74267555344 : Int)-1) * 690299192625688276450609725440000 < (-46626913438315678451057304627509 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 203999358549494583862936538710015 rfl
  have hInt84 : (-46626913438315678451057304627509 : Int) * 1099511627776 ≤ (-74267555344 : Int) * 690299192625688276450609725440000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 486299834076193692587673186729984 rfl
  have hBridge85 : (rup ((q11EdgeS002G007082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G007082E0LogValue.hi) - (1 : Rat))) + (q11EdgeS002G007082Y * q11EdgeS002G007082E0AtanValue.hi))) = N3.frac (-74267555344) 1099511627776 := root129_rup_cert (-74267555344 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS002G007082E0.g.lo = N3.frac (-9283444457) (137438953472) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-74267555656 : Int) * 137438953472 = (-9283444457 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS002G007082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G007082E0LogValue.lo) - (1 : Rat))) + (q11EdgeS002G007082Y * q11EdgeS002G007082E0AtanValue.lo))) = q11EdgeS002G007082E0.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS002G007082E0.g.hi = N3.frac (-4641722209) (68719476736) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-74267555344 : Int) * 68719476736 = (-4641722209 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS002G007082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G007082E0LogValue.hi) - (1 : Rat))) + (q11EdgeS002G007082Y * q11EdgeS002G007082E0AtanValue.hi))) = q11EdgeS002G007082E0.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS002G007082E0.l.lo = N3.frac (1924991961929) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1924991961929 : Int) * 2199023255552 = (1924991961929 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G007082E0LogValue.lo) = q11EdgeS002G007082E0.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS002G007082E0.l.hi = N3.frac (481247990547) (549755813888) := rfl
  have hInt102 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (481247990547 : Int) * 549755813888 = (481247990547 : Int) * 549755813888 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G007082E0LogValue.hi) = q11EdgeS002G007082E0.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS002G007082E0.a.lo = N3.frac (828429187343) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (828429187343 : Int) * 549755813888 = (828429187343 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS002G007082E0AtanValue.lo = q11EdgeS002G007082E0.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS002G007082E0.a.hi = N3.frac (51776824209) (34359738368) := rfl
  have hInt112 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (51776824209 : Int) * 34359738368 = (51776824209 : Int) * 34359738368 := rfl
  have hBridge115 : q11EdgeS002G007082E0AtanValue.hi = q11EdgeS002G007082E0.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS002G007082E0_exact : edge (q11EdgeS002G007082X) q11EdgeS002G007082Y = q11EdgeS002G007082E0 := by
  rw [q11EdgeS002G007082E0U_exact]
  exact q11EdgeS002G007082E0AtU_exact

end Li2Lean.P0.Q11Data
end
