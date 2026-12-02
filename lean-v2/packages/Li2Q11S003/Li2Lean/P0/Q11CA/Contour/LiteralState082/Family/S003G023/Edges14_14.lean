/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S003G023.Coordinates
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
def q11EdgeS003G023082E0U : Rat := ((12015822690534566044369 : Rat) / 5107705122938974405000)
def q11EdgeS003G023082E0LogArgument : Rat := ((147204077106386716097053414721012319676608161 : Rat) / 26088651622897043640572477753245104025000000)
def q11EdgeS003G023082E0AtanArgument : Rat := ((12015822690534566044369 : Rat) / 1680500573050000000000)
theorem q11EdgeS003G023082E0U_exact : q11EdgeS003G023082X = q11EdgeS003G023082E0U := by
  have hBridge1 : q11EdgeS003G023082X = N3.frac (12015822690534566044369) (5107705122938974405000) := rfl
  have hBridge2 : q11EdgeS003G023082E0U = N3.frac (12015822690534566044369) (5107705122938974405000) := rfl
  have hInt3 : (5107705122938974405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5107705122938974405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (12015822690534566044369 : Int) * 5107705122938974405000 = (12015822690534566044369 : Int) * 5107705122938974405000 := rfl
  have hBridge6 : q11EdgeS003G023082X = q11EdgeS003G023082E0U := by simpa only [hBridge1, hBridge2] using N3.eq hInt3 hInt4 hInt5
  exact hBridge6
theorem q11EdgeS003G023082E0LogArgument_exact : q11EdgeS003G023082E0U ^ 2 + q11EdgeS003G023082Y ^ 2 = q11EdgeS003G023082E0LogArgument := by
  have hBridge1 : q11EdgeS003G023082E0U = N3.frac (12015822690534566044369) (5107705122938974405000) := rfl
  have hInt2 : (5107705122938974405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5107705122938974405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (26088651622897043640572477753245104025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (12015822690534566044369 : Int) * (12015822690534566044369 : Int) * (26088651622897043640572477753245104025000000 : Int) = (144379994930365337710750914721012319676608161 : Int) * 5107705122938974405000 * 5107705122938974405000 := rfl
  have hBridge6 : (q11EdgeS003G023082E0U * q11EdgeS003G023082E0U) = N3.frac (144379994930365337710750914721012319676608161) (26088651622897043640572477753245104025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G023082E0U ^ 2) = (q11EdgeS003G023082E0U * q11EdgeS003G023082E0U) := pow_two q11EdgeS003G023082E0U
  have hBridge8 : (q11EdgeS003G023082E0U ^ 2) = N3.frac (144379994930365337710750914721012319676608161) (26088651622897043640572477753245104025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G023082Y = N3.frac (336100114610000000) (1021541024587794881) := rfl
  have hInt10 : (1021541024587794881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1021541024587794881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1043546064915881745622899110129804161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (336100114610000000 : Int) * (336100114610000000 : Int) * (1043546064915881745622899110129804161 : Int) = (112963287040855135452100000000000000 : Int) * 1021541024587794881 * 1021541024587794881 := rfl
  have hBridge14 : (q11EdgeS003G023082Y * q11EdgeS003G023082Y) = N3.frac (112963287040855135452100000000000000) (1043546064915881745622899110129804161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS003G023082Y ^ 2) = (q11EdgeS003G023082Y * q11EdgeS003G023082Y) := pow_two q11EdgeS003G023082Y
  have hBridge16 : (q11EdgeS003G023082Y ^ 2) = N3.frac (112963287040855135452100000000000000) (1043546064915881745622899110129804161) := hBridge15.trans hBridge14
  have hInt17 : (26088651622897043640572477753245104025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1043546064915881745622899110129804161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (26088651622897043640572477753245104025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((144379994930365337710750914721012319676608161 : Int) * 1043546064915881745622899110129804161 + (112963287040855135452100000000000000 : Int) * 26088651622897043640572477753245104025000000) * (26088651622897043640572477753245104025000000 : Int) = (147204077106386716097053414721012319676608161 : Int) * 26088651622897043640572477753245104025000000 * 1043546064915881745622899110129804161 := rfl
  have hBridge21 : ((q11EdgeS003G023082E0U ^ 2) + (q11EdgeS003G023082Y ^ 2)) = N3.frac (147204077106386716097053414721012319676608161) (26088651622897043640572477753245104025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS003G023082E0LogArgument = N3.frac (147204077106386716097053414721012319676608161) (26088651622897043640572477753245104025000000) := rfl
  have hInt23 : (26088651622897043640572477753245104025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (26088651622897043640572477753245104025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (147204077106386716097053414721012319676608161 : Int) * 26088651622897043640572477753245104025000000 = (147204077106386716097053414721012319676608161 : Int) * 26088651622897043640572477753245104025000000 := rfl
  have hBridge26 : ((q11EdgeS003G023082E0U ^ 2) + (q11EdgeS003G023082Y ^ 2)) = q11EdgeS003G023082E0LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS003G023082E0AtanArgument_exact : q11EdgeS003G023082E0U / q11EdgeS003G023082Y = q11EdgeS003G023082E0AtanArgument := by
  have hBridge1 : q11EdgeS003G023082E0U = N3.frac (12015822690534566044369) (5107705122938974405000) := rfl
  have hBridge2 : q11EdgeS003G023082Y = N3.frac (336100114610000000) (1021541024587794881) := rfl
  have hInt3 : (5107705122938974405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1021541024587794881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1680500573050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (336100114610000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (12015822690534566044369 : Int) * 1021541024587794881 * (1680500573050000000000 : Int) = (12015822690534566044369 : Int) * 5107705122938974405000 * (336100114610000000 : Int) := rfl
  have hBridge8 : (q11EdgeS003G023082E0U / q11EdgeS003G023082Y) = N3.frac (12015822690534566044369) (1680500573050000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS003G023082E0AtanArgument = N3.frac (12015822690534566044369) (1680500573050000000000) := rfl
  have hInt10 : (1680500573050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1680500573050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (12015822690534566044369 : Int) * 1680500573050000000000 = (12015822690534566044369 : Int) * 1680500573050000000000 := rfl
  have hBridge13 : (q11EdgeS003G023082E0U / q11EdgeS003G023082Y) = q11EdgeS003G023082E0AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS003G023082E0LogK : Int := 3
def q11EdgeS003G023082E0LogDown : Rat := ((775493290981 : Rat) / 1099511627776)
def q11EdgeS003G023082E0LogUp : Rat := ((387746645491 : Rat) / 549755813888)
def q11EdgeS003G023082E0LogY : Rat := ((-324018336795 : Rat) / 1875004918757)
theorem q11EdgeS003G023082E0LogK_exact : logRed q11EdgeS003G023082E0LogArgument = q11EdgeS003G023082E0LogK := by
  have hBridge1 : q11EdgeS003G023082E0LogArgument = N3.frac (147204077106386716097053414721012319676608161) (26088651622897043640572477753245104025000000) := rfl
  have hInt2 : (26088651622897043640572477753245104025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (11497645044855319453145688987882883734241441 : Int) * 147204077106386716097053414721012319676608161 + (-64874959894029280146398753102399031843407725 : Int) * 26088651622897043640572477753245104025000000 = 1 := rfl
  have hBridge4 : q11EdgeS003G023082E0LogArgument.num = (147204077106386716097053414721012319676608161 : Int) ∧ q11EdgeS003G023082E0LogArgument.den = (26088651622897043640572477753245104025000000 : Nat) := N3.canonical hInt2 (11497645044855319453145688987882883734241441) (-64874959894029280146398753102399031843407725) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 146 ≤ 147204077106386716097053414721012319676608161 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (147204077106386716097053414721012319676608161 : Nat) < 2 ^ (146 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 147204077106386716097053414721012319676608161 = 146 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 26088651622897043640572477753245104025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (26088651622897043640572477753245104025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 26088651622897043640572477753245104025000000 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt12 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt13 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge14 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := hBridge14
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge11
  have hInt17 : (26088651622897043640572477753245104025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (104354606491588174562289911012980416100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (147204077106386716097053414721012319676608161 : Int) * 1 * (104354606491588174562289911012980416100000000 : Int) = (147204077106386716097053414721012319676608161 : Int) * 26088651622897043640572477753245104025000000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS003G023082E0LogArgument / pow2z (2 : Int)) = N3.frac (147204077106386716097053414721012319676608161) (104354606491588174562289911012980416100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (104354606491588174562289911012980416100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 104354606491588174562289911012980416099999999 rfl
  have hInt41 : (4 : Int) * 104354606491588174562289911012980416100000000 < (147204077106386716097053414721012319676608161 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 24193805352807450042000600111115294629824482 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS003G023082E0LogArgument / pow2z (2 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (146 : Int) - 144 = 2 := rfl
  have he : (Nat.log2 q11EdgeS003G023082E0LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS003G023082E0LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 147204077106386716097053414721012319676608161 : Int) - (Nat.log2 26088651622897043640572477753245104025000000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS003G023082E0LogArgument (2) he hBridge42
theorem q11EdgeS003G023082E0LogDown_exact : rdn (q11EdgeS003G023082E0LogArgument / pow2z q11EdgeS003G023082E0LogK) = q11EdgeS003G023082E0LogDown := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G023082E0LogK = pow2z (3 : Int) := by simp only [q11EdgeS003G023082E0LogK]
  have hBridge8 : pow2z q11EdgeS003G023082E0LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G023082E0LogArgument = N3.frac (147204077106386716097053414721012319676608161) (26088651622897043640572477753245104025000000) := rfl
  have hInt10 : (26088651622897043640572477753245104025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (208709212983176349124579822025960832200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (147204077106386716097053414721012319676608161 : Int) * 1 * (208709212983176349124579822025960832200000000 : Int) = (147204077106386716097053414721012319676608161 : Int) * 26088651622897043640572477753245104025000000 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS003G023082E0LogArgument / pow2z q11EdgeS003G023082E0LogK) = N3.frac (147204077106386716097053414721012319676608161) (208709212983176349124579822025960832200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (208709212983176349124579822025960832200000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (775493290981 : Int) * 208709212983176349124579822025960832200000000 ≤ (147204077106386716097053414721012319676608161 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 129194572309357075379819936793598623435879936 rfl
  have hInt18 : (147204077106386716097053414721012319676608161 : Int) * 1099511627776 < ((775493290981 : Int)+1) * 208709212983176349124579822025960832200000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 79514640673819273744759885232362208764120063 rfl
  have hBridge19 : (rdn (q11EdgeS003G023082E0LogArgument / pow2z q11EdgeS003G023082E0LogK)) = N3.frac (775493290981) 1099511627776 := root129_rdn_cert (775493290981 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G023082E0LogDown = N3.frac (775493290981) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (775493290981 : Int) * 1099511627776 = (775493290981 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS003G023082E0LogArgument / pow2z q11EdgeS003G023082E0LogK)) = q11EdgeS003G023082E0LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G023082E0LogUp_exact : rup (q11EdgeS003G023082E0LogArgument / pow2z q11EdgeS003G023082E0LogK) = q11EdgeS003G023082E0LogUp := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G023082E0LogK = pow2z (3 : Int) := by simp only [q11EdgeS003G023082E0LogK]
  have hBridge8 : pow2z q11EdgeS003G023082E0LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G023082E0LogArgument = N3.frac (147204077106386716097053414721012319676608161) (26088651622897043640572477753245104025000000) := rfl
  have hInt10 : (26088651622897043640572477753245104025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (208709212983176349124579822025960832200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (147204077106386716097053414721012319676608161 : Int) * 1 * (208709212983176349124579822025960832200000000 : Int) = (147204077106386716097053414721012319676608161 : Int) * 26088651622897043640572477753245104025000000 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS003G023082E0LogArgument / pow2z q11EdgeS003G023082E0LogK) = N3.frac (147204077106386716097053414721012319676608161) (208709212983176349124579822025960832200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (208709212983176349124579822025960832200000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((775493290982 : Int)-1) * 208709212983176349124579822025960832200000000 < (147204077106386716097053414721012319676608161 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 129194572309357075379819936793598623435879935 rfl
  have hInt18 : (147204077106386716097053414721012319676608161 : Int) * 1099511627776 ≤ (775493290982 : Int) * 208709212983176349124579822025960832200000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 79514640673819273744759885232362208764120064 rfl
  have hBridge19 : (rup (q11EdgeS003G023082E0LogArgument / pow2z q11EdgeS003G023082E0LogK)) = N3.frac (775493290982) 1099511627776 := root129_rup_cert (775493290982 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G023082E0LogUp = N3.frac (387746645491) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (775493290982 : Int) * 549755813888 = (387746645491 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS003G023082E0LogArgument / pow2z q11EdgeS003G023082E0LogK)) = q11EdgeS003G023082E0LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G023082E0LogY_exact : logCoordinate q11EdgeS003G023082E0LogDown = q11EdgeS003G023082E0LogY := by
  have hBridge1 : q11EdgeS003G023082E0LogDown = N3.frac (775493290981) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((775493290981 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-324018336795 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS003G023082E0LogDown - (1 : Rat)) = N3.frac (-324018336795) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((775493290981 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1875004918757 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS003G023082E0LogDown + (1 : Rat)) = N3.frac (1875004918757) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1875004918757 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1875004918757 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-324018336795 : Int) * 1099511627776 * (1875004918757 : Int) = (-324018336795 : Int) * 1099511627776 * (1875004918757 : Int) := rfl
  have hBridge19 : ((q11EdgeS003G023082E0LogDown - (1 : Rat)) / (q11EdgeS003G023082E0LogDown + (1 : Rat))) = N3.frac (-324018336795) (1875004918757) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS003G023082E0LogDown = ((q11EdgeS003G023082E0LogDown - (1 : Rat)) / (q11EdgeS003G023082E0LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS003G023082E0LogDown = N3.frac (-324018336795) (1875004918757) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS003G023082E0LogY = N3.frac (-324018336795) (1875004918757) := rfl
  have hInt23 : (1875004918757 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1875004918757 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-324018336795 : Int) * 1875004918757 = (-324018336795 : Int) * 1875004918757 := rfl
  have hBridge26 : logCoordinate q11EdgeS003G023082E0LogDown = q11EdgeS003G023082E0LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS003G023082E0LogH0 : Rat := ((41772931148581941457863993090280630566127364923474023346632440134752103250213830878159385404087955066862291432544305809897148 : Rat) / 41353744369094103359330026790680906959368495761809706471072033265379946071267603587845888919443380401615363793306184014219173)
def q11EdgeS003G023082E0LogH1 : Rat := ((11978147454421444633509284109751511071103067971562282332373615492958964520118303250628655843868305997 : Rat) / 35288343381612355619207713947815772011012183004291530398733790389756240739989875905765055497263969031)
def q11EdgeS003G023082E0LogH2 : Rat := ((3418907686075951510275325574249145844002971749726682336342300149447530282848 : Rat) / 16729200941464877915429675894286817022326686341533970907646560656531861169865)
def q11EdgeS003G023082E0LogH3 : Rat := ((139192249596457878112047027853629596034525331744711 : Rat) / 951700660289104311158134194875791550017118152234877)
def q11EdgeS003G023082E0LogH4 : Rat := ((39616968842206968332523764 : Rat) / 348048701090931472872079851)
def q11EdgeS003G023082E0LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G023082E0LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G023082E0LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G023082E0LogP1 : Rat := ((104987882579398050872025 : Rat) / 3515643445362944170425049)
def q11EdgeS003G023082E0LogP2 : Rat := ((11022455488505472727666416956401669862927600625 : Rat) / 12359748834923432612443301232153137013209326652401)
def q11EdgeS003G023082E0LogP3 : Rat := ((1157224262563854152950184978883585550541368890690811505523222185015625 : Rat) / 43452469977830851728388768556589135122926458029958365993887170536446392649)
def q11EdgeS003G023082E0LogP4 : Rat := ((121494524996084419426457556707186213147967974417122086133870945142576672474930170419500390625 : Rat) / 152763391262391149866700060380154857190528930754508789604908183505438271601687774483831409079064801)
def q11EdgeS003G023082E0LogP5 : Rat := ((12755452924328652463137267052364517312270474010284895718703875200845064593905323635661034952068596412428109384765625 : Rat) / 537061615183040303367922425852998791680110334568957226897039393056882416509968877764232323629134810410589140172807584600249)
def q11EdgeS003G023082E0LogP6 : Rat := ((1339167993866456056364757375703256341204134198734779341464996265218107949783045586882295581166857411651327913246326164423774918281494140625 : Rat) / 1888117147174291500095993363172948642944935682247843209519345938187055518044725510693069389345002925152862375745535908767392151021558846125081237201)
theorem q11EdgeS003G023082E0LogH6_exact : hsum (q11EdgeS003G023082E0LogY ^ 2) 6 0 = q11EdgeS003G023082E0LogH6 := by
  have hBridge1 : q11EdgeS003G023082E0LogY = N3.frac (-324018336795) (1875004918757) := rfl
  have hInt2 : (1875004918757 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1875004918757 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3515643445362944170425049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-324018336795 : Int) * (-324018336795 : Int) * (3515643445362944170425049 : Int) = (104987882579398050872025 : Int) * 1875004918757 * 1875004918757 := rfl
  have hBridge6 : (q11EdgeS003G023082E0LogY * q11EdgeS003G023082E0LogY) = N3.frac (104987882579398050872025) (3515643445362944170425049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G023082E0LogY ^ 2) = (q11EdgeS003G023082E0LogY * q11EdgeS003G023082E0LogY) := pow_two q11EdgeS003G023082E0LogY
  have hBridge8 : (q11EdgeS003G023082E0LogY ^ 2) = N3.frac (104987882579398050872025) (3515643445362944170425049) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G023082E0LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS003G023082E0LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS003G023082E0LogH5_exact : hsum (q11EdgeS003G023082E0LogY ^ 2) 5 1 = q11EdgeS003G023082E0LogH5 := by
  have hBridge1 : q11EdgeS003G023082E0LogY = N3.frac (-324018336795) (1875004918757) := rfl
  have hInt2 : (1875004918757 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1875004918757 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3515643445362944170425049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-324018336795 : Int) * (-324018336795 : Int) * (3515643445362944170425049 : Int) = (104987882579398050872025 : Int) * 1875004918757 * 1875004918757 := rfl
  have hBridge6 : (q11EdgeS003G023082E0LogY * q11EdgeS003G023082E0LogY) = N3.frac (104987882579398050872025) (3515643445362944170425049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G023082E0LogY ^ 2) = (q11EdgeS003G023082E0LogY * q11EdgeS003G023082E0LogY) := pow_two q11EdgeS003G023082E0LogY
  have hBridge8 : (q11EdgeS003G023082E0LogY ^ 2) = N3.frac (104987882579398050872025) (3515643445362944170425049) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G023082E0LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G023082E0LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (3515643445362944170425049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (104987882579398050872025 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3515643445362944170425049 * 1 := rfl
  have hBridge23 : ((q11EdgeS003G023082E0LogY ^ 2) * q11EdgeS003G023082E0LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G023082E0LogY ^ 2) * q11EdgeS003G023082E0LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G023082E0LogY ^ 2) * q11EdgeS003G023082E0LogH6)) = q11EdgeS003G023082E0LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G023082E0LogY ^ 2) 5 0 q11EdgeS003G023082E0LogH6 q11EdgeS003G023082E0LogH5 q11EdgeS003G023082E0LogH6_exact hBridge32
theorem q11EdgeS003G023082E0LogH4_exact : hsum (q11EdgeS003G023082E0LogY ^ 2) 4 2 = q11EdgeS003G023082E0LogH4 := by
  have hBridge1 : q11EdgeS003G023082E0LogY = N3.frac (-324018336795) (1875004918757) := rfl
  have hInt2 : (1875004918757 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1875004918757 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3515643445362944170425049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-324018336795 : Int) * (-324018336795 : Int) * (3515643445362944170425049 : Int) = (104987882579398050872025 : Int) * 1875004918757 * 1875004918757 := rfl
  have hBridge6 : (q11EdgeS003G023082E0LogY * q11EdgeS003G023082E0LogY) = N3.frac (104987882579398050872025) (3515643445362944170425049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G023082E0LogY ^ 2) = (q11EdgeS003G023082E0LogY * q11EdgeS003G023082E0LogY) := pow_two q11EdgeS003G023082E0LogY
  have hBridge8 : (q11EdgeS003G023082E0LogY ^ 2) = N3.frac (104987882579398050872025) (3515643445362944170425049) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G023082E0LogH4 = N3.frac (39616968842206968332523764) (348048701090931472872079851) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G023082E0LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (3515643445362944170425049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (38672077898992385874675539 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (104987882579398050872025 : Int) * (1 : Int) * (38672077898992385874675539 : Int) = (104987882579398050872025 : Int) * 3515643445362944170425049 * 11 := rfl
  have hBridge23 : ((q11EdgeS003G023082E0LogY ^ 2) * q11EdgeS003G023082E0LogH5) = N3.frac (104987882579398050872025) (38672077898992385874675539) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (38672077898992385874675539 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (348048701090931472872079851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 38672077898992385874675539 + (104987882579398050872025 : Int) * 9) * (348048701090931472872079851 : Int) = (39616968842206968332523764 : Int) * 9 * 38672077898992385874675539 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G023082E0LogY ^ 2) * q11EdgeS003G023082E0LogH5)) = N3.frac (39616968842206968332523764) (348048701090931472872079851) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (348048701090931472872079851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (348048701090931472872079851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (39616968842206968332523764 : Int) * 348048701090931472872079851 = (39616968842206968332523764 : Int) * 348048701090931472872079851 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G023082E0LogY ^ 2) * q11EdgeS003G023082E0LogH5)) = q11EdgeS003G023082E0LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G023082E0LogY ^ 2) 4 1 q11EdgeS003G023082E0LogH5 q11EdgeS003G023082E0LogH4 q11EdgeS003G023082E0LogH5_exact hBridge32
theorem q11EdgeS003G023082E0LogH3_exact : hsum (q11EdgeS003G023082E0LogY ^ 2) 3 3 = q11EdgeS003G023082E0LogH3 := by
  have hBridge1 : q11EdgeS003G023082E0LogY = N3.frac (-324018336795) (1875004918757) := rfl
  have hInt2 : (1875004918757 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1875004918757 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3515643445362944170425049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-324018336795 : Int) * (-324018336795 : Int) * (3515643445362944170425049 : Int) = (104987882579398050872025 : Int) * 1875004918757 * 1875004918757 := rfl
  have hBridge6 : (q11EdgeS003G023082E0LogY * q11EdgeS003G023082E0LogY) = N3.frac (104987882579398050872025) (3515643445362944170425049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G023082E0LogY ^ 2) = (q11EdgeS003G023082E0LogY * q11EdgeS003G023082E0LogY) := pow_two q11EdgeS003G023082E0LogY
  have hBridge8 : (q11EdgeS003G023082E0LogY ^ 2) = N3.frac (104987882579398050872025) (3515643445362944170425049) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G023082E0LogH3 = N3.frac (139192249596457878112047027853629596034525331744711) (951700660289104311158134194875791550017118152234877) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G023082E0LogH4 = N3.frac (39616968842206968332523764) (348048701090931472872079851) := rfl
  have hInt19 : (3515643445362944170425049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (348048701090931472872079851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (135957237184157758736876313553684507145302593176411 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (104987882579398050872025 : Int) * (39616968842206968332523764 : Int) * (135957237184157758736876313553684507145302593176411 : Int) = (462144630328588482167244899992155555603248366900 : Int) * 3515643445362944170425049 * 348048701090931472872079851 := rfl
  have hBridge23 : ((q11EdgeS003G023082E0LogY ^ 2) * q11EdgeS003G023082E0LogH4) = N3.frac (462144630328588482167244899992155555603248366900) (135957237184157758736876313553684507145302593176411) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (135957237184157758736876313553684507145302593176411 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (951700660289104311158134194875791550017118152234877 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 135957237184157758736876313553684507145302593176411 + (462144630328588482167244899992155555603248366900 : Int) * 7) * (951700660289104311158134194875791550017118152234877 : Int) = (139192249596457878112047027853629596034525331744711 : Int) * 7 * 135957237184157758736876313553684507145302593176411 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G023082E0LogY ^ 2) * q11EdgeS003G023082E0LogH4)) = N3.frac (139192249596457878112047027853629596034525331744711) (951700660289104311158134194875791550017118152234877) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (951700660289104311158134194875791550017118152234877 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (951700660289104311158134194875791550017118152234877 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (139192249596457878112047027853629596034525331744711 : Int) * 951700660289104311158134194875791550017118152234877 = (139192249596457878112047027853629596034525331744711 : Int) * 951700660289104311158134194875791550017118152234877 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G023082E0LogY ^ 2) * q11EdgeS003G023082E0LogH4)) = q11EdgeS003G023082E0LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G023082E0LogY ^ 2) 3 2 q11EdgeS003G023082E0LogH4 q11EdgeS003G023082E0LogH3 q11EdgeS003G023082E0LogH4_exact hBridge32
theorem q11EdgeS003G023082E0LogH2_exact : hsum (q11EdgeS003G023082E0LogY ^ 2) 2 4 = q11EdgeS003G023082E0LogH2 := by
  have hBridge1 : q11EdgeS003G023082E0LogY = N3.frac (-324018336795) (1875004918757) := rfl
  have hInt2 : (1875004918757 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1875004918757 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3515643445362944170425049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-324018336795 : Int) * (-324018336795 : Int) * (3515643445362944170425049 : Int) = (104987882579398050872025 : Int) * 1875004918757 * 1875004918757 := rfl
  have hBridge6 : (q11EdgeS003G023082E0LogY * q11EdgeS003G023082E0LogY) = N3.frac (104987882579398050872025) (3515643445362944170425049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G023082E0LogY ^ 2) = (q11EdgeS003G023082E0LogY * q11EdgeS003G023082E0LogY) := pow_two q11EdgeS003G023082E0LogY
  have hBridge8 : (q11EdgeS003G023082E0LogY ^ 2) = N3.frac (104987882579398050872025) (3515643445362944170425049) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G023082E0LogH2 = N3.frac (3418907686075951510275325574249145844002971749726682336342300149447530282848) (16729200941464877915429675894286817022326686341533970907646560656531861169865) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G023082E0LogH3 = N3.frac (139192249596457878112047027853629596034525331744711) (951700660289104311158134194875791550017118152234877) := rfl
  have hInt19 : (3515643445362944170425049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (951700660289104311158134194875791550017118152234877 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3345840188292975583085935178857363404465337268306794181529312131306372233973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (104987882579398050872025 : Int) * (139192249596457878112047027853629596034525331744711 : Int) * (3345840188292975583085935178857363404465337268306794181529312131306372233973 : Int) = (14613499556595185437878079078356487907526896283977630962597603628231609775 : Int) * 3515643445362944170425049 * 951700660289104311158134194875791550017118152234877 := rfl
  have hBridge23 : ((q11EdgeS003G023082E0LogY ^ 2) * q11EdgeS003G023082E0LogH3) = N3.frac (14613499556595185437878079078356487907526896283977630962597603628231609775) (3345840188292975583085935178857363404465337268306794181529312131306372233973) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3345840188292975583085935178857363404465337268306794181529312131306372233973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (16729200941464877915429675894286817022326686341533970907646560656531861169865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3345840188292975583085935178857363404465337268306794181529312131306372233973 + (14613499556595185437878079078356487907526896283977630962597603628231609775 : Int) * 5) * (16729200941464877915429675894286817022326686341533970907646560656531861169865 : Int) = (3418907686075951510275325574249145844002971749726682336342300149447530282848 : Int) * 5 * 3345840188292975583085935178857363404465337268306794181529312131306372233973 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G023082E0LogY ^ 2) * q11EdgeS003G023082E0LogH3)) = N3.frac (3418907686075951510275325574249145844002971749726682336342300149447530282848) (16729200941464877915429675894286817022326686341533970907646560656531861169865) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (16729200941464877915429675894286817022326686341533970907646560656531861169865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (16729200941464877915429675894286817022326686341533970907646560656531861169865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3418907686075951510275325574249145844002971749726682336342300149447530282848 : Int) * 16729200941464877915429675894286817022326686341533970907646560656531861169865 = (3418907686075951510275325574249145844002971749726682336342300149447530282848 : Int) * 16729200941464877915429675894286817022326686341533970907646560656531861169865 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G023082E0LogY ^ 2) * q11EdgeS003G023082E0LogH3)) = q11EdgeS003G023082E0LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G023082E0LogY ^ 2) 2 3 q11EdgeS003G023082E0LogH3 q11EdgeS003G023082E0LogH2 q11EdgeS003G023082E0LogH3_exact hBridge32
theorem q11EdgeS003G023082E0LogH1_exact : hsum (q11EdgeS003G023082E0LogY ^ 2) 1 5 = q11EdgeS003G023082E0LogH1 := by
  have hBridge1 : q11EdgeS003G023082E0LogY = N3.frac (-324018336795) (1875004918757) := rfl
  have hInt2 : (1875004918757 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1875004918757 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3515643445362944170425049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-324018336795 : Int) * (-324018336795 : Int) * (3515643445362944170425049 : Int) = (104987882579398050872025 : Int) * 1875004918757 * 1875004918757 := rfl
  have hBridge6 : (q11EdgeS003G023082E0LogY * q11EdgeS003G023082E0LogY) = N3.frac (104987882579398050872025) (3515643445362944170425049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G023082E0LogY ^ 2) = (q11EdgeS003G023082E0LogY * q11EdgeS003G023082E0LogY) := pow_two q11EdgeS003G023082E0LogY
  have hBridge8 : (q11EdgeS003G023082E0LogY ^ 2) = N3.frac (104987882579398050872025) (3515643445362944170425049) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G023082E0LogH1 = N3.frac (11978147454421444633509284109751511071103067971562282332373615492958964520118303250628655843868305997) (35288343381612355619207713947815772011012183004291530398733790389756240739989875905765055497263969031) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G023082E0LogH2 = N3.frac (3418907686075951510275325574249145844002971749726682336342300149447530282848) (16729200941464877915429675894286817022326686341533970907646560656531861169865) := rfl
  have hInt19 : (3515643445362944170425049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (16729200941464877915429675894286817022326686341533970907646560656531861169865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (11762781127204118539735904649271924003670727668097176799577930129918746913329958635255018499087989677 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (104987882579398050872025 : Int) * (3418907686075951510275325574249145844002971749726682336342300149447530282848 : Int) * (11762781127204118539735904649271924003670727668097176799577930129918746913329958635255018499087989677 : Int) = (71788775739108697924459820159862355810780101155035177598561787680072535596114871791212448260105440 : Int) * 3515643445362944170425049 * 16729200941464877915429675894286817022326686341533970907646560656531861169865 := rfl
  have hBridge23 : ((q11EdgeS003G023082E0LogY ^ 2) * q11EdgeS003G023082E0LogH2) = N3.frac (71788775739108697924459820159862355810780101155035177598561787680072535596114871791212448260105440) (11762781127204118539735904649271924003670727668097176799577930129918746913329958635255018499087989677) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (11762781127204118539735904649271924003670727668097176799577930129918746913329958635255018499087989677 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (35288343381612355619207713947815772011012183004291530398733790389756240739989875905765055497263969031 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 11762781127204118539735904649271924003670727668097176799577930129918746913329958635255018499087989677 + (71788775739108697924459820159862355810780101155035177598561787680072535596114871791212448260105440 : Int) * 3) * (35288343381612355619207713947815772011012183004291530398733790389756240739989875905765055497263969031 : Int) = (11978147454421444633509284109751511071103067971562282332373615492958964520118303250628655843868305997 : Int) * 3 * 11762781127204118539735904649271924003670727668097176799577930129918746913329958635255018499087989677 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G023082E0LogY ^ 2) * q11EdgeS003G023082E0LogH2)) = N3.frac (11978147454421444633509284109751511071103067971562282332373615492958964520118303250628655843868305997) (35288343381612355619207713947815772011012183004291530398733790389756240739989875905765055497263969031) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (35288343381612355619207713947815772011012183004291530398733790389756240739989875905765055497263969031 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (35288343381612355619207713947815772011012183004291530398733790389756240739989875905765055497263969031 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11978147454421444633509284109751511071103067971562282332373615492958964520118303250628655843868305997 : Int) * 35288343381612355619207713947815772011012183004291530398733790389756240739989875905765055497263969031 = (11978147454421444633509284109751511071103067971562282332373615492958964520118303250628655843868305997 : Int) * 35288343381612355619207713947815772011012183004291530398733790389756240739989875905765055497263969031 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G023082E0LogY ^ 2) * q11EdgeS003G023082E0LogH2)) = q11EdgeS003G023082E0LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G023082E0LogY ^ 2) 1 4 q11EdgeS003G023082E0LogH2 q11EdgeS003G023082E0LogH1 q11EdgeS003G023082E0LogH2_exact hBridge32
theorem q11EdgeS003G023082E0LogH0_exact : hsum (q11EdgeS003G023082E0LogY ^ 2) 0 6 = q11EdgeS003G023082E0LogH0 := by
  have hBridge1 : q11EdgeS003G023082E0LogY = N3.frac (-324018336795) (1875004918757) := rfl
  have hInt2 : (1875004918757 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1875004918757 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3515643445362944170425049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-324018336795 : Int) * (-324018336795 : Int) * (3515643445362944170425049 : Int) = (104987882579398050872025 : Int) * 1875004918757 * 1875004918757 := rfl
  have hBridge6 : (q11EdgeS003G023082E0LogY * q11EdgeS003G023082E0LogY) = N3.frac (104987882579398050872025) (3515643445362944170425049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G023082E0LogY ^ 2) = (q11EdgeS003G023082E0LogY * q11EdgeS003G023082E0LogY) := pow_two q11EdgeS003G023082E0LogY
  have hBridge8 : (q11EdgeS003G023082E0LogY ^ 2) = N3.frac (104987882579398050872025) (3515643445362944170425049) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G023082E0LogH0 = N3.frac (41772931148581941457863993090280630566127364923474023346632440134752103250213830878159385404087955066862291432544305809897148) (41353744369094103359330026790680906959368495761809706471072033265379946071267603587845888919443380401615363793306184014219173) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G023082E0LogH1 = N3.frac (11978147454421444633509284109751511071103067971562282332373615492958964520118303250628655843868305997) (35288343381612355619207713947815772011012183004291530398733790389756240739989875905765055497263969031) := rfl
  have hInt19 : (3515643445362944170425049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (35288343381612355619207713947815772011012183004291530398733790389756240739989875905765055497263969031 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (41353744369094103359330026790680906959368495761809706471072033265379946071267603587845888919443380401615363793306184014219173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (104987882579398050872025 : Int) * (11978147454421444633509284109751511071103067971562282332373615492958964520118303250628655843868305997 : Int) * (41353744369094103359330026790680906959368495761809706471072033265379946071267603587845888919443380401615363793306184014219173 : Int) = (419186779487838098533966299599723606758869161664316875560406869372157178946227290313496484644574665246927639238121795677975 : Int) * 3515643445362944170425049 * 35288343381612355619207713947815772011012183004291530398733790389756240739989875905765055497263969031 := rfl
  have hBridge23 : ((q11EdgeS003G023082E0LogY ^ 2) * q11EdgeS003G023082E0LogH1) = N3.frac (419186779487838098533966299599723606758869161664316875560406869372157178946227290313496484644574665246927639238121795677975) (41353744369094103359330026790680906959368495761809706471072033265379946071267603587845888919443380401615363793306184014219173) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (41353744369094103359330026790680906959368495761809706471072033265379946071267603587845888919443380401615363793306184014219173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (41353744369094103359330026790680906959368495761809706471072033265379946071267603587845888919443380401615363793306184014219173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 41353744369094103359330026790680906959368495761809706471072033265379946071267603587845888919443380401615363793306184014219173 + (419186779487838098533966299599723606758869161664316875560406869372157178946227290313496484644574665246927639238121795677975 : Int) * 1) * (41353744369094103359330026790680906959368495761809706471072033265379946071267603587845888919443380401615363793306184014219173 : Int) = (41772931148581941457863993090280630566127364923474023346632440134752103250213830878159385404087955066862291432544305809897148 : Int) * 1 * 41353744369094103359330026790680906959368495761809706471072033265379946071267603587845888919443380401615363793306184014219173 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G023082E0LogY ^ 2) * q11EdgeS003G023082E0LogH1)) = N3.frac (41772931148581941457863993090280630566127364923474023346632440134752103250213830878159385404087955066862291432544305809897148) (41353744369094103359330026790680906959368495761809706471072033265379946071267603587845888919443380401615363793306184014219173) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (41353744369094103359330026790680906959368495761809706471072033265379946071267603587845888919443380401615363793306184014219173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (41353744369094103359330026790680906959368495761809706471072033265379946071267603587845888919443380401615363793306184014219173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (41772931148581941457863993090280630566127364923474023346632440134752103250213830878159385404087955066862291432544305809897148 : Int) * 41353744369094103359330026790680906959368495761809706471072033265379946071267603587845888919443380401615363793306184014219173 = (41772931148581941457863993090280630566127364923474023346632440134752103250213830878159385404087955066862291432544305809897148 : Int) * 41353744369094103359330026790680906959368495761809706471072033265379946071267603587845888919443380401615363793306184014219173 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G023082E0LogY ^ 2) * q11EdgeS003G023082E0LogH1)) = q11EdgeS003G023082E0LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G023082E0LogY ^ 2) 0 5 q11EdgeS003G023082E0LogH1 q11EdgeS003G023082E0LogH0 q11EdgeS003G023082E0LogH1_exact hBridge32
theorem q11EdgeS003G023082E0LogP0_exact : (q11EdgeS003G023082E0LogY ^ 2) ^ (0 : Nat) = q11EdgeS003G023082E0LogP0 := by
  have hBridge1 : q11EdgeS003G023082E0LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G023082E0LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS003G023082E0LogP1_exact : (q11EdgeS003G023082E0LogY ^ 2) ^ (1 : Nat) = q11EdgeS003G023082E0LogP1 := by
  have hBridge1 : q11EdgeS003G023082E0LogP1 = N3.frac (104987882579398050872025) (3515643445362944170425049) := rfl
  have hBridge2 : q11EdgeS003G023082E0LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G023082E0LogY = N3.frac (-324018336795) (1875004918757) := rfl
  have hInt4 : (1875004918757 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1875004918757 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3515643445362944170425049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-324018336795 : Int) * (-324018336795 : Int) * (3515643445362944170425049 : Int) = (104987882579398050872025 : Int) * 1875004918757 * 1875004918757 := rfl
  have hBridge8 : (q11EdgeS003G023082E0LogY * q11EdgeS003G023082E0LogY) = N3.frac (104987882579398050872025) (3515643445362944170425049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G023082E0LogY ^ 2) = (q11EdgeS003G023082E0LogY * q11EdgeS003G023082E0LogY) := pow_two q11EdgeS003G023082E0LogY
  have hBridge10 : (q11EdgeS003G023082E0LogY ^ 2) = N3.frac (104987882579398050872025) (3515643445362944170425049) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3515643445362944170425049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3515643445362944170425049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (104987882579398050872025 : Int) * (3515643445362944170425049 : Int) = (104987882579398050872025 : Int) * 1 * 3515643445362944170425049 := rfl
  have hBridge15 : (q11EdgeS003G023082E0LogP0 * (q11EdgeS003G023082E0LogY ^ 2)) = N3.frac (104987882579398050872025) (3515643445362944170425049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3515643445362944170425049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3515643445362944170425049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (104987882579398050872025 : Int) * 3515643445362944170425049 = (104987882579398050872025 : Int) * 3515643445362944170425049 := rfl
  have hBridge19 : (q11EdgeS003G023082E0LogP0 * (q11EdgeS003G023082E0LogY ^ 2)) = q11EdgeS003G023082E0LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G023082E0LogY ^ 2) 0 q11EdgeS003G023082E0LogP0 q11EdgeS003G023082E0LogP1 q11EdgeS003G023082E0LogP0_exact hBridge19
theorem q11EdgeS003G023082E0LogP2_exact : (q11EdgeS003G023082E0LogY ^ 2) ^ (2 : Nat) = q11EdgeS003G023082E0LogP2 := by
  have hBridge1 : q11EdgeS003G023082E0LogP2 = N3.frac (11022455488505472727666416956401669862927600625) (12359748834923432612443301232153137013209326652401) := rfl
  have hBridge2 : q11EdgeS003G023082E0LogP1 = N3.frac (104987882579398050872025) (3515643445362944170425049) := rfl
  have hBridge3 : q11EdgeS003G023082E0LogY = N3.frac (-324018336795) (1875004918757) := rfl
  have hInt4 : (1875004918757 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1875004918757 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3515643445362944170425049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-324018336795 : Int) * (-324018336795 : Int) * (3515643445362944170425049 : Int) = (104987882579398050872025 : Int) * 1875004918757 * 1875004918757 := rfl
  have hBridge8 : (q11EdgeS003G023082E0LogY * q11EdgeS003G023082E0LogY) = N3.frac (104987882579398050872025) (3515643445362944170425049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G023082E0LogY ^ 2) = (q11EdgeS003G023082E0LogY * q11EdgeS003G023082E0LogY) := pow_two q11EdgeS003G023082E0LogY
  have hBridge10 : (q11EdgeS003G023082E0LogY ^ 2) = N3.frac (104987882579398050872025) (3515643445362944170425049) := hBridge9.trans hBridge8
  have hInt11 : (3515643445362944170425049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3515643445362944170425049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (12359748834923432612443301232153137013209326652401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (104987882579398050872025 : Int) * (104987882579398050872025 : Int) * (12359748834923432612443301232153137013209326652401 : Int) = (11022455488505472727666416956401669862927600625 : Int) * 3515643445362944170425049 * 3515643445362944170425049 := rfl
  have hBridge15 : (q11EdgeS003G023082E0LogP1 * (q11EdgeS003G023082E0LogY ^ 2)) = N3.frac (11022455488505472727666416956401669862927600625) (12359748834923432612443301232153137013209326652401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (12359748834923432612443301232153137013209326652401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (12359748834923432612443301232153137013209326652401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (11022455488505472727666416956401669862927600625 : Int) * 12359748834923432612443301232153137013209326652401 = (11022455488505472727666416956401669862927600625 : Int) * 12359748834923432612443301232153137013209326652401 := rfl
  have hBridge19 : (q11EdgeS003G023082E0LogP1 * (q11EdgeS003G023082E0LogY ^ 2)) = q11EdgeS003G023082E0LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G023082E0LogY ^ 2) 1 q11EdgeS003G023082E0LogP1 q11EdgeS003G023082E0LogP2 q11EdgeS003G023082E0LogP1_exact hBridge19
theorem q11EdgeS003G023082E0LogP3_exact : (q11EdgeS003G023082E0LogY ^ 2) ^ (3 : Nat) = q11EdgeS003G023082E0LogP3 := by
  have hBridge1 : q11EdgeS003G023082E0LogP3 = N3.frac (1157224262563854152950184978883585550541368890690811505523222185015625) (43452469977830851728388768556589135122926458029958365993887170536446392649) := rfl
  have hBridge2 : q11EdgeS003G023082E0LogP2 = N3.frac (11022455488505472727666416956401669862927600625) (12359748834923432612443301232153137013209326652401) := rfl
  have hBridge3 : q11EdgeS003G023082E0LogY = N3.frac (-324018336795) (1875004918757) := rfl
  have hInt4 : (1875004918757 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1875004918757 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3515643445362944170425049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-324018336795 : Int) * (-324018336795 : Int) * (3515643445362944170425049 : Int) = (104987882579398050872025 : Int) * 1875004918757 * 1875004918757 := rfl
  have hBridge8 : (q11EdgeS003G023082E0LogY * q11EdgeS003G023082E0LogY) = N3.frac (104987882579398050872025) (3515643445362944170425049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G023082E0LogY ^ 2) = (q11EdgeS003G023082E0LogY * q11EdgeS003G023082E0LogY) := pow_two q11EdgeS003G023082E0LogY
  have hBridge10 : (q11EdgeS003G023082E0LogY ^ 2) = N3.frac (104987882579398050872025) (3515643445362944170425049) := hBridge9.trans hBridge8
  have hInt11 : (12359748834923432612443301232153137013209326652401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3515643445362944170425049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (43452469977830851728388768556589135122926458029958365993887170536446392649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11022455488505472727666416956401669862927600625 : Int) * (104987882579398050872025 : Int) * (43452469977830851728388768556589135122926458029958365993887170536446392649 : Int) = (1157224262563854152950184978883585550541368890690811505523222185015625 : Int) * 12359748834923432612443301232153137013209326652401 * 3515643445362944170425049 := rfl
  have hBridge15 : (q11EdgeS003G023082E0LogP2 * (q11EdgeS003G023082E0LogY ^ 2)) = N3.frac (1157224262563854152950184978883585550541368890690811505523222185015625) (43452469977830851728388768556589135122926458029958365993887170536446392649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (43452469977830851728388768556589135122926458029958365993887170536446392649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (43452469977830851728388768556589135122926458029958365993887170536446392649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1157224262563854152950184978883585550541368890690811505523222185015625 : Int) * 43452469977830851728388768556589135122926458029958365993887170536446392649 = (1157224262563854152950184978883585550541368890690811505523222185015625 : Int) * 43452469977830851728388768556589135122926458029958365993887170536446392649 := rfl
  have hBridge19 : (q11EdgeS003G023082E0LogP2 * (q11EdgeS003G023082E0LogY ^ 2)) = q11EdgeS003G023082E0LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G023082E0LogY ^ 2) 2 q11EdgeS003G023082E0LogP2 q11EdgeS003G023082E0LogP3 q11EdgeS003G023082E0LogP2_exact hBridge19
theorem q11EdgeS003G023082E0LogP4_exact : (q11EdgeS003G023082E0LogY ^ 2) ^ (4 : Nat) = q11EdgeS003G023082E0LogP4 := by
  have hBridge1 : q11EdgeS003G023082E0LogP4 = N3.frac (121494524996084419426457556707186213147967974417122086133870945142576672474930170419500390625) (152763391262391149866700060380154857190528930754508789604908183505438271601687774483831409079064801) := rfl
  have hBridge2 : q11EdgeS003G023082E0LogP3 = N3.frac (1157224262563854152950184978883585550541368890690811505523222185015625) (43452469977830851728388768556589135122926458029958365993887170536446392649) := rfl
  have hBridge3 : q11EdgeS003G023082E0LogY = N3.frac (-324018336795) (1875004918757) := rfl
  have hInt4 : (1875004918757 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1875004918757 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3515643445362944170425049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-324018336795 : Int) * (-324018336795 : Int) * (3515643445362944170425049 : Int) = (104987882579398050872025 : Int) * 1875004918757 * 1875004918757 := rfl
  have hBridge8 : (q11EdgeS003G023082E0LogY * q11EdgeS003G023082E0LogY) = N3.frac (104987882579398050872025) (3515643445362944170425049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G023082E0LogY ^ 2) = (q11EdgeS003G023082E0LogY * q11EdgeS003G023082E0LogY) := pow_two q11EdgeS003G023082E0LogY
  have hBridge10 : (q11EdgeS003G023082E0LogY ^ 2) = N3.frac (104987882579398050872025) (3515643445362944170425049) := hBridge9.trans hBridge8
  have hInt11 : (43452469977830851728388768556589135122926458029958365993887170536446392649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3515643445362944170425049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (152763391262391149866700060380154857190528930754508789604908183505438271601687774483831409079064801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1157224262563854152950184978883585550541368890690811505523222185015625 : Int) * (104987882579398050872025 : Int) * (152763391262391149866700060380154857190528930754508789604908183505438271601687774483831409079064801 : Int) = (121494524996084419426457556707186213147967974417122086133870945142576672474930170419500390625 : Int) * 43452469977830851728388768556589135122926458029958365993887170536446392649 * 3515643445362944170425049 := rfl
  have hBridge15 : (q11EdgeS003G023082E0LogP3 * (q11EdgeS003G023082E0LogY ^ 2)) = N3.frac (121494524996084419426457556707186213147967974417122086133870945142576672474930170419500390625) (152763391262391149866700060380154857190528930754508789604908183505438271601687774483831409079064801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (152763391262391149866700060380154857190528930754508789604908183505438271601687774483831409079064801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (152763391262391149866700060380154857190528930754508789604908183505438271601687774483831409079064801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (121494524996084419426457556707186213147967974417122086133870945142576672474930170419500390625 : Int) * 152763391262391149866700060380154857190528930754508789604908183505438271601687774483831409079064801 = (121494524996084419426457556707186213147967974417122086133870945142576672474930170419500390625 : Int) * 152763391262391149866700060380154857190528930754508789604908183505438271601687774483831409079064801 := rfl
  have hBridge19 : (q11EdgeS003G023082E0LogP3 * (q11EdgeS003G023082E0LogY ^ 2)) = q11EdgeS003G023082E0LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G023082E0LogY ^ 2) 3 q11EdgeS003G023082E0LogP3 q11EdgeS003G023082E0LogP4 q11EdgeS003G023082E0LogP3_exact hBridge19
theorem q11EdgeS003G023082E0LogP5_exact : (q11EdgeS003G023082E0LogY ^ 2) ^ (5 : Nat) = q11EdgeS003G023082E0LogP5 := by
  have hBridge1 : q11EdgeS003G023082E0LogP5 = N3.frac (12755452924328652463137267052364517312270474010284895718703875200845064593905323635661034952068596412428109384765625) (537061615183040303367922425852998791680110334568957226897039393056882416509968877764232323629134810410589140172807584600249) := rfl
  have hBridge2 : q11EdgeS003G023082E0LogP4 = N3.frac (121494524996084419426457556707186213147967974417122086133870945142576672474930170419500390625) (152763391262391149866700060380154857190528930754508789604908183505438271601687774483831409079064801) := rfl
  have hBridge3 : q11EdgeS003G023082E0LogY = N3.frac (-324018336795) (1875004918757) := rfl
  have hInt4 : (1875004918757 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1875004918757 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3515643445362944170425049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-324018336795 : Int) * (-324018336795 : Int) * (3515643445362944170425049 : Int) = (104987882579398050872025 : Int) * 1875004918757 * 1875004918757 := rfl
  have hBridge8 : (q11EdgeS003G023082E0LogY * q11EdgeS003G023082E0LogY) = N3.frac (104987882579398050872025) (3515643445362944170425049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G023082E0LogY ^ 2) = (q11EdgeS003G023082E0LogY * q11EdgeS003G023082E0LogY) := pow_two q11EdgeS003G023082E0LogY
  have hBridge10 : (q11EdgeS003G023082E0LogY ^ 2) = N3.frac (104987882579398050872025) (3515643445362944170425049) := hBridge9.trans hBridge8
  have hInt11 : (152763391262391149866700060380154857190528930754508789604908183505438271601687774483831409079064801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3515643445362944170425049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (537061615183040303367922425852998791680110334568957226897039393056882416509968877764232323629134810410589140172807584600249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (121494524996084419426457556707186213147967974417122086133870945142576672474930170419500390625 : Int) * (104987882579398050872025 : Int) * (537061615183040303367922425852998791680110334568957226897039393056882416509968877764232323629134810410589140172807584600249 : Int) = (12755452924328652463137267052364517312270474010284895718703875200845064593905323635661034952068596412428109384765625 : Int) * 152763391262391149866700060380154857190528930754508789604908183505438271601687774483831409079064801 * 3515643445362944170425049 := rfl
  have hBridge15 : (q11EdgeS003G023082E0LogP4 * (q11EdgeS003G023082E0LogY ^ 2)) = N3.frac (12755452924328652463137267052364517312270474010284895718703875200845064593905323635661034952068596412428109384765625) (537061615183040303367922425852998791680110334568957226897039393056882416509968877764232323629134810410589140172807584600249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (537061615183040303367922425852998791680110334568957226897039393056882416509968877764232323629134810410589140172807584600249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (537061615183040303367922425852998791680110334568957226897039393056882416509968877764232323629134810410589140172807584600249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (12755452924328652463137267052364517312270474010284895718703875200845064593905323635661034952068596412428109384765625 : Int) * 537061615183040303367922425852998791680110334568957226897039393056882416509968877764232323629134810410589140172807584600249 = (12755452924328652463137267052364517312270474010284895718703875200845064593905323635661034952068596412428109384765625 : Int) * 537061615183040303367922425852998791680110334568957226897039393056882416509968877764232323629134810410589140172807584600249 := rfl
  have hBridge19 : (q11EdgeS003G023082E0LogP4 * (q11EdgeS003G023082E0LogY ^ 2)) = q11EdgeS003G023082E0LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G023082E0LogY ^ 2) 4 q11EdgeS003G023082E0LogP4 q11EdgeS003G023082E0LogP5 q11EdgeS003G023082E0LogP4_exact hBridge19
theorem q11EdgeS003G023082E0LogP6_exact : (q11EdgeS003G023082E0LogY ^ 2) ^ (6 : Nat) = q11EdgeS003G023082E0LogP6 := by
  have hBridge1 : q11EdgeS003G023082E0LogP6 = N3.frac (1339167993866456056364757375703256341204134198734779341464996265218107949783045586882295581166857411651327913246326164423774918281494140625) (1888117147174291500095993363172948642944935682247843209519345938187055518044725510693069389345002925152862375745535908767392151021558846125081237201) := rfl
  have hBridge2 : q11EdgeS003G023082E0LogP5 = N3.frac (12755452924328652463137267052364517312270474010284895718703875200845064593905323635661034952068596412428109384765625) (537061615183040303367922425852998791680110334568957226897039393056882416509968877764232323629134810410589140172807584600249) := rfl
  have hBridge3 : q11EdgeS003G023082E0LogY = N3.frac (-324018336795) (1875004918757) := rfl
  have hInt4 : (1875004918757 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1875004918757 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3515643445362944170425049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-324018336795 : Int) * (-324018336795 : Int) * (3515643445362944170425049 : Int) = (104987882579398050872025 : Int) * 1875004918757 * 1875004918757 := rfl
  have hBridge8 : (q11EdgeS003G023082E0LogY * q11EdgeS003G023082E0LogY) = N3.frac (104987882579398050872025) (3515643445362944170425049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G023082E0LogY ^ 2) = (q11EdgeS003G023082E0LogY * q11EdgeS003G023082E0LogY) := pow_two q11EdgeS003G023082E0LogY
  have hBridge10 : (q11EdgeS003G023082E0LogY ^ 2) = N3.frac (104987882579398050872025) (3515643445362944170425049) := hBridge9.trans hBridge8
  have hInt11 : (537061615183040303367922425852998791680110334568957226897039393056882416509968877764232323629134810410589140172807584600249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3515643445362944170425049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1888117147174291500095993363172948642944935682247843209519345938187055518044725510693069389345002925152862375745535908767392151021558846125081237201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (12755452924328652463137267052364517312270474010284895718703875200845064593905323635661034952068596412428109384765625 : Int) * (104987882579398050872025 : Int) * (1888117147174291500095993363172948642944935682247843209519345938187055518044725510693069389345002925152862375745535908767392151021558846125081237201 : Int) = (1339167993866456056364757375703256341204134198734779341464996265218107949783045586882295581166857411651327913246326164423774918281494140625 : Int) * 537061615183040303367922425852998791680110334568957226897039393056882416509968877764232323629134810410589140172807584600249 * 3515643445362944170425049 := rfl
  have hBridge15 : (q11EdgeS003G023082E0LogP5 * (q11EdgeS003G023082E0LogY ^ 2)) = N3.frac (1339167993866456056364757375703256341204134198734779341464996265218107949783045586882295581166857411651327913246326164423774918281494140625) (1888117147174291500095993363172948642944935682247843209519345938187055518044725510693069389345002925152862375745535908767392151021558846125081237201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1888117147174291500095993363172948642944935682247843209519345938187055518044725510693069389345002925152862375745535908767392151021558846125081237201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1888117147174291500095993363172948642944935682247843209519345938187055518044725510693069389345002925152862375745535908767392151021558846125081237201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1339167993866456056364757375703256341204134198734779341464996265218107949783045586882295581166857411651327913246326164423774918281494140625 : Int) * 1888117147174291500095993363172948642944935682247843209519345938187055518044725510693069389345002925152862375745535908767392151021558846125081237201 = (1339167993866456056364757375703256341204134198734779341464996265218107949783045586882295581166857411651327913246326164423774918281494140625 : Int) * 1888117147174291500095993363172948642944935682247843209519345938187055518044725510693069389345002925152862375745535908767392151021558846125081237201 := rfl
  have hBridge19 : (q11EdgeS003G023082E0LogP5 * (q11EdgeS003G023082E0LogY ^ 2)) = q11EdgeS003G023082E0LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G023082E0LogY ^ 2) 5 q11EdgeS003G023082E0LogP5 q11EdgeS003G023082E0LogP6 q11EdgeS003G023082E0LogP5_exact hBridge19
def q11EdgeS003G023082E0LogPositive : QI := ⟨((475626599029 : Rat) / 274877906944), ((951253198337 : Rat) / 549755813888)⟩
theorem q11EdgeS003G023082E0LogPositive_exact : logPos q11EdgeS003G023082E0LogArgument q11EdgeS003G023082E0LogK = q11EdgeS003G023082E0LogPositive := by
  refine q11LogPos082_exact q11EdgeS003G023082E0LogArgument q11EdgeS003G023082E0LogK q11EdgeS003G023082E0LogDown q11EdgeS003G023082E0LogUp q11EdgeS003G023082E0LogY q11EdgeS003G023082E0LogH0 q11EdgeS003G023082E0LogP6 q11EdgeS003G023082E0LogPositive
    q11EdgeS003G023082E0LogDown_exact q11EdgeS003G023082E0LogUp_exact q11EdgeS003G023082E0LogY_exact q11EdgeS003G023082E0LogH0_exact q11EdgeS003G023082E0LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G023082E0LogDown = N3.frac (775493290981) (1099511627776) := rfl
  have hBridge5 : q11EdgeS003G023082E0LogUp = N3.frac (387746645491) (549755813888) := rfl
  have hBridge6 : q11EdgeS003G023082E0LogY = N3.frac (-324018336795) (1875004918757) := rfl
  have hBridge7 : q11EdgeS003G023082E0LogH0 = N3.frac (41772931148581941457863993090280630566127364923474023346632440134752103250213830878159385404087955066862291432544305809897148) (41353744369094103359330026790680906959368495761809706471072033265379946071267603587845888919443380401615363793306184014219173) := rfl
  have hBridge8 : q11EdgeS003G023082E0LogP6 = N3.frac (1339167993866456056364757375703256341204134198734779341464996265218107949783045586882295581166857411651327913246326164423774918281494140625) (1888117147174291500095993363172948642944935682247843209519345938187055518044725510693069389345002925152862375745535908767392151021558846125081237201) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (775493290981 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 775493290980 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS003G023082E0LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1875004918757 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1875004918756 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-324018336795 : Int) * 1 < (0 : Int) * 1875004918757 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 324018336794 rfl
  have hBridge16 : q11EdgeS003G023082E0LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS003G023082E0LogY) = N3.frac (324018336795) (1875004918757) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-324018336795) (1875004918757))
  have hInt18 : (1875004918757 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (41353744369094103359330026790680906959368495761809706471072033265379946071267603587845888919443380401615363793306184014219173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (77538474101071035490948357660611287398061802295897307505086434903448527204094154397235062666037381987592261220831060898006712603656727961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-324018336795 : Int) * (41772931148581941457863993090280630566127364923474023346632440134752103250213830878159385404087955066862291432544305809897148 : Int) * (77538474101071035490948357660611287398061802295897307505086434903448527204094154397235062666037381987592261220831060898006712603656727961 : Int) = (-13535195673815569693949148614430102195840428046640075498162843016654782174762399209246618349551978194657412689275583903670729344973960660 : Int) * 1875004918757 * 41353744369094103359330026790680906959368495761809706471072033265379946071267603587845888919443380401615363793306184014219173 := rfl
  have hBridge22 : (q11EdgeS003G023082E0LogY * q11EdgeS003G023082E0LogH0) = N3.frac (-13535195673815569693949148614430102195840428046640075498162843016654782174762399209246618349551978194657412689275583903670729344973960660) (77538474101071035490948357660611287398061802295897307505086434903448527204094154397235062666037381987592261220831060898006712603656727961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (77538474101071035490948357660611287398061802295897307505086434903448527204094154397235062666037381987592261220831060898006712603656727961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (77538474101071035490948357660611287398061802295897307505086434903448527204094154397235062666037381987592261220831060898006712603656727961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-13535195673815569693949148614430102195840428046640075498162843016654782174762399209246618349551978194657412689275583903670729344973960660 : Int) * (77538474101071035490948357660611287398061802295897307505086434903448527204094154397235062666037381987592261220831060898006712603656727961 : Int) = (-27070391347631139387898297228860204391680856093280150996325686033309564349524798418493236699103956389314825378551167807341458689947921320 : Int) * 1 * 77538474101071035490948357660611287398061802295897307505086434903448527204094154397235062666037381987592261220831060898006712603656727961 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS003G023082E0LogY * q11EdgeS003G023082E0LogH0)) = N3.frac (-27070391347631139387898297228860204391680856093280150996325686033309564349524798418493236699103956389314825378551167807341458689947921320) (77538474101071035490948357660611287398061802295897307505086434903448527204094154397235062666037381987592261220831060898006712603656727961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1875004918757 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1888117147174291500095993363172948642944935682247843209519345938187055518044725510693069389345002925152862375745535908767392151021558846125081237201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3540228938141231046256523693617305766005102530117707624203295359850197975480499103669423905131790811120170070640760563923830284136937418834252609418086051079157 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (324018336795 : Int) * (1339167993866456056364757375703256341204134198734779341464996265218107949783045586882295581166857411651327913246326164423774918281494140625 : Int) * (3540228938141231046256523693617305766005102530117707624203295359850197975480499103669423905131790811120170070640760563923830284136937418834252609418086051079157 : Int) = (433914986061705852724263458729078063142500590652023195542813468566858045805469812151266083641263063900181924903232652940683248577006771072850341796875 : Int) * 1875004918757 * 1888117147174291500095993363172948642944935682247843209519345938187055518044725510693069389345002925152862375745535908767392151021558846125081237201 := rfl
  have hBridge32 : ((-q11EdgeS003G023082E0LogY) * q11EdgeS003G023082E0LogP6) = N3.frac (433914986061705852724263458729078063142500590652023195542813468566858045805469812151266083641263063900181924903232652940683248577006771072850341796875) (3540228938141231046256523693617305766005102530117707624203295359850197975480499103669423905131790811120170070640760563923830284136937418834252609418086051079157) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1875004918757 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1875004918757 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (3515643445362944170425049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-324018336795 : Int) * (-324018336795 : Int) * (3515643445362944170425049 : Int) = (104987882579398050872025 : Int) * 1875004918757 * 1875004918757 := rfl
  have hBridge37 : (q11EdgeS003G023082E0LogY * q11EdgeS003G023082E0LogY) = N3.frac (104987882579398050872025) (3515643445362944170425049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS003G023082E0LogY ^ 2) = (q11EdgeS003G023082E0LogY * q11EdgeS003G023082E0LogY) := pow_two q11EdgeS003G023082E0LogY
  have hBridge39 : (q11EdgeS003G023082E0LogY ^ 2) = N3.frac (104987882579398050872025) (3515643445362944170425049) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (3515643445362944170425049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (3515643445362944170425049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 3515643445362944170425049 - (104987882579398050872025 : Int) * 1) * (3515643445362944170425049 : Int) = (3410655562783546119553024 : Int) * 1 * 3515643445362944170425049 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS003G023082E0LogY ^ 2)) = N3.frac (3410655562783546119553024) (3515643445362944170425049) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (3540228938141231046256523693617305766005102530117707624203295359850197975480499103669423905131790811120170070640760563923830284136937418834252609418086051079157 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3515643445362944170425049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (3434506857435920101977393213161607133635352103577835734235957760587584593547898579866170620784366606493143737429940879019089759034701452954655165129934956920832 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3410655562783546119553024 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (433914986061705852724263458729078063142500590652023195542813468566858045805469812151266083641263063900181924903232652940683248577006771072850341796875 : Int) * 3515643445362944170425049 * (3434506857435920101977393213161607133635352103577835734235957760587584593547898579866170620784366606493143737429940879019089759034701452954655165129934956920832 : Int) = (433914986061705852724263458729078063142500590652023195542813468566858045805469812151266083641263063900181924903232652940683248577006771072850341796875 : Int) * 3540228938141231046256523693617305766005102530117707624203295359850197975480499103669423905131790811120170070640760563923830284136937418834252609418086051079157 * (3410655562783546119553024 : Int) := rfl
  have hBridge50 : (((-q11EdgeS003G023082E0LogY) * q11EdgeS003G023082E0LogP6) / ((1 : Rat) - (q11EdgeS003G023082E0LogY ^ 2))) = N3.frac (433914986061705852724263458729078063142500590652023195542813468566858045805469812151266083641263063900181924903232652940683248577006771072850341796875) (3434506857435920101977393213161607133635352103577835734235957760587584593547898579866170620784366606493143737429940879019089759034701452954655165129934956920832) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (3434506857435920101977393213161607133635352103577835734235957760587584593547898579866170620784366606493143737429940879019089759034701452954655165129934956920832 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (1717253428717960050988696606580803566817676051788917867117978880293792296773949289933085310392183303246571868714970439509544879517350726477327582564967478460416 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (433914986061705852724263458729078063142500590652023195542813468566858045805469812151266083641263063900181924903232652940683248577006771072850341796875 : Int) * (1717253428717960050988696606580803566817676051788917867117978880293792296773949289933085310392183303246571868714970439509544879517350726477327582564967478460416 : Int) = (433914986061705852724263458729078063142500590652023195542813468566858045805469812151266083641263063900181924903232652940683248577006771072850341796875 : Int) * 1 * 3434506857435920101977393213161607133635352103577835734235957760587584593547898579866170620784366606493143737429940879019089759034701452954655165129934956920832 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS003G023082E0LogY) * q11EdgeS003G023082E0LogP6) / ((1 : Rat) - (q11EdgeS003G023082E0LogY ^ 2)))) = N3.frac (433914986061705852724263458729078063142500590652023195542813468566858045805469812151266083641263063900181924903232652940683248577006771072850341796875) (1717253428717960050988696606580803566817676051788917867117978880293792296773949289933085310392183303246571868714970439509544879517350726477327582564967478460416) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge61 : (q11EdgeS003G023082E0LogK : Rat) = (3 : Rat) := by simp only [q11EdgeS003G023082E0LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS003G023082E0LogK : Rat) = N3.frac (3) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (3 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS003G023082E0LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((387746645491 : Int) * 1099511627776 - (775493290981 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS003G023082E0LogUp - q11EdgeS003G023082E0LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (775493290981 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (775493290981 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (775493290981 : Int) = (1 : Int) * 1099511627776 * (775493290981 : Int) := rfl
  have hBridge77 : ((q11EdgeS003G023082E0LogUp - q11EdgeS003G023082E0LogDown) / q11EdgeS003G023082E0LogDown) = N3.frac (1) (775493290981) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (77538474101071035490948357660611287398061802295897307505086434903448527204094154397235062666037381987592261220831060898006712603656727961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (1717253428717960050988696606580803566817676051788917867117978880293792296773949289933085310392183303246571868714970439509544879517350726477327582564967478460416 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (132228514011282923926129638706721874644961055987746675768084373782622006851594095324847568900198114349986033891052723842234955722836005938754223857502495841452032 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-27070391347631139387898297228860204391680856093280150996325686033309564349524798418493236699103956389314825378551167807341458689947921320 : Int) * 1717253428717960050988696606580803566817676051788917867117978880293792296773949289933085310392183303246571868714970439509544879517350726477327582564967478460416 - (433914986061705852724263458729078063142500590652023195542813468566858045805469812151266083641263063900181924903232652940683248577006771072850341796875 : Int) * 77538474101071035490948357660611287398061802295897307505086434903448527204094154397235062666037381987592261220831060898006712603656727961) * (132228514011282923926129638706721874644961055987746675768084373782622006851594095324847568900198114349986033891052723842234955722836005938754223857502495841452032 : Int) = (-46163890451674314513226719734522962631228047979377052566110846399800696925902017450770508144187860860048318962860231645786617217718676155525072749086034478395215 : Int) * 77538474101071035490948357660611287398061802295897307505086434903448527204094154397235062666037381987592261220831060898006712603656727961 * 1717253428717960050988696606580803566817676051788917867117978880293792296773949289933085310392183303246571868714970439509544879517350726477327582564967478460416 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS003G023082E0LogY * q11EdgeS003G023082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS003G023082E0LogY) * q11EdgeS003G023082E0LogP6) / ((1 : Rat) - (q11EdgeS003G023082E0LogY ^ 2))))) = N3.frac (-46163890451674314513226719734522962631228047979377052566110846399800696925902017450770508144187860860048318962860231645786617217718676155525072749086034478395215) (132228514011282923926129638706721874644961055987746675768084373782622006851594095324847568900198114349986033891052723842234955722836005938754223857502495841452032) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (3 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (2079441541679835928251 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS003G023082E0LogK : Rat) * L2.lo) = N3.frac (2079441541679835928251) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (132228514011282923926129638706721874644961055987746675768084373782622006851594095324847568900198114349986033891052723842234955722836005938754223857502495841452032 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (63051468854562246287407702782975137064438369745133722194711863414107325959965751326011452150439316916459099717642175599210241185586932153107749871016738816000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-46163890451674314513226719734522962631228047979377052566110846399800696925902017450770508144187860860048318962860231645786617217718676155525072749086034478395215 : Int) * 1000000000000000000000 + (2079441541679835928251 : Int) * 132228514011282923926129638706721874644961055987746675768084373782622006851594095324847568900198114349986033891052723842234955722836005938754223857502495841452032) * (63051468854562246287407702782975137064438369745133722194711863414107325959965751326011452150439316916459099717642175599210241185586932153107749871016738816000000000000000000000 : Int) = (109099185265532319434557415207987680303023396955163065227449810714430797897666095046351132351866773432506426299548754392703844981913546240957862331884501607996058135311184643941 : Int) * 132228514011282923926129638706721874644961055987746675768084373782622006851594095324847568900198114349986033891052723842234955722836005938754223857502495841452032 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS003G023082E0LogY * q11EdgeS003G023082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS003G023082E0LogY) * q11EdgeS003G023082E0LogP6) / ((1 : Rat) - (q11EdgeS003G023082E0LogY ^ 2))))) + ((q11EdgeS003G023082E0LogK : Rat) * L2.lo)) = N3.frac (109099185265532319434557415207987680303023396955163065227449810714430797897666095046351132351866773432506426299548754392703844981913546240957862331884501607996058135311184643941) (63051468854562246287407702782975137064438369745133722194711863414107325959965751326011452150439316916459099717642175599210241185586932153107749871016738816000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (77538474101071035490948357660611287398061802295897307505086434903448527204094154397235062666037381987592261220831060898006712603656727961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1717253428717960050988696606580803566817676051788917867117978880293792296773949289933085310392183303246571868714970439509544879517350726477327582564967478460416 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (132228514011282923926129638706721874644961055987746675768084373782622006851594095324847568900198114349986033891052723842234955722836005938754223857502495841452032 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-27070391347631139387898297228860204391680856093280150996325686033309564349524798418493236699103956389314825378551167807341458689947921320 : Int) * 1717253428717960050988696606580803566817676051788917867117978880293792296773949289933085310392183303246571868714970439509544879517350726477327582564967478460416 + (433914986061705852724263458729078063142500590652023195542813468566858045805469812151266083641263063900181924903232652940683248577006771072850341796875 : Int) * 77538474101071035490948357660611287398061802295897307505086434903448527204094154397235062666037381987592261220831060898006712603656727961) * (132228514011282923926129638706721874644961055987746675768084373782622006851594095324847568900198114349986033891052723842234955722836005938754223857502495841452032 : Int) = (-46163890384851406659724018414986389986950026255431961605699274286207422766605878396728157072892883979293807122232215210688788664853455874666030003867081841676465 : Int) * 77538474101071035490948357660611287398061802295897307505086434903448527204094154397235062666037381987592261220831060898006712603656727961 * 1717253428717960050988696606580803566817676051788917867117978880293792296773949289933085310392183303246571868714970439509544879517350726477327582564967478460416 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS003G023082E0LogY * q11EdgeS003G023082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS003G023082E0LogY) * q11EdgeS003G023082E0LogP6) / ((1 : Rat) - (q11EdgeS003G023082E0LogY ^ 2))))) = N3.frac (-46163890384851406659724018414986389986950026255431961605699274286207422766605878396728157072892883979293807122232215210688788664853455874666030003867081841676465) (132228514011282923926129638706721874644961055987746675768084373782622006851594095324847568900198114349986033891052723842234955722836005938754223857502495841452032) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (132228514011282923926129638706721874644961055987746675768084373782622006851594095324847568900198114349986033891052723842234955722836005938754223857502495841452032 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (775493290981 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (132228514011282923926129638706721874644961055987746675768084373782622006851594095324847568900198114349986033891052723842234955722836005938754223857502495841452032 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-46163890384851406659724018414986389986950026255431961605699274286207422766605878396728157072892883979293807122232215210688788664853455874666030003867081841676465 : Int) * 775493290981 + (1 : Int) * 132228514011282923926129638706721874644961055987746675768084373782622006851594095324847568900198114349986033891052723842234955722836005938754223857502495841452032) * (132228514011282923926129638706721874644961055987746675768084373782622006851594095324847568900198114349986033891052723842234955722836005938754223857502495841452032 : Int) = (-46163890384680897751975746749831072994859281143499477829879653601044516351725343693644150309147143595562534865950529071948995543318519184888787555686415594786993 : Int) * 132228514011282923926129638706721874644961055987746675768084373782622006851594095324847568900198114349986033891052723842234955722836005938754223857502495841452032 * 775493290981 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS003G023082E0LogY * q11EdgeS003G023082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS003G023082E0LogY) * q11EdgeS003G023082E0LogP6) / ((1 : Rat) - (q11EdgeS003G023082E0LogY ^ 2))))) + ((q11EdgeS003G023082E0LogUp - q11EdgeS003G023082E0LogDown) / q11EdgeS003G023082E0LogDown)) = N3.frac (-46163890384680897751975746749831072994859281143499477829879653601044516351725343693644150309147143595562534865950529071948995543318519184888787555686415594786993) (132228514011282923926129638706721874644961055987746675768084373782622006851594095324847568900198114349986033891052723842234955722836005938754223857502495841452032) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (3 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (1039720770839917964127 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS003G023082E0LogK : Rat) * L2.hi) = N3.frac (1039720770839917964127) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (132228514011282923926129638706721874644961055987746675768084373782622006851594095324847568900198114349986033891052723842234955722836005938754223857502495841452032 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (63051468854562246287407702782975137064438369745133722194711863414107325959965751326011452150439316916459099717642175599210241185586932153107749871016738816000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-46163890384680897751975746749831072994859281143499477829879653601044516351725343693644150309147143595562534865950529071948995543318519184888787555686415594786993 : Int) * 500000000000000000000 + (1039720770839917964127 : Int) * 132228514011282923926129638706721874644961055987746675768084373782622006851594095324847568900198114349986033891052723842234955722836005938754223857502495841452032) * (63051468854562246287407702782975137064438369745133722194711863414107325959965751326011452150439316916459099717642175599210241185586932153107749871016738816000000000000000000000 : Int) = (109099185297477269901499085876935729089256896363883911575337839797072123181422793119964405903614810556406041970520766396072022289077411875000120623399912461107556334570230954139 : Int) * 132228514011282923926129638706721874644961055987746675768084373782622006851594095324847568900198114349986033891052723842234955722836005938754223857502495841452032 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS003G023082E0LogY * q11EdgeS003G023082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS003G023082E0LogY) * q11EdgeS003G023082E0LogP6) / ((1 : Rat) - (q11EdgeS003G023082E0LogY ^ 2))))) + ((q11EdgeS003G023082E0LogUp - q11EdgeS003G023082E0LogDown) / q11EdgeS003G023082E0LogDown)) + ((q11EdgeS003G023082E0LogK : Rat) * L2.hi)) = N3.frac (109099185297477269901499085876935729089256896363883911575337839797072123181422793119964405903614810556406041970520766396072022289077411875000120623399912461107556334570230954139) (63051468854562246287407702782975137064438369745133722194711863414107325959965751326011452150439316916459099717642175599210241185586932153107749871016738816000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (63051468854562246287407702782975137064438369745133722194711863414107325959965751326011452150439316916459099717642175599210241185586932153107749871016738816000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1902506396116 : Int) * 63051468854562246287407702782975137064438369745133722194711863414107325959965751326011452150439316916459099717642175599210241185586932153107749871016738816000000000000000000000 ≤ (109099185265532319434557415207987680303023396955163065227449810714430797897666095046351132351866773432506426299548754392703844981913546240957862331884501607996058135311184643941 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 27397599577394127849140270435769632979696694585015758962731664441195185700767662185768156178736004672138432495926160167583093866595597417623903094826499091527892158463885705216 rfl
  have hInt115 : (109099185265532319434557415207987680303023396955163065227449810714430797897666095046351132351866773432506426299548754392703844981913546240957862331884501607996058135311184643941 : Int) * 1099511627776 < ((1902506396116 : Int)+1) * 63051468854562246287407702782975137064438369745133722194711863414107325959965751326011452150439316916459099717642175599210241185586932153107749871016738816000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 35653869277168118438267432347205504084741675160117963231980198972912140259198089140243295971703312244320667221716015431627147318991334735483846776190239724472107841536114294783 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS003G023082E0LogY * q11EdgeS003G023082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS003G023082E0LogY) * q11EdgeS003G023082E0LogP6) / ((1 : Rat) - (q11EdgeS003G023082E0LogY ^ 2))))) + ((q11EdgeS003G023082E0LogK : Rat) * L2.lo))) = N3.frac (1902506396116) 1099511627776 := root129_rdn_cert (1902506396116 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (63051468854562246287407702782975137064438369745133722194711863414107325959965751326011452150439316916459099717642175599210241185586932153107749871016738816000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1902506396674 : Int)-1) * 63051468854562246287407702782975137064438369745133722194711863414107325959965751326011452150439316916459099717642175599210241185586932153107749871016738816000000000000000000000 < (109099185297477269901499085876935729089256896363883911575337839797072123181422793119964405903614810556406041970520766396072022289077411875000120623399912461107556334570230954139 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 31573934716950539423033758849274282990916044496284132947615331092646817261338050399842576695780301415655239730389777045405002749024121011749341832543198068934697777633494564863 rfl
  have hInt119 : (109099185297477269901499085876935729089256896363883911575337839797072123181422793119964405903614810556406041970520766396072022289077411875000120623399912461107556334570230954139 : Int) * 1099511627776 ≤ (1902506396674 : Int) * 63051468854562246287407702782975137064438369745133722194711863414107325959965751326011452150439316916459099717642175599210241185586932153107749871016738816000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 31477534137611706864373943933700854073522325248849589247096532321460508698627700926168875454659015500803859987252398553805238436562811141358408038473540747065302222366505435136 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS003G023082E0LogY * q11EdgeS003G023082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS003G023082E0LogY) * q11EdgeS003G023082E0LogP6) / ((1 : Rat) - (q11EdgeS003G023082E0LogY ^ 2))))) + ((q11EdgeS003G023082E0LogUp - q11EdgeS003G023082E0LogDown) / q11EdgeS003G023082E0LogDown)) + ((q11EdgeS003G023082E0LogK : Rat) * L2.hi))) = N3.frac (1902506396674) 1099511627776 := root129_rup_cert (1902506396674 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS003G023082E0LogPositive.lo = N3.frac (475626599029) (274877906944) := rfl
  have hBridge122 : q11EdgeS003G023082E0LogPositive.hi = N3.frac (951253198337) (549755813888) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1902506396116 : Int) * 274877906944 = (475626599029 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS003G023082E0LogY * q11EdgeS003G023082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS003G023082E0LogY) * q11EdgeS003G023082E0LogP6) / ((1 : Rat) - (q11EdgeS003G023082E0LogY ^ 2))))) + ((q11EdgeS003G023082E0LogK : Rat) * L2.lo))) = q11EdgeS003G023082E0LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1902506396674 : Int) * 549755813888 = (951253198337 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS003G023082E0LogY * q11EdgeS003G023082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS003G023082E0LogY) * q11EdgeS003G023082E0LogP6) / ((1 : Rat) - (q11EdgeS003G023082E0LogY ^ 2))))) + ((q11EdgeS003G023082E0LogUp - q11EdgeS003G023082E0LogDown) / q11EdgeS003G023082E0LogDown)) + ((q11EdgeS003G023082E0LogK : Rat) * L2.hi))) = q11EdgeS003G023082E0LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS003G023082E0LogValue : QI := ⟨((475626599029 : Rat) / 274877906944), ((951253198337 : Rat) / 549755813888)⟩
theorem q11EdgeS003G023082E0LogValue_exact : logI q11EdgeS003G023082E0LogArgument = q11EdgeS003G023082E0LogValue := by
  refine q11LogI082_exact q11EdgeS003G023082E0LogArgument q11EdgeS003G023082E0LogK q11EdgeS003G023082E0LogPositive q11EdgeS003G023082E0LogValue q11EdgeS003G023082E0LogK_exact q11EdgeS003G023082E0LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G023082E0LogArgument = N3.frac (147204077106386716097053414721012319676608161) (26088651622897043640572477753245104025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (26088651622897043640572477753245104025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 26088651622897043640572477753245104024999999 rfl
  have hInt7 : (0 : Int) * 26088651622897043640572477753245104025000000 < (147204077106386716097053414721012319676608161 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 147204077106386716097053414721012319676608160 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS003G023082E0LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G023082E0LogPositive.lo = N3.frac (475626599029) (274877906944) := rfl
  have hBridge10 : q11EdgeS003G023082E0LogPositive.hi = N3.frac (951253198337) (549755813888) := rfl
  have hBridge11 : q11EdgeS003G023082E0LogValue.lo = N3.frac (475626599029) (274877906944) := rfl
  have hBridge12 : q11EdgeS003G023082E0LogValue.hi = N3.frac (951253198337) (549755813888) := rfl
  have hInt13 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (475626599029 : Int) * 274877906944 = (475626599029 : Int) * 274877906944 := rfl
  have hBridge16 : q11EdgeS003G023082E0LogPositive.lo = q11EdgeS003G023082E0LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (951253198337 : Int) * 549755813888 = (951253198337 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS003G023082E0LogPositive.hi = q11EdgeS003G023082E0LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS003G023082E0AtanMagnitude : Rat := ((12015822690534566044369 : Rat) / 1680500573050000000000)
def q11EdgeS003G023082E0AtanReduced : Rat := ((1680500573050000000000 : Rat) / 12015822690534566044369)
def q11EdgeS003G023082E0AtanRatio : Rat := ((-5293820398334566044369 : Rat) / 49743791335188264177476)
def q11EdgeS003G023082E0AtanDown : Rat := ((-14626491385 : Rat) / 137438953472)
def q11EdgeS003G023082E0AtanUp : Rat := ((-117011931079 : Rat) / 1099511627776)
def q11EdgeS003G023082E0AtanIndex : Nat := 1
theorem q11EdgeS003G023082E0AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS003G023082E0AtanArgument = q11EdgeS003G023082E0AtanMagnitude := by
  have hBridge1 : q11EdgeS003G023082E0AtanArgument = N3.frac (12015822690534566044369) (1680500573050000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1680500573050000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1680500573049999999999 rfl
  have hInt5 : (0 : Int) * 1680500573050000000000 ≤ (12015822690534566044369 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 12015822690534566044369 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS003G023082E0AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS003G023082E0AtanMagnitude = N3.frac (12015822690534566044369) (1680500573050000000000) := rfl
  have hInt8 : (1680500573050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (1680500573050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (12015822690534566044369 : Int) * 1680500573050000000000 = (12015822690534566044369 : Int) * 1680500573050000000000 := rfl
  have hBridge11 : q11EdgeS003G023082E0AtanArgument = q11EdgeS003G023082E0AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS003G023082E0AtanReduced_exact : q11AtanPArg082 q11EdgeS003G023082E0AtanMagnitude = q11EdgeS003G023082E0AtanReduced := by
  have hBridge1 : q11EdgeS003G023082E0AtanMagnitude = N3.frac (12015822690534566044369) (1680500573050000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1680500573050000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1680500573049999999999 rfl
  have hInt5 : (1 : Int) * 1680500573050000000000 < (12015822690534566044369 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10335322117484566044368 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS003G023082E0AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1680500573050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (12015822690534566044369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (12015822690534566044369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 1680500573050000000000 * (12015822690534566044369 : Int) = (1680500573050000000000 : Int) * 1 * (12015822690534566044369 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS003G023082E0AtanMagnitude) = N3.frac (1680500573050000000000) (12015822690534566044369) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS003G023082E0AtanReduced = N3.frac (1680500573050000000000) (12015822690534566044369) := rfl
  have hInt14 : (12015822690534566044369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (12015822690534566044369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1680500573050000000000 : Int) * 12015822690534566044369 = (1680500573050000000000 : Int) * 12015822690534566044369 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS003G023082E0AtanMagnitude) = q11EdgeS003G023082E0AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS003G023082E0AtanIndex_exact : atIdx q11EdgeS003G023082E0AtanReduced = q11EdgeS003G023082E0AtanIndex := by
  have hBridge1 : q11EdgeS003G023082E0AtanReduced = N3.frac (1680500573050000000000) (12015822690534566044369) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (12015822690534566044369 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12015822690534566044368 rfl
  have hInt12 : (1 : Int) * 12015822690534566044369 ≤ (1680500573050000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1428181893865433955631 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS003G023082E0AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (12015822690534566044369 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12015822690534566044368 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (1680500573050000000000 : Int) * 8 < (3 : Int) * 12015822690534566044369 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 22603463487203698133106 rfl
  have hBridge25 : q11EdgeS003G023082E0AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS003G023082E0AtanIndex]
theorem q11EdgeS003G023082E0AtanRatio_exact : (q11EdgeS003G023082E0AtanReduced - (q11EdgeS003G023082E0AtanIndex : Rat) / 4) / (1 + q11EdgeS003G023082E0AtanReduced * ((q11EdgeS003G023082E0AtanIndex : Rat) / 4)) = q11EdgeS003G023082E0AtanRatio := by
  have hBridge1 : q11EdgeS003G023082E0AtanReduced = N3.frac (1680500573050000000000) (12015822690534566044369) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS003G023082E0AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS003G023082E0AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS003G023082E0AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS003G023082E0AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (12015822690534566044369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (48063290762138264177476 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((1680500573050000000000 : Int) * 4 - (1 : Int) * 12015822690534566044369) * (48063290762138264177476 : Int) = (-5293820398334566044369 : Int) * 12015822690534566044369 * 4 := rfl
  have hBridge16 : (q11EdgeS003G023082E0AtanReduced - ((q11EdgeS003G023082E0AtanIndex : Rat) / (4 : Rat))) = N3.frac (-5293820398334566044369) (48063290762138264177476) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (12015822690534566044369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (12015822690534566044369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1680500573050000000000 : Int) * (1 : Int) * (12015822690534566044369 : Int) = (420125143262500000000 : Int) * 12015822690534566044369 * 4 := rfl
  have hBridge22 : (q11EdgeS003G023082E0AtanReduced * ((q11EdgeS003G023082E0AtanIndex : Rat) / (4 : Rat))) = N3.frac (420125143262500000000) (12015822690534566044369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (12015822690534566044369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (12015822690534566044369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 12015822690534566044369 + (420125143262500000000 : Int) * 1) * (12015822690534566044369 : Int) = (12435947833797066044369 : Int) * 1 * 12015822690534566044369 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS003G023082E0AtanReduced * ((q11EdgeS003G023082E0AtanIndex : Rat) / (4 : Rat)))) = N3.frac (12435947833797066044369) (12015822690534566044369) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (48063290762138264177476 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (12015822690534566044369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (49743791335188264177476 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (12435947833797066044369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-5293820398334566044369 : Int) * 12015822690534566044369 * (49743791335188264177476 : Int) = (-5293820398334566044369 : Int) * 48063290762138264177476 * (12435947833797066044369 : Int) := rfl
  have hBridge33 : ((q11EdgeS003G023082E0AtanReduced - ((q11EdgeS003G023082E0AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G023082E0AtanReduced * ((q11EdgeS003G023082E0AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-5293820398334566044369) (49743791335188264177476) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS003G023082E0AtanRatio = N3.frac (-5293820398334566044369) (49743791335188264177476) := rfl
  have hInt35 : (49743791335188264177476 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (49743791335188264177476 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-5293820398334566044369 : Int) * 49743791335188264177476 = (-5293820398334566044369 : Int) * 49743791335188264177476 := rfl
  have hBridge38 : ((q11EdgeS003G023082E0AtanReduced - ((q11EdgeS003G023082E0AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G023082E0AtanReduced * ((q11EdgeS003G023082E0AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS003G023082E0AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS003G023082E0AtanDown_exact : rdn q11EdgeS003G023082E0AtanRatio = q11EdgeS003G023082E0AtanDown := by
  have hBridge1 : q11EdgeS003G023082E0AtanRatio = N3.frac (-5293820398334566044369) (49743791335188264177476) := rfl
  have hInt2 : 0 < (49743791335188264177476 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-117011931080 : Int) * 49743791335188264177476 ≤ (-5293820398334566044369 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 44318915868917971560736 rfl
  have hInt4 : (-5293820398334566044369 : Int) * 1099511627776 < ((-117011931080 : Int)+1) * 49743791335188264177476 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5424875466270292616739 rfl
  have hBridge5 : (rdn q11EdgeS003G023082E0AtanRatio) = N3.frac (-117011931080) 1099511627776 := root129_rdn_cert (-117011931080 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G023082E0AtanDown = N3.frac (-14626491385) (137438953472) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-117011931080 : Int) * 137438953472 = (-14626491385 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS003G023082E0AtanRatio) = q11EdgeS003G023082E0AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS003G023082E0AtanUp_exact : rup q11EdgeS003G023082E0AtanRatio = q11EdgeS003G023082E0AtanUp := by
  have hBridge1 : q11EdgeS003G023082E0AtanRatio = N3.frac (-5293820398334566044369) (49743791335188264177476) := rfl
  have hInt2 : 0 < (49743791335188264177476 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-117011931079 : Int)-1) * 49743791335188264177476 < (-5293820398334566044369 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 44318915868917971560735 rfl
  have hInt4 : (-5293820398334566044369 : Int) * 1099511627776 ≤ (-117011931079 : Int) * 49743791335188264177476 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5424875466270292616740 rfl
  have hBridge5 : (rup q11EdgeS003G023082E0AtanRatio) = N3.frac (-117011931079) 1099511627776 := root129_rup_cert (-117011931079 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G023082E0AtanUp = N3.frac (-117011931079) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-117011931079 : Int) * 1099511627776 = (-117011931079 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS003G023082E0AtanRatio) = q11EdgeS003G023082E0AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS003G023082E0AtanH0 : Rat := ((150941058023097189185759803614322054783545840427380541457812381581734560058495428684755385948039921369627171351987 : Rat) / (63 * 2 ^ 370))
def q11EdgeS003G023082E0AtanH1 : Rat := ((2655587294615071648331993692922360615232034956986178803110753360271775885958427230875218141 : Rat) / (63 * 2 ^ 296))
def q11EdgeS003G023082E0AtanH2 : Rat := ((421214095080706028425793867601800732571878305570774348802313287682527 : Rat) / (315 * 2 ^ 222))
def q11EdgeS003G023082E0AtanH3 : Rat := ((3183281707504586012614627970504617773393919229 : Rat) / (63 * 2 ^ 148))
def q11EdgeS003G023082E0AtanH4 : Rat := ((18714428817649552403509 : Rat) / (9 * 2 ^ 74))
def q11EdgeS003G023082E0AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G023082E0AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G023082E0AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G023082E0AtanP1 : Rat := ((213934250235479218225 : Rat) / (1 * 2 ^ 74))
def q11EdgeS003G023082E0AtanP2 : Rat := ((45767863423816639938553874715857172150625 : Rat) / (1 * 2 ^ 148))
def q11EdgeS003G023082E0AtanP3 : Rat := ((9791313546454025701643483490407845686299487315038416945140625 : Rat) / (1 * 2 ^ 222))
def q11EdgeS003G023082E0AtanP4 : Rat := ((2094697322381133007276668601034849251001149882743499316509501461989557087687890625 : Rat) / (1 * 2 ^ 296))
def q11EdgeS003G023082E0AtanP5 : Rat := ((448127501133873591954288635704192856830083476908796041617462450397118643440488571064158507174306640625 : Rat) / (1 * 2 ^ 370))
def q11EdgeS003G023082E0AtanP6 : Rat := ((95869820964974110121674128062268258552926442350853008370373747734924401473264681034121225139690312019017687790801025390625 : Rat) / (1 * 2 ^ 444))
theorem q11EdgeS003G023082E0AtanH6_exact : hsum (-q11EdgeS003G023082E0AtanDown ^ 2) 6 0 = q11EdgeS003G023082E0AtanH6 := by
  have hBridge1 : q11EdgeS003G023082E0AtanDown = N3.frac (-14626491385) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-14626491385 : Int) * (-14626491385 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (213934250235479218225 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS003G023082E0AtanDown * q11EdgeS003G023082E0AtanDown) = N3.frac (213934250235479218225) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G023082E0AtanDown ^ 2) = (q11EdgeS003G023082E0AtanDown * q11EdgeS003G023082E0AtanDown) := pow_two q11EdgeS003G023082E0AtanDown
  have hBridge8 : (q11EdgeS003G023082E0AtanDown ^ 2) = N3.frac (213934250235479218225) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G023082E0AtanDown ^ 2)) = N3.frac (-213934250235479218225) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (213934250235479218225) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G023082E0AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS003G023082E0AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS003G023082E0AtanH5_exact : hsum (-q11EdgeS003G023082E0AtanDown ^ 2) 5 1 = q11EdgeS003G023082E0AtanH5 := by
  have hBridge1 : q11EdgeS003G023082E0AtanDown = N3.frac (-14626491385) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-14626491385 : Int) * (-14626491385 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (213934250235479218225 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS003G023082E0AtanDown * q11EdgeS003G023082E0AtanDown) = N3.frac (213934250235479218225) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G023082E0AtanDown ^ 2) = (q11EdgeS003G023082E0AtanDown * q11EdgeS003G023082E0AtanDown) := pow_two q11EdgeS003G023082E0AtanDown
  have hBridge8 : (q11EdgeS003G023082E0AtanDown ^ 2) = N3.frac (213934250235479218225) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G023082E0AtanDown ^ 2)) = N3.frac (-213934250235479218225) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (213934250235479218225) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G023082E0AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G023082E0AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-213934250235479218225 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS003G023082E0AtanDown ^ 2)) * q11EdgeS003G023082E0AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G023082E0AtanDown ^ 2)) * q11EdgeS003G023082E0AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G023082E0AtanDown ^ 2)) * q11EdgeS003G023082E0AtanH6)) = q11EdgeS003G023082E0AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G023082E0AtanDown ^ 2) 5 0 q11EdgeS003G023082E0AtanH6 q11EdgeS003G023082E0AtanH5 q11EdgeS003G023082E0AtanH6_exact hBridge33
private theorem root158SharedFracBridge_89eb11ff85aa8804 : q11EdgeS003G023082E0AtanH4 = N3.frac (18714428817649552403509) (((9 * 2 ^ 74 : Nat) : Int)) := by simp only [q11EdgeS003G023082E0AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G023082E0AtanH4_exact : hsum (-q11EdgeS003G023082E0AtanDown ^ 2) 4 2 = q11EdgeS003G023082E0AtanH4 := by
  have hBridge1 : q11EdgeS003G023082E0AtanDown = N3.frac (-14626491385) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-14626491385 : Int) * (-14626491385 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (213934250235479218225 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS003G023082E0AtanDown * q11EdgeS003G023082E0AtanDown) = N3.frac (213934250235479218225) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G023082E0AtanDown ^ 2) = (q11EdgeS003G023082E0AtanDown * q11EdgeS003G023082E0AtanDown) := pow_two q11EdgeS003G023082E0AtanDown
  have hBridge8 : (q11EdgeS003G023082E0AtanDown ^ 2) = N3.frac (213934250235479218225) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G023082E0AtanDown ^ 2)) = N3.frac (-213934250235479218225) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (213934250235479218225) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G023082E0AtanH4 = N3.frac (18714428817649552403509) (((9 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_89eb11ff85aa8804
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G023082E0AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt23 : (-213934250235479218225 : Int) * (1 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (-19448568203225383475 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS003G023082E0AtanDown ^ 2)) * q11EdgeS003G023082E0AtanH5) = N3.frac (-19448568203225383475) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt27 : (((9 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt28 : ((1 : Int) * ((1 * 2 ^ 74 : Nat) : Int) + (-19448568203225383475 : Int) * 9) * (((9 * 2 ^ 74 : Nat) : Int) : Int) = (18714428817649552403509 : Int) * 9 * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G023082E0AtanDown ^ 2)) * q11EdgeS003G023082E0AtanH5)) = N3.frac (18714428817649552403509) (((9 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((9 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt31 : (((9 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt32 : (18714428817649552403509 : Int) * ((9 * 2 ^ 74 : Nat) : Int) = (18714428817649552403509 : Int) * ((9 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G023082E0AtanDown ^ 2)) * q11EdgeS003G023082E0AtanH5)) = q11EdgeS003G023082E0AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G023082E0AtanDown ^ 2) 4 1 q11EdgeS003G023082E0AtanH5 q11EdgeS003G023082E0AtanH4 q11EdgeS003G023082E0AtanH5_exact hBridge33
private theorem root158SharedFracBridge_49c56ef7b5201a85 : q11EdgeS003G023082E0AtanH3 = N3.frac (3183281707504586012614627970504617773393919229) (((63 * 2 ^ 148 : Nat) : Int)) := by simp only [q11EdgeS003G023082E0AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G023082E0AtanH3_exact : hsum (-q11EdgeS003G023082E0AtanDown ^ 2) 3 3 = q11EdgeS003G023082E0AtanH3 := by
  have hBridge1 : q11EdgeS003G023082E0AtanDown = N3.frac (-14626491385) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-14626491385 : Int) * (-14626491385 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (213934250235479218225 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS003G023082E0AtanDown * q11EdgeS003G023082E0AtanDown) = N3.frac (213934250235479218225) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G023082E0AtanDown ^ 2) = (q11EdgeS003G023082E0AtanDown * q11EdgeS003G023082E0AtanDown) := pow_two q11EdgeS003G023082E0AtanDown
  have hBridge8 : (q11EdgeS003G023082E0AtanDown ^ 2) = N3.frac (213934250235479218225) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G023082E0AtanDown ^ 2)) = N3.frac (-213934250235479218225) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (213934250235479218225) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G023082E0AtanH3 = N3.frac (3183281707504586012614627970504617773393919229) (((63 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_49c56ef7b5201a85
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G023082E0AtanH4 = N3.frac (18714428817649552403509) (((9 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_89eb11ff85aa8804
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((9 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt22 : (((9 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt23 : (-213934250235479218225 : Int) * (18714428817649552403509 : Int) * (((9 * 2 ^ 148 : Nat) : Int) : Int) = (-4003657297689102823787922965249469066751525 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((9 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G023082E0AtanDown ^ 2)) * q11EdgeS003G023082E0AtanH4) = N3.frac (-4003657297689102823787922965249469066751525) (((9 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((9 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt27 : (((63 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt28 : ((1 : Int) * ((9 * 2 ^ 148 : Nat) : Int) + (-4003657297689102823787922965249469066751525 : Int) * 7) * (((63 * 2 ^ 148 : Nat) : Int) : Int) = (3183281707504586012614627970504617773393919229 : Int) * 7 * ((9 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G023082E0AtanDown ^ 2)) * q11EdgeS003G023082E0AtanH4)) = N3.frac (3183281707504586012614627970504617773393919229) (((63 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((63 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt31 : (((63 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt32 : (3183281707504586012614627970504617773393919229 : Int) * ((63 * 2 ^ 148 : Nat) : Int) = (3183281707504586012614627970504617773393919229 : Int) * ((63 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G023082E0AtanDown ^ 2)) * q11EdgeS003G023082E0AtanH4)) = q11EdgeS003G023082E0AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G023082E0AtanDown ^ 2) 3 2 q11EdgeS003G023082E0AtanH4 q11EdgeS003G023082E0AtanH3 q11EdgeS003G023082E0AtanH4_exact hBridge33
private theorem root158SharedFracBridge_29f0c03fadc8c0da : q11EdgeS003G023082E0AtanH2 = N3.frac (421214095080706028425793867601800732571878305570774348802313287682527) (((315 * 2 ^ 222 : Nat) : Int)) := by simp only [q11EdgeS003G023082E0AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G023082E0AtanH2_exact : hsum (-q11EdgeS003G023082E0AtanDown ^ 2) 2 4 = q11EdgeS003G023082E0AtanH2 := by
  have hBridge1 : q11EdgeS003G023082E0AtanDown = N3.frac (-14626491385) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-14626491385 : Int) * (-14626491385 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (213934250235479218225 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS003G023082E0AtanDown * q11EdgeS003G023082E0AtanDown) = N3.frac (213934250235479218225) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G023082E0AtanDown ^ 2) = (q11EdgeS003G023082E0AtanDown * q11EdgeS003G023082E0AtanDown) := pow_two q11EdgeS003G023082E0AtanDown
  have hBridge8 : (q11EdgeS003G023082E0AtanDown ^ 2) = N3.frac (213934250235479218225) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G023082E0AtanDown ^ 2)) = N3.frac (-213934250235479218225) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (213934250235479218225) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G023082E0AtanH2 = N3.frac (421214095080706028425793867601800732571878305570774348802313287682527) (((315 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_29f0c03fadc8c0da
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G023082E0AtanH3 = N3.frac (3183281707504586012614627970504617773393919229) (((63 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_49c56ef7b5201a85
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((63 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt22 : (((63 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt23 : (-213934250235479218225 : Int) * (3183281707504586012614627970504617773393919229 : Int) * (((63 * 2 ^ 222 : Nat) : Int) : Int) = (-681012985383309668042324003751690107581343816847933555013714748525 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((63 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G023082E0AtanDown ^ 2)) * q11EdgeS003G023082E0AtanH3) = N3.frac (-681012985383309668042324003751690107581343816847933555013714748525) (((63 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((63 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt27 : (((315 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt28 : ((1 : Int) * ((63 * 2 ^ 222 : Nat) : Int) + (-681012985383309668042324003751690107581343816847933555013714748525 : Int) * 5) * (((315 * 2 ^ 222 : Nat) : Int) : Int) = (421214095080706028425793867601800732571878305570774348802313287682527 : Int) * 5 * ((63 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G023082E0AtanDown ^ 2)) * q11EdgeS003G023082E0AtanH3)) = N3.frac (421214095080706028425793867601800732571878305570774348802313287682527) (((315 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((315 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt31 : (((315 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt32 : (421214095080706028425793867601800732571878305570774348802313287682527 : Int) * ((315 * 2 ^ 222 : Nat) : Int) = (421214095080706028425793867601800732571878305570774348802313287682527 : Int) * ((315 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G023082E0AtanDown ^ 2)) * q11EdgeS003G023082E0AtanH3)) = q11EdgeS003G023082E0AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G023082E0AtanDown ^ 2) 2 3 q11EdgeS003G023082E0AtanH3 q11EdgeS003G023082E0AtanH2 q11EdgeS003G023082E0AtanH3_exact hBridge33
private theorem root158SharedFracBridge_16667f70b8ae54bf : q11EdgeS003G023082E0AtanH1 = N3.frac (2655587294615071648331993692922360615232034956986178803110753360271775885958427230875218141) (((63 * 2 ^ 296 : Nat) : Int)) := by simp only [q11EdgeS003G023082E0AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G023082E0AtanH1_exact : hsum (-q11EdgeS003G023082E0AtanDown ^ 2) 1 5 = q11EdgeS003G023082E0AtanH1 := by
  have hBridge1 : q11EdgeS003G023082E0AtanDown = N3.frac (-14626491385) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-14626491385 : Int) * (-14626491385 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (213934250235479218225 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS003G023082E0AtanDown * q11EdgeS003G023082E0AtanDown) = N3.frac (213934250235479218225) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G023082E0AtanDown ^ 2) = (q11EdgeS003G023082E0AtanDown * q11EdgeS003G023082E0AtanDown) := pow_two q11EdgeS003G023082E0AtanDown
  have hBridge8 : (q11EdgeS003G023082E0AtanDown ^ 2) = N3.frac (213934250235479218225) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G023082E0AtanDown ^ 2)) = N3.frac (-213934250235479218225) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (213934250235479218225) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G023082E0AtanH1 = N3.frac (2655587294615071648331993692922360615232034956986178803110753360271775885958427230875218141) (((63 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_16667f70b8ae54bf
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G023082E0AtanH2 = N3.frac (421214095080706028425793867601800732571878305570774348802313287682527) (((315 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_29f0c03fadc8c0da
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((315 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt22 : (((63 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt23 : (-213934250235479218225 : Int) * (421214095080706028425793867601800732571878305570774348802313287682527 : Int) * (((63 * 2 ^ 296 : Nat) : Int) : Int) = (-18022424323941339895341273114948221148017309700362525849180979505849569980952195990490915 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((315 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G023082E0AtanDown ^ 2)) * q11EdgeS003G023082E0AtanH2) = N3.frac (-18022424323941339895341273114948221148017309700362525849180979505849569980952195990490915) (((63 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((63 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt27 : (((63 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt28 : ((1 : Int) * ((63 * 2 ^ 296 : Nat) : Int) + (-18022424323941339895341273114948221148017309700362525849180979505849569980952195990490915 : Int) * 3) * (((63 * 2 ^ 296 : Nat) : Int) : Int) = (2655587294615071648331993692922360615232034956986178803110753360271775885958427230875218141 : Int) * 3 * ((63 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G023082E0AtanDown ^ 2)) * q11EdgeS003G023082E0AtanH2)) = N3.frac (2655587294615071648331993692922360615232034956986178803110753360271775885958427230875218141) (((63 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((63 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt31 : (((63 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt32 : (2655587294615071648331993692922360615232034956986178803110753360271775885958427230875218141 : Int) * ((63 * 2 ^ 296 : Nat) : Int) = (2655587294615071648331993692922360615232034956986178803110753360271775885958427230875218141 : Int) * ((63 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G023082E0AtanDown ^ 2)) * q11EdgeS003G023082E0AtanH2)) = q11EdgeS003G023082E0AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G023082E0AtanDown ^ 2) 1 4 q11EdgeS003G023082E0AtanH2 q11EdgeS003G023082E0AtanH1 q11EdgeS003G023082E0AtanH2_exact hBridge33
private theorem root158SharedFracBridge_4f85baf22d447cf9 : q11EdgeS003G023082E0AtanH0 = N3.frac (150941058023097189185759803614322054783545840427380541457812381581734560058495428684755385948039921369627171351987) (((63 * 2 ^ 370 : Nat) : Int)) := by simp only [q11EdgeS003G023082E0AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G023082E0AtanH0_exact : hsum (-q11EdgeS003G023082E0AtanDown ^ 2) 0 6 = q11EdgeS003G023082E0AtanH0 := by
  have hBridge1 : q11EdgeS003G023082E0AtanDown = N3.frac (-14626491385) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-14626491385 : Int) * (-14626491385 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (213934250235479218225 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS003G023082E0AtanDown * q11EdgeS003G023082E0AtanDown) = N3.frac (213934250235479218225) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G023082E0AtanDown ^ 2) = (q11EdgeS003G023082E0AtanDown * q11EdgeS003G023082E0AtanDown) := pow_two q11EdgeS003G023082E0AtanDown
  have hBridge8 : (q11EdgeS003G023082E0AtanDown ^ 2) = N3.frac (213934250235479218225) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G023082E0AtanDown ^ 2)) = N3.frac (-213934250235479218225) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (213934250235479218225) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G023082E0AtanH0 = N3.frac (150941058023097189185759803614322054783545840427380541457812381581734560058495428684755385948039921369627171351987) (((63 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_4f85baf22d447cf9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G023082E0AtanH1 = N3.frac (2655587294615071648331993692922360615232034956986178803110753360271775885958427230875218141) (((63 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_16667f70b8ae54bf
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((63 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt22 : (((63 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt23 : (-213934250235479218225 : Int) * (2655587294615071648331993692922360615232034956986178803110753360271775885958427230875218141 : Int) * (((63 * 2 ^ 370 : Nat) : Int) : Int) = (-568121076808340011846368645751655526514192167792990041256373573751308569698191219974763835758277200369017819725 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((63 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G023082E0AtanDown ^ 2)) * q11EdgeS003G023082E0AtanH1) = N3.frac (-568121076808340011846368645751655526514192167792990041256373573751308569698191219974763835758277200369017819725) (((63 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((63 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt27 : (((63 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt28 : ((1 : Int) * ((63 * 2 ^ 370 : Nat) : Int) + (-568121076808340011846368645751655526514192167792990041256373573751308569698191219974763835758277200369017819725 : Int) * 1) * (((63 * 2 ^ 370 : Nat) : Int) : Int) = (150941058023097189185759803614322054783545840427380541457812381581734560058495428684755385948039921369627171351987 : Int) * 1 * ((63 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G023082E0AtanDown ^ 2)) * q11EdgeS003G023082E0AtanH1)) = N3.frac (150941058023097189185759803614322054783545840427380541457812381581734560058495428684755385948039921369627171351987) (((63 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((63 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt31 : (((63 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt32 : (150941058023097189185759803614322054783545840427380541457812381581734560058495428684755385948039921369627171351987 : Int) * ((63 * 2 ^ 370 : Nat) : Int) = (150941058023097189185759803614322054783545840427380541457812381581734560058495428684755385948039921369627171351987 : Int) * ((63 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G023082E0AtanDown ^ 2)) * q11EdgeS003G023082E0AtanH1)) = q11EdgeS003G023082E0AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G023082E0AtanDown ^ 2) 0 5 q11EdgeS003G023082E0AtanH1 q11EdgeS003G023082E0AtanH0 q11EdgeS003G023082E0AtanH1_exact hBridge33
theorem q11EdgeS003G023082E0AtanP0_exact : (q11EdgeS003G023082E0AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS003G023082E0AtanP0 := by
  have hBridge1 : q11EdgeS003G023082E0AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G023082E0AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_e793538d7330ec13 : q11EdgeS003G023082E0AtanP1 = N3.frac (213934250235479218225) (((1 * 2 ^ 74 : Nat) : Int)) := by simp only [q11EdgeS003G023082E0AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G023082E0AtanP1_exact : (q11EdgeS003G023082E0AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS003G023082E0AtanP1 := by
  have hBridge1 : q11EdgeS003G023082E0AtanP1 = N3.frac (213934250235479218225) (((1 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_e793538d7330ec13
  have hBridge2 : q11EdgeS003G023082E0AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G023082E0AtanDown = N3.frac (-14626491385) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-14626491385 : Int) * (-14626491385 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (213934250235479218225 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS003G023082E0AtanDown * q11EdgeS003G023082E0AtanDown) = N3.frac (213934250235479218225) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G023082E0AtanDown ^ 2) = (q11EdgeS003G023082E0AtanDown * q11EdgeS003G023082E0AtanDown) := pow_two q11EdgeS003G023082E0AtanDown
  have hBridge10 : (q11EdgeS003G023082E0AtanDown ^ 2) = N3.frac (213934250235479218225) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (213934250235479218225 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (213934250235479218225 : Int) * 1 * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G023082E0AtanP0 * (q11EdgeS003G023082E0AtanDown ^ 2)) = N3.frac (213934250235479218225) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (213934250235479218225 : Int) * ((1 * 2 ^ 74 : Nat) : Int) = (213934250235479218225 : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G023082E0AtanP0 * (q11EdgeS003G023082E0AtanDown ^ 2)) = q11EdgeS003G023082E0AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G023082E0AtanDown ^ 2) 0 q11EdgeS003G023082E0AtanP0 q11EdgeS003G023082E0AtanP1 q11EdgeS003G023082E0AtanP0_exact hBridge19
private theorem root158SharedFracBridge_ed746bb3bb3b24fe : q11EdgeS003G023082E0AtanP2 = N3.frac (45767863423816639938553874715857172150625) (((1 * 2 ^ 148 : Nat) : Int)) := by simp only [q11EdgeS003G023082E0AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G023082E0AtanP2_exact : (q11EdgeS003G023082E0AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS003G023082E0AtanP2 := by
  have hBridge1 : q11EdgeS003G023082E0AtanP2 = N3.frac (45767863423816639938553874715857172150625) (((1 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_ed746bb3bb3b24fe
  have hBridge2 : q11EdgeS003G023082E0AtanP1 = N3.frac (213934250235479218225) (((1 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_e793538d7330ec13
  have hBridge3 : q11EdgeS003G023082E0AtanDown = N3.frac (-14626491385) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-14626491385 : Int) * (-14626491385 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (213934250235479218225 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS003G023082E0AtanDown * q11EdgeS003G023082E0AtanDown) = N3.frac (213934250235479218225) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G023082E0AtanDown ^ 2) = (q11EdgeS003G023082E0AtanDown * q11EdgeS003G023082E0AtanDown) := pow_two q11EdgeS003G023082E0AtanDown
  have hBridge10 : (q11EdgeS003G023082E0AtanDown ^ 2) = N3.frac (213934250235479218225) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (213934250235479218225 : Int) * (213934250235479218225 : Int) * (((1 * 2 ^ 148 : Nat) : Int) : Int) = (45767863423816639938553874715857172150625 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G023082E0AtanP1 * (q11EdgeS003G023082E0AtanDown ^ 2)) = N3.frac (45767863423816639938553874715857172150625) (((1 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (45767863423816639938553874715857172150625 : Int) * ((1 * 2 ^ 148 : Nat) : Int) = (45767863423816639938553874715857172150625 : Int) * ((1 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G023082E0AtanP1 * (q11EdgeS003G023082E0AtanDown ^ 2)) = q11EdgeS003G023082E0AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G023082E0AtanDown ^ 2) 1 q11EdgeS003G023082E0AtanP1 q11EdgeS003G023082E0AtanP2 q11EdgeS003G023082E0AtanP1_exact hBridge19
private theorem root158SharedFracBridge_3b643a824ff4d9b9 : q11EdgeS003G023082E0AtanP3 = N3.frac (9791313546454025701643483490407845686299487315038416945140625) (((1 * 2 ^ 222 : Nat) : Int)) := by simp only [q11EdgeS003G023082E0AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G023082E0AtanP3_exact : (q11EdgeS003G023082E0AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS003G023082E0AtanP3 := by
  have hBridge1 : q11EdgeS003G023082E0AtanP3 = N3.frac (9791313546454025701643483490407845686299487315038416945140625) (((1 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_3b643a824ff4d9b9
  have hBridge2 : q11EdgeS003G023082E0AtanP2 = N3.frac (45767863423816639938553874715857172150625) (((1 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_ed746bb3bb3b24fe
  have hBridge3 : q11EdgeS003G023082E0AtanDown = N3.frac (-14626491385) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-14626491385 : Int) * (-14626491385 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (213934250235479218225 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS003G023082E0AtanDown * q11EdgeS003G023082E0AtanDown) = N3.frac (213934250235479218225) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G023082E0AtanDown ^ 2) = (q11EdgeS003G023082E0AtanDown * q11EdgeS003G023082E0AtanDown) := pow_two q11EdgeS003G023082E0AtanDown
  have hBridge10 : (q11EdgeS003G023082E0AtanDown ^ 2) = N3.frac (213934250235479218225) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (45767863423816639938553874715857172150625 : Int) * (213934250235479218225 : Int) * (((1 * 2 ^ 222 : Nat) : Int) : Int) = (9791313546454025701643483490407845686299487315038416945140625 : Int) * ((1 * 2 ^ 148 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G023082E0AtanP2 * (q11EdgeS003G023082E0AtanDown ^ 2)) = N3.frac (9791313546454025701643483490407845686299487315038416945140625) (((1 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (9791313546454025701643483490407845686299487315038416945140625 : Int) * ((1 * 2 ^ 222 : Nat) : Int) = (9791313546454025701643483490407845686299487315038416945140625 : Int) * ((1 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G023082E0AtanP2 * (q11EdgeS003G023082E0AtanDown ^ 2)) = q11EdgeS003G023082E0AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G023082E0AtanDown ^ 2) 2 q11EdgeS003G023082E0AtanP2 q11EdgeS003G023082E0AtanP3 q11EdgeS003G023082E0AtanP2_exact hBridge19
private theorem root158SharedFracBridge_82e9f411ba3c7ede : q11EdgeS003G023082E0AtanP4 = N3.frac (2094697322381133007276668601034849251001149882743499316509501461989557087687890625) (((1 * 2 ^ 296 : Nat) : Int)) := by simp only [q11EdgeS003G023082E0AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G023082E0AtanP4_exact : (q11EdgeS003G023082E0AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS003G023082E0AtanP4 := by
  have hBridge1 : q11EdgeS003G023082E0AtanP4 = N3.frac (2094697322381133007276668601034849251001149882743499316509501461989557087687890625) (((1 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_82e9f411ba3c7ede
  have hBridge2 : q11EdgeS003G023082E0AtanP3 = N3.frac (9791313546454025701643483490407845686299487315038416945140625) (((1 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_3b643a824ff4d9b9
  have hBridge3 : q11EdgeS003G023082E0AtanDown = N3.frac (-14626491385) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-14626491385 : Int) * (-14626491385 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (213934250235479218225 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS003G023082E0AtanDown * q11EdgeS003G023082E0AtanDown) = N3.frac (213934250235479218225) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G023082E0AtanDown ^ 2) = (q11EdgeS003G023082E0AtanDown * q11EdgeS003G023082E0AtanDown) := pow_two q11EdgeS003G023082E0AtanDown
  have hBridge10 : (q11EdgeS003G023082E0AtanDown ^ 2) = N3.frac (213934250235479218225) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (9791313546454025701643483490407845686299487315038416945140625 : Int) * (213934250235479218225 : Int) * (((1 * 2 ^ 296 : Nat) : Int) : Int) = (2094697322381133007276668601034849251001149882743499316509501461989557087687890625 : Int) * ((1 * 2 ^ 222 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G023082E0AtanP3 * (q11EdgeS003G023082E0AtanDown ^ 2)) = N3.frac (2094697322381133007276668601034849251001149882743499316509501461989557087687890625) (((1 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2094697322381133007276668601034849251001149882743499316509501461989557087687890625 : Int) * ((1 * 2 ^ 296 : Nat) : Int) = (2094697322381133007276668601034849251001149882743499316509501461989557087687890625 : Int) * ((1 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G023082E0AtanP3 * (q11EdgeS003G023082E0AtanDown ^ 2)) = q11EdgeS003G023082E0AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G023082E0AtanDown ^ 2) 3 q11EdgeS003G023082E0AtanP3 q11EdgeS003G023082E0AtanP4 q11EdgeS003G023082E0AtanP3_exact hBridge19
private theorem root158SharedFracBridge_9ae9c8fdf6efcd77 : q11EdgeS003G023082E0AtanP5 = N3.frac (448127501133873591954288635704192856830083476908796041617462450397118643440488571064158507174306640625) (((1 * 2 ^ 370 : Nat) : Int)) := by simp only [q11EdgeS003G023082E0AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G023082E0AtanP5_exact : (q11EdgeS003G023082E0AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS003G023082E0AtanP5 := by
  have hBridge1 : q11EdgeS003G023082E0AtanP5 = N3.frac (448127501133873591954288635704192856830083476908796041617462450397118643440488571064158507174306640625) (((1 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_9ae9c8fdf6efcd77
  have hBridge2 : q11EdgeS003G023082E0AtanP4 = N3.frac (2094697322381133007276668601034849251001149882743499316509501461989557087687890625) (((1 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_82e9f411ba3c7ede
  have hBridge3 : q11EdgeS003G023082E0AtanDown = N3.frac (-14626491385) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-14626491385 : Int) * (-14626491385 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (213934250235479218225 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS003G023082E0AtanDown * q11EdgeS003G023082E0AtanDown) = N3.frac (213934250235479218225) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G023082E0AtanDown ^ 2) = (q11EdgeS003G023082E0AtanDown * q11EdgeS003G023082E0AtanDown) := pow_two q11EdgeS003G023082E0AtanDown
  have hBridge10 : (q11EdgeS003G023082E0AtanDown ^ 2) = N3.frac (213934250235479218225) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2094697322381133007276668601034849251001149882743499316509501461989557087687890625 : Int) * (213934250235479218225 : Int) * (((1 * 2 ^ 370 : Nat) : Int) : Int) = (448127501133873591954288635704192856830083476908796041617462450397118643440488571064158507174306640625 : Int) * ((1 * 2 ^ 296 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G023082E0AtanP4 * (q11EdgeS003G023082E0AtanDown ^ 2)) = N3.frac (448127501133873591954288635704192856830083476908796041617462450397118643440488571064158507174306640625) (((1 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (448127501133873591954288635704192856830083476908796041617462450397118643440488571064158507174306640625 : Int) * ((1 * 2 ^ 370 : Nat) : Int) = (448127501133873591954288635704192856830083476908796041617462450397118643440488571064158507174306640625 : Int) * ((1 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G023082E0AtanP4 * (q11EdgeS003G023082E0AtanDown ^ 2)) = q11EdgeS003G023082E0AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G023082E0AtanDown ^ 2) 4 q11EdgeS003G023082E0AtanP4 q11EdgeS003G023082E0AtanP5 q11EdgeS003G023082E0AtanP4_exact hBridge19
private theorem root158SharedFracBridge_73ec8df94ac53b1f : q11EdgeS003G023082E0AtanP6 = N3.frac (95869820964974110121674128062268258552926442350853008370373747734924401473264681034121225139690312019017687790801025390625) (((1 * 2 ^ 444 : Nat) : Int)) := by simp only [q11EdgeS003G023082E0AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G023082E0AtanP6_exact : (q11EdgeS003G023082E0AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS003G023082E0AtanP6 := by
  have hBridge1 : q11EdgeS003G023082E0AtanP6 = N3.frac (95869820964974110121674128062268258552926442350853008370373747734924401473264681034121225139690312019017687790801025390625) (((1 * 2 ^ 444 : Nat) : Int)) := root158SharedFracBridge_73ec8df94ac53b1f
  have hBridge2 : q11EdgeS003G023082E0AtanP5 = N3.frac (448127501133873591954288635704192856830083476908796041617462450397118643440488571064158507174306640625) (((1 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_9ae9c8fdf6efcd77
  have hBridge3 : q11EdgeS003G023082E0AtanDown = N3.frac (-14626491385) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-14626491385 : Int) * (-14626491385 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (213934250235479218225 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS003G023082E0AtanDown * q11EdgeS003G023082E0AtanDown) = N3.frac (213934250235479218225) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G023082E0AtanDown ^ 2) = (q11EdgeS003G023082E0AtanDown * q11EdgeS003G023082E0AtanDown) := pow_two q11EdgeS003G023082E0AtanDown
  have hBridge10 : (q11EdgeS003G023082E0AtanDown ^ 2) = N3.frac (213934250235479218225) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (448127501133873591954288635704192856830083476908796041617462450397118643440488571064158507174306640625 : Int) * (213934250235479218225 : Int) * (((1 * 2 ^ 444 : Nat) : Int) : Int) = (95869820964974110121674128062268258552926442350853008370373747734924401473264681034121225139690312019017687790801025390625 : Int) * ((1 * 2 ^ 370 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G023082E0AtanP5 * (q11EdgeS003G023082E0AtanDown ^ 2)) = N3.frac (95869820964974110121674128062268258552926442350853008370373747734924401473264681034121225139690312019017687790801025390625) (((1 * 2 ^ 444 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (95869820964974110121674128062268258552926442350853008370373747734924401473264681034121225139690312019017687790801025390625 : Int) * ((1 * 2 ^ 444 : Nat) : Int) = (95869820964974110121674128062268258552926442350853008370373747734924401473264681034121225139690312019017687790801025390625 : Int) * ((1 * 2 ^ 444 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G023082E0AtanP5 * (q11EdgeS003G023082E0AtanDown ^ 2)) = q11EdgeS003G023082E0AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G023082E0AtanDown ^ 2) 5 q11EdgeS003G023082E0AtanP5 q11EdgeS003G023082E0AtanP6 q11EdgeS003G023082E0AtanP5_exact hBridge19
def q11EdgeS003G023082E0AtanSeries : QI := ⟨((-542138913404360032961856289583720221645831288164954536747572299619182668232408917345017201751735083737545262137125206019056728964101703611192517415 : Rat) / (819 * 2 ^ 481)), ((-542138913399532718683957480907707251393876984820338459875676023182884664617769191237235483843916394465684448526047934927220654085334335312978959577 : Rat) / (819 * 2 ^ 481))⟩
def q11EdgeS003G023082E0AtanShifted : QI := ⟨((338812300129459858311324989959044914921498516986465759149907805246655877810139571928316972906483413662634038377161187605826650924202986502674008196003330649381293 : Rat) / (390529632568359375 * 2 ^ 481)), ((338812300131761701138228169569701729879098355181035580359590595979835184367248605659546009106144783674619310024000935411114807388360613796651290437026083612763731 : Rat) / (390529632568359375 * 2 ^ 481))⟩
def q11EdgeS003G023082E0AtanPositive : QI := ⟨((3491214247085781626056618180054673859413592688711229637389521338905416691537478394681542882228123267725857898492903033372486882394377161557063495579587526542121389 : Rat) / (390529632568359375 * 2 ^ 481)), ((3491214247088083468895712712808587804219203201054361905214461878618367666397856097302452682884025234713544171776290823114553575924939284205461305717879228564350547 : Rat) / (390529632568359375 * 2 ^ 481))⟩
def q11EdgeS003G023082E0AtanValue : QI := ⟨((1574325103465 : Rat) / 1099511627776), ((1574325103467 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_ae3a8e97d0ef3e10 : q11EdgeS003G023082E0AtanSeries.lo = N3.frac (-542138913404360032961856289583720221645831288164954536747572299619182668232408917345017201751735083737545262137125206019056728964101703611192517415) (((819 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS003G023082E0AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_915d986aa0b17b37 : q11EdgeS003G023082E0AtanSeries.hi = N3.frac (-542138913399532718683957480907707251393876984820338459875676023182884664617769191237235483843916394465684448526047934927220654085334335312978959577) (((819 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS003G023082E0AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G023082E0AtanSeries_exact : atser q11EdgeS003G023082E0AtanRatio = q11EdgeS003G023082E0AtanSeries := by
  refine q11Atser082_exact q11EdgeS003G023082E0AtanRatio q11EdgeS003G023082E0AtanDown q11EdgeS003G023082E0AtanUp q11EdgeS003G023082E0AtanH0 q11EdgeS003G023082E0AtanP6 q11EdgeS003G023082E0AtanSeries
    q11EdgeS003G023082E0AtanDown_exact q11EdgeS003G023082E0AtanUp_exact q11EdgeS003G023082E0AtanH0_exact q11EdgeS003G023082E0AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G023082E0AtanDown = N3.frac (-14626491385) (137438953472) := rfl
  have hBridge5 : q11EdgeS003G023082E0AtanUp = N3.frac (-117011931079) (1099511627776) := rfl
  have hBridge6 : q11EdgeS003G023082E0AtanH0 = N3.frac (150941058023097189185759803614322054783545840427380541457812381581734560058495428684755385948039921369627171351987) (((63 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_4f85baf22d447cf9
  have hBridge7 : q11EdgeS003G023082E0AtanP6 = N3.frac (95869820964974110121674128062268258552926442350853008370373747734924401473264681034121225139690312019017687790801025390625) (((1 * 2 ^ 444 : Nat) : Int)) := root158SharedFracBridge_73ec8df94ac53b1f
  have hInt8 : 0 < (137438953472 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 137438953471 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-14626491385 : Int) * 1 < (0 : Int) * 137438953472 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 14626491384 rfl
  have hBridge11 : q11EdgeS003G023082E0AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((63 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt14 : (((63 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt15 : (-14626491385 : Int) * (150941058023097189185759803614322054783545840427380541457812381581734560058495428684755385948039921369627171351987 : Int) * (((63 * 2 ^ 407 : Nat) : Int) : Int) = (-2207738084817616168643230932244173396907031274763666207749328140151573216052348483719456533401355967548929222441756658131995 : Int) * 137438953472 * ((63 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS003G023082E0AtanDown * q11EdgeS003G023082E0AtanH0) = N3.frac (-2207738084817616168643230932244173396907031274763666207749328140151573216052348483719456533401355967548929222441756658131995) (((63 * 2 ^ 407 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS003G023082E0AtanDown) = N3.frac (14626491385) (137438953472) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-14626491385) (137438953472))
  have hInt18 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (14626491385 : Int) * (95869820964974110121674128062268258552926442350853008370373747734924401473264681034121225139690312019017687790801025390625 : Int) * (((1 * 2 ^ 481 : Nat) : Int) : Int) = (1402239110425686208442707935880153427283331175583450674330604510475035021774987164970346990551325770314124166634770880125142822265625 : Int) * 137438953472 * ((1 * 2 ^ 444 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS003G023082E0AtanDown) * q11EdgeS003G023082E0AtanP6) = N3.frac (1402239110425686208442707935880153427283331175583450674330604510475035021774987164970346990551325770314124166634770880125142822265625) (((1 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1402239110425686208442707935880153427283331175583450674330604510475035021774987164970346990551325770314124166634770880125142822265625 : Int) * 1 * (((13 * 2 ^ 481 : Nat) : Int) : Int) = (1402239110425686208442707935880153427283331175583450674330604510475035021774987164970346990551325770314124166634770880125142822265625 : Int) * ((1 * 2 ^ 481 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS003G023082E0AtanDown) * q11EdgeS003G023082E0AtanP6) / (13 : Rat)) = N3.frac (1402239110425686208442707935880153427283331175583450674330604510475035021774987164970346990551325770314124166634770880125142822265625) (((13 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((63 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt31 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((819 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 819 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 818)
  have hInt33 : ((-2207738084817616168643230932244173396907031274763666207749328140151573216052348483719456533401355967548929222441756658131995 : Int) * ((13 * 2 ^ 481 : Nat) : Int) - (1402239110425686208442707935880153427283331175583450674330604510475035021774987164970346990551325770314124166634770880125142822265625 : Int) * ((63 * 2 ^ 407 : Nat) : Int)) * (((819 * 2 ^ 481 : Nat) : Int) : Int) = (-542138913404360032961856289583720221645831288164954536747572299619182668232408917345017201751735083737545262137125206019056728964101703611192517415 : Int) * ((63 * 2 ^ 407 : Nat) : Int) * ((13 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS003G023082E0AtanDown * q11EdgeS003G023082E0AtanH0) - (((-q11EdgeS003G023082E0AtanDown) * q11EdgeS003G023082E0AtanP6) / (13 : Rat))) = N3.frac (-542138913404360032961856289583720221645831288164954536747572299619182668232408917345017201751735083737545262137125206019056728964101703611192517415) (((819 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((63 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt36 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((819 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 819 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 818)
  have hInt38 : ((-2207738084817616168643230932244173396907031274763666207749328140151573216052348483719456533401355967548929222441756658131995 : Int) * ((13 * 2 ^ 481 : Nat) : Int) + (1402239110425686208442707935880153427283331175583450674330604510475035021774987164970346990551325770314124166634770880125142822265625 : Int) * ((63 * 2 ^ 407 : Nat) : Int)) * (((819 * 2 ^ 481 : Nat) : Int) : Int) = (-542138913404183350833942653121456440445910388833116837019448784834217012064089062932273553368948820016735795090065626374060747833205935615587048665 : Int) * ((63 * 2 ^ 407 : Nat) : Int) * ((13 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS003G023082E0AtanDown * q11EdgeS003G023082E0AtanH0) + (((-q11EdgeS003G023082E0AtanDown) * q11EdgeS003G023082E0AtanP6) / (13 : Rat))) = N3.frac (-542138913404183350833942653121456440445910388833116837019448784834217012064089062932273553368948820016735795090065626374060747833205935615587048665) (((819 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-117011931079 : Int) * 137438953472 - (-14626491385 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 137438953472 := rfl
  have hBridge44 : (q11EdgeS003G023082E0AtanUp - q11EdgeS003G023082E0AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((819 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 819 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 818)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((819 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 819 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 818)
  have hInt48 : ((-542138913404183350833942653121456440445910388833116837019448784834217012064089062932273553368948820016735795090065626374060747833205935615587048665 : Int) * 1099511627776 + (1 : Int) * ((819 * 2 ^ 481 : Nat) : Int)) * (((819 * 2 ^ 481 : Nat) : Int) : Int) = (-542138913399532718683957480907707251393876984820338459875676023182884664617769191237235483843916394465684448526047934927220654085334335312978959577 : Int) * ((819 * 2 ^ 481 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS003G023082E0AtanDown * q11EdgeS003G023082E0AtanH0) + (((-q11EdgeS003G023082E0AtanDown) * q11EdgeS003G023082E0AtanP6) / (13 : Rat))) + (q11EdgeS003G023082E0AtanUp - q11EdgeS003G023082E0AtanDown)) = N3.frac (-542138913399532718683957480907707251393876984820338459875676023182884664617769191237235483843916394465684448526047934927220654085334335312978959577) (((819 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS003G023082E0AtanSeries.lo = N3.frac (-542138913404360032961856289583720221645831288164954536747572299619182668232408917345017201751735083737545262137125206019056728964101703611192517415) (((819 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_ae3a8e97d0ef3e10
  have hBridge53 : q11EdgeS003G023082E0AtanSeries.hi = N3.frac (-542138913399532718683957480907707251393876984820338459875676023182884664617769191237235483843916394465684448526047934927220654085334335312978959577) (((819 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_915d986aa0b17b37
  have hInt54 : (((819 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 819 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 818)
  have hInt55 : (((819 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 819 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 818)
  have hInt56 : (-542138913404360032961856289583720221645831288164954536747572299619182668232408917345017201751735083737545262137125206019056728964101703611192517415 : Int) * ((819 * 2 ^ 481 : Nat) : Int) = (-542138913404360032961856289583720221645831288164954536747572299619182668232408917345017201751735083737545262137125206019056728964101703611192517415 : Int) * ((819 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS003G023082E0AtanDown * q11EdgeS003G023082E0AtanH0) - (((-q11EdgeS003G023082E0AtanDown) * q11EdgeS003G023082E0AtanP6) / (13 : Rat))) = q11EdgeS003G023082E0AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((819 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 819 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 818)
  have hInt59 : (((819 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 819 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 818)
  have hInt60 : (-542138913399532718683957480907707251393876984820338459875676023182884664617769191237235483843916394465684448526047934927220654085334335312978959577 : Int) * ((819 * 2 ^ 481 : Nat) : Int) = (-542138913399532718683957480907707251393876984820338459875676023182884664617769191237235483843916394465684448526047934927220654085334335312978959577 : Int) * ((819 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS003G023082E0AtanDown * q11EdgeS003G023082E0AtanH0) + (((-q11EdgeS003G023082E0AtanDown) * q11EdgeS003G023082E0AtanP6) / (13 : Rat))) + (q11EdgeS003G023082E0AtanUp - q11EdgeS003G023082E0AtanDown)) = q11EdgeS003G023082E0AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_424082bac27aab07 : q11EdgeS003G023082E0AtanShifted.lo = N3.frac (338812300129459858311324989959044914921498516986465759149907805246655877810139571928316972906483413662634038377161187605826650924202986502674008196003330649381293) (((390529632568359375 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS003G023082E0AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_054fd557a7713ad9 : q11EdgeS003G023082E0AtanShifted.hi = N3.frac (338812300131761701138228169569701729879098355181035580359590595979835184367248605659546009106144783674619310024000935411114807388360613796651290437026083612763731) (((390529632568359375 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS003G023082E0AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G023082E0AtanShifted_exact : atanS q11EdgeS003G023082E0AtanReduced = q11EdgeS003G023082E0AtanShifted := by
  refine q11AtanS082_exact q11EdgeS003G023082E0AtanReduced q11EdgeS003G023082E0AtanRatio q11EdgeS003G023082E0AtanIndex q11EdgeS003G023082E0AtanSeries q11EdgeS003G023082E0AtanShifted
    q11EdgeS003G023082E0AtanIndex_exact q11EdgeS003G023082E0AtanRatio_exact q11EdgeS003G023082E0AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS003G023082E0AtanSeries.lo = N3.frac (-542138913404360032961856289583720221645831288164954536747572299619182668232408917345017201751735083737545262137125206019056728964101703611192517415) (((819 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_ae3a8e97d0ef3e10
  have hBridge9 : q11EdgeS003G023082E0AtanSeries.hi = N3.frac (-542138913399532718683957480907707251393876984820338459875676023182884664617769191237235483843916394465684448526047934927220654085334335312978959577) (((819 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_915d986aa0b17b37
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((819 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 819 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 818)
  have hInt12 : (((390529632568359375 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt13 : ((244978663126864154172 : Int) * ((819 * 2 ^ 481 : Nat) : Int) + (-542138913404360032961856289583720221645831288164954536747572299619182668232408917345017201751735083737545262137125206019056728964101703611192517415 : Int) * 1000000000000000000000) * (((390529632568359375 * 2 ^ 481 : Nat) : Int) : Int) = (338812300129459858311324989959044914921498516986465759149907805246655877810139571928316972906483413662634038377161187605826650924202986502674008196003330649381293 : Int) * 1000000000000000000000 * ((819 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS003G023082E0AtanSeries.lo) = N3.frac (338812300129459858311324989959044914921498516986465759149907805246655877810139571928316972906483413662634038377161187605826650924202986502674008196003330649381293) (((390529632568359375 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((819 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 819 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 818)
  have hInt17 : (((390529632568359375 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt18 : ((244978663126864154174 : Int) * ((819 * 2 ^ 481 : Nat) : Int) + (-542138913399532718683957480907707251393876984820338459875676023182884664617769191237235483843916394465684448526047934927220654085334335312978959577 : Int) * 1000000000000000000000) * (((390529632568359375 * 2 ^ 481 : Nat) : Int) : Int) = (338812300131761701138228169569701729879098355181035580359590595979835184367248605659546009106144783674619310024000935411114807388360613796651290437026083612763731 : Int) * 1000000000000000000000 * ((819 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS003G023082E0AtanSeries.hi) = N3.frac (338812300131761701138228169569701729879098355181035580359590595979835184367248605659546009106144783674619310024000935411114807388360613796651290437026083612763731) (((390529632568359375 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS003G023082E0AtanShifted.lo = N3.frac (338812300129459858311324989959044914921498516986465759149907805246655877810139571928316972906483413662634038377161187605826650924202986502674008196003330649381293) (((390529632568359375 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_424082bac27aab07
  have hBridge21 : q11EdgeS003G023082E0AtanShifted.hi = N3.frac (338812300131761701138228169569701729879098355181035580359590595979835184367248605659546009106144783674619310024000935411114807388360613796651290437026083612763731) (((390529632568359375 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_054fd557a7713ad9
  have hInt22 : (((390529632568359375 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt23 : (((390529632568359375 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt24 : (338812300129459858311324989959044914921498516986465759149907805246655877810139571928316972906483413662634038377161187605826650924202986502674008196003330649381293 : Int) * ((390529632568359375 * 2 ^ 481 : Nat) : Int) = (338812300129459858311324989959044914921498516986465759149907805246655877810139571928316972906483413662634038377161187605826650924202986502674008196003330649381293 : Int) * ((390529632568359375 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS003G023082E0AtanSeries.lo) = q11EdgeS003G023082E0AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((390529632568359375 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt27 : (((390529632568359375 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt28 : (338812300131761701138228169569701729879098355181035580359590595979835184367248605659546009106144783674619310024000935411114807388360613796651290437026083612763731 : Int) * ((390529632568359375 * 2 ^ 481 : Nat) : Int) = (338812300131761701138228169569701729879098355181035580359590595979835184367248605659546009106144783674619310024000935411114807388360613796651290437026083612763731 : Int) * ((390529632568359375 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS003G023082E0AtanSeries.hi) = q11EdgeS003G023082E0AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS003G023082E0AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_b12b42b6ddf9d7cf : q11EdgeS003G023082E0AtanPositive.lo = N3.frac (3491214247085781626056618180054673859413592688711229637389521338905416691537478394681542882228123267725857898492903033372486882394377161557063495579587526542121389) (((390529632568359375 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS003G023082E0AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_ed25e68275e6807d : q11EdgeS003G023082E0AtanPositive.hi = N3.frac (3491214247088083468895712712808587804219203201054361905214461878618367666397856097302452682884025234713544171776290823114553575924939284205461305717879228564350547) (((390529632568359375 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS003G023082E0AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G023082E0AtanPositive_exact : atanP q11EdgeS003G023082E0AtanMagnitude = q11EdgeS003G023082E0AtanPositive := by
  refine q11AtanP082_exact q11EdgeS003G023082E0AtanMagnitude q11EdgeS003G023082E0AtanReduced q11EdgeS003G023082E0AtanShifted q11EdgeS003G023082E0AtanPositive
    q11EdgeS003G023082E0AtanReduced_exact q11EdgeS003G023082E0AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G023082E0AtanMagnitude = N3.frac (12015822690534566044369) (1680500573050000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1680500573050000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1680500573049999999999 rfl
  have hInt7 : (1 : Int) * 1680500573050000000000 < (12015822690534566044369 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10335322117484566044368 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS003G023082E0AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS003G023082E0AtanShifted.lo = N3.frac (338812300129459858311324989959044914921498516986465759149907805246655877810139571928316972906483413662634038377161187605826650924202986502674008196003330649381293) (((390529632568359375 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_424082bac27aab07
  have hBridge24 : q11EdgeS003G023082E0AtanShifted.hi = N3.frac (338812300131761701138228169569701729879098355181035580359590595979835184367248605659546009106144783674619310024000935411114807388360613796651290437026083612763731) (((390529632568359375 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_054fd557a7713ad9
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((390529632568359375 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt32 : (((390529632568359375 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt33 : ((157079632679489661923 : Int) * ((390529632568359375 * 2 ^ 481 : Nat) : Int) - (338812300131761701138228169569701729879098355181035580359590595979835184367248605659546009106144783674619310024000935411114807388360613796651290437026083612763731 : Int) * 100000000000000000000) * (((390529632568359375 * 2 ^ 481 : Nat) : Int) : Int) = (3491214247085781626056618180054673859413592688711229637389521338905416691537478394681542882228123267725857898492903033372486882394377161557063495579587526542121389 : Int) * 100000000000000000000 * ((390529632568359375 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G023082E0AtanShifted.hi) = N3.frac (3491214247085781626056618180054673859413592688711229637389521338905416691537478394681542882228123267725857898492903033372486882394377161557063495579587526542121389) (((390529632568359375 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((390529632568359375 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt42 : (((390529632568359375 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt43 : ((314159265358979323847 : Int) * ((390529632568359375 * 2 ^ 481 : Nat) : Int) - (338812300129459858311324989959044914921498516986465759149907805246655877810139571928316972906483413662634038377161187605826650924202986502674008196003330649381293 : Int) * 200000000000000000000) * (((390529632568359375 * 2 ^ 481 : Nat) : Int) : Int) = (3491214247088083468895712712808587804219203201054361905214461878618367666397856097302452682884025234713544171776290823114553575924939284205461305717879228564350547 : Int) * 200000000000000000000 * ((390529632568359375 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G023082E0AtanShifted.lo) = N3.frac (3491214247088083468895712712808587804219203201054361905214461878618367666397856097302452682884025234713544171776290823114553575924939284205461305717879228564350547) (((390529632568359375 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS003G023082E0AtanPositive.lo = N3.frac (3491214247085781626056618180054673859413592688711229637389521338905416691537478394681542882228123267725857898492903033372486882394377161557063495579587526542121389) (((390529632568359375 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_b12b42b6ddf9d7cf
  have hBridge46 : q11EdgeS003G023082E0AtanPositive.hi = N3.frac (3491214247088083468895712712808587804219203201054361905214461878618367666397856097302452682884025234713544171776290823114553575924939284205461305717879228564350547) (((390529632568359375 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_ed25e68275e6807d
  have hInt47 : (((390529632568359375 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt48 : (((390529632568359375 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt49 : (3491214247085781626056618180054673859413592688711229637389521338905416691537478394681542882228123267725857898492903033372486882394377161557063495579587526542121389 : Int) * ((390529632568359375 * 2 ^ 481 : Nat) : Int) = (3491214247085781626056618180054673859413592688711229637389521338905416691537478394681542882228123267725857898492903033372486882394377161557063495579587526542121389 : Int) * ((390529632568359375 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G023082E0AtanShifted.hi) = q11EdgeS003G023082E0AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((390529632568359375 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt52 : (((390529632568359375 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt53 : (3491214247088083468895712712808587804219203201054361905214461878618367666397856097302452682884025234713544171776290823114553575924939284205461305717879228564350547 : Int) * ((390529632568359375 * 2 ^ 481 : Nat) : Int) = (3491214247088083468895712712808587804219203201054361905214461878618367666397856097302452682884025234713544171776290823114553575924939284205461305717879228564350547 : Int) * ((390529632568359375 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G023082E0AtanShifted.lo) = q11EdgeS003G023082E0AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS003G023082E0AtanValue_exact : atanI q11EdgeS003G023082E0AtanArgument = q11EdgeS003G023082E0AtanValue := by
  refine q11AtanI082_exact q11EdgeS003G023082E0AtanArgument q11EdgeS003G023082E0AtanMagnitude q11EdgeS003G023082E0AtanPositive q11EdgeS003G023082E0AtanValue
    q11EdgeS003G023082E0AtanMagnitude_exact q11EdgeS003G023082E0AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G023082E0AtanArgument = N3.frac (12015822690534566044369) (1680500573050000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1680500573050000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1680500573049999999999 rfl
  have hInt7 : (0 : Int) * 1680500573050000000000 ≤ (12015822690534566044369 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 12015822690534566044369 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS003G023082E0AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G023082E0AtanPositive.lo = N3.frac (3491214247085781626056618180054673859413592688711229637389521338905416691537478394681542882228123267725857898492903033372486882394377161557063495579587526542121389) (((390529632568359375 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_b12b42b6ddf9d7cf
  have hBridge10 : q11EdgeS003G023082E0AtanPositive.hi = N3.frac (3491214247088083468895712712808587804219203201054361905214461878618367666397856097302452682884025234713544171776290823114553575924939284205461305717879228564350547) (((390529632568359375 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_ed25e68275e6807d
  have hInt11 : 0 < ((390529632568359375 * 2 ^ 481) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 390529632568359375 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt12 : (1574325103465 : Int) * ((390529632568359375 * 2 ^ 481 : Nat) : Int) ≤ (3491214247085781626056618180054673859413592688711229637389521338905416691537478394681542882228123267725857898492903033372486882394377161557063495579587526542121389 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 723236957115530417634202124796535940730579492865209217482429937678894105965497109264386350432392526279446529269217597077685693150047220123901866993493047576100864 rfl
  have hInt13 : (3491214247085781626056618180054673859413592688711229637389521338905416691537478394681542882228123267725857898492903033372486882394377161557063495579587526542121389 : Int) * 1099511627776 < ((1574325103465 : Int)+1) * ((390529632568359375 * 2 ^ 481 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1715033671535895551967932704915953382320970303089124443171303840257258785282622285875813976877215861076260884011681473806419886303742591645442133006506952423899135 rfl
  have hBridge14 : (rdn q11EdgeS003G023082E0AtanPositive.lo) = N3.frac (1574325103465) 1099511627776 := root129_rdn_cert (1574325103465 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((390529632568359375 * 2 ^ 481) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 390529632568359375 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt16 : ((1574325103467 : Int)-1) * ((390529632568359375 * 2 ^ 481 : Nat) : Int) < (3491214247088083468895712712808587804219203201054361905214461878618367666397856097302452682884025234713544171776290823114553575924939284205461305717879228564350547 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 815869295361463406230136783326280941533729347581639387027394316962683349609174087366630207233933824752627955130903912336067991125889751901462825368225496245993471 rfl
  have hInt17 : (3491214247088083468895712712808587804219203201054361905214461878618367666397856097302452682884025234713544171776290823114553575924939284205461305717879228564350547 : Int) * 1099511627776 ≤ (1574325103467 : Int) * ((390529632568359375 * 2 ^ 481 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1622401333289962563371998046386208381517820448372694273626339460973469541638945307773570120075674562603079458149995158548037588327900059867881174631774503754006528 rfl
  have hBridge18 : (rup q11EdgeS003G023082E0AtanPositive.hi) = N3.frac (1574325103467) 1099511627776 := root129_rup_cert (1574325103467 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS003G023082E0AtanValue.lo = N3.frac (1574325103465) (1099511627776) := rfl
  have hBridge20 : q11EdgeS003G023082E0AtanValue.hi = N3.frac (1574325103467) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1574325103465 : Int) * 1099511627776 = (1574325103465 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS003G023082E0AtanPositive.lo) = q11EdgeS003G023082E0AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1574325103467 : Int) * 1099511627776 = (1574325103467 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS003G023082E0AtanPositive.hi) = q11EdgeS003G023082E0AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS003G023082E0 : EV := ⟨⟨((84598387521 : Rat) / 549755813888), ((42299193925 : Rat) / 274877906944)⟩, ⟨((475626599029 : Rat) / 549755813888), ((951253198337 : Rat) / 1099511627776)⟩, ⟨((1574325103465 : Rat) / 1099511627776), ((1574325103467 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS003G023082E0AtU_exact : edge q11EdgeS003G023082E0U q11EdgeS003G023082Y = q11EdgeS003G023082E0 := by
  refine q11Edge082_exact q11EdgeS003G023082E0U q11EdgeS003G023082Y q11EdgeS003G023082E0LogArgument q11EdgeS003G023082E0AtanArgument q11EdgeS003G023082E0LogValue q11EdgeS003G023082E0AtanValue q11EdgeS003G023082E0
    q11EdgeS003G023082E0LogArgument_exact q11EdgeS003G023082E0AtanArgument_exact q11EdgeS003G023082E0LogValue_exact q11EdgeS003G023082E0AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G023082E0U = N3.frac (12015822690534566044369) (5107705122938974405000) := rfl
  have hBridge5 : q11EdgeS003G023082Y = N3.frac (336100114610000000) (1021541024587794881) := rfl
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
  have hInt17 : 0 < (5107705122938974405000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5107705122938974404999 rfl
  have hInt18 : (0 : Int) * 5107705122938974405000 ≤ (12015822690534566044369 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 12015822690534566044369 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS003G023082E0U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1021541024587794881 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1021541024587794880 rfl
  have hInt22 : (0 : Int) * 1021541024587794881 ≤ (336100114610000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 336100114610000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS003G023082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS003G023082E0LogValue.lo = N3.frac (475626599029) (274877906944) := rfl
  have hBridge25 : q11EdgeS003G023082E0LogValue.hi = N3.frac (951253198337) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (475626599029 : Int) * (549755813888 : Int) = (475626599029 : Int) * 2 * 274877906944 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G023082E0LogValue.lo) = N3.frac (475626599029) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (951253198337 : Int) * (1099511627776 : Int) = (951253198337 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G023082E0LogValue.hi) = N3.frac (951253198337) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS003G023082E0AtanValue.lo = N3.frac (1574325103465) (1099511627776) := rfl
  have hBridge37 : q11EdgeS003G023082E0AtanValue.hi = N3.frac (1574325103467) (1099511627776) := rfl
  have hInt38 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((475626599029 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-74129214859 : Int) * 549755813888 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G023082E0LogValue.lo) - (1 : Rat)) = N3.frac (-74129214859) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5107705122938974405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (2807990586961222972576775536640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (12015822690534566044369 : Int) * (-74129214859 : Int) * (2807990586961222972576775536640000 : Int) = (-890723501934284311869355328078971 : Int) * 5107705122938974405000 * 549755813888 := rfl
  have hBridge47 : (q11EdgeS003G023082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G023082E0LogValue.lo) - (1 : Rat))) = N3.frac (-890723501934284311869355328078971) (2807990586961222972576775536640000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1021541024587794881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (8774970584253821789302423552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (336100114610000000 : Int) * (1574325103465 : Int) * (8774970584253821789302423552 : Int) = (4133834747718645375966015625 : Int) * 1021541024587794881 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS003G023082Y * q11EdgeS003G023082E0AtanValue.lo) = N3.frac (4133834747718645375966015625) (8774970584253821789302423552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (2807990586961222972576775536640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (8774970584253821789302423552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (2807990586961222972576775536640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-890723501934284311869355328078971 : Int) * 8774970584253821789302423552 + (4133834747718645375966015625 : Int) * 2807990586961222972576775536640000) * (2807990586961222972576775536640000 : Int) = (432103617335682208439769671921029 : Int) * 2807990586961222972576775536640000 * 8774970584253821789302423552 := rfl
  have hBridge57 : ((q11EdgeS003G023082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G023082E0LogValue.lo) - (1 : Rat))) + (q11EdgeS003G023082Y * q11EdgeS003G023082E0AtanValue.lo)) = N3.frac (432103617335682208439769671921029) (2807990586961222972576775536640000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((951253198337 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-148258429439 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G023082E0LogValue.hi) - (1 : Rat)) = N3.frac (-148258429439) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5107705122938974405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (5615981173922445945153551073280000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (12015822690534566044369 : Int) * (-148258429439 : Int) * (5615981173922445945153551073280000 : Int) = (-1781447000516154093079566729778991 : Int) * 5107705122938974405000 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS003G023082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G023082E0LogValue.hi) - (1 : Rat))) = N3.frac (-1781447000516154093079566729778991) (5615981173922445945153551073280000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1021541024587794881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (8774970584253821789302423552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (336100114610000000 : Int) * (1574325103467 : Int) * (8774970584253821789302423552 : Int) = (4133834747723896940256796875 : Int) * 1021541024587794881 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS003G023082Y * q11EdgeS003G023082E0AtanValue.hi) = N3.frac (4133834747723896940256796875) (8774970584253821789302423552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (5615981173922445945153551073280000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (8774970584253821789302423552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (5615981173922445945153551073280000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-1781447000516154093079566729778991 : Int) * 8774970584253821789302423552 + (4133834747723896940256796875 : Int) * 5615981173922445945153551073280000) * (5615981173922445945153551073280000 : Int) = (864207238027139948684783270221009 : Int) * 5615981173922445945153551073280000 * 8774970584253821789302423552 := rfl
  have hBridge77 : ((q11EdgeS003G023082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G023082E0LogValue.hi) - (1 : Rat))) + (q11EdgeS003G023082Y * q11EdgeS003G023082E0AtanValue.hi)) = N3.frac (864207238027139948684783270221009) (5615981173922445945153551073280000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (2807990586961222972576775536640000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (169196775042 : Int) * 2807990586961222972576775536640000 ≤ (432103617335682208439769671921029 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2522175540778451681801168176021504 rfl
  have hInt80 : (432103617335682208439769671921029 : Int) * 1099511627776 < ((169196775042 : Int)+1) * 2807990586961222972576775536640000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 285815046182771290775607360618495 rfl
  have hBridge81 : (rdn ((q11EdgeS003G023082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G023082E0LogValue.lo) - (1 : Rat))) + (q11EdgeS003G023082Y * q11EdgeS003G023082E0AtanValue.lo))) = N3.frac (169196775042) 1099511627776 := root129_rdn_cert (169196775042 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (5615981173922445945153551073280000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((169196775700 : Int)-1) * 5615981173922445945153551073280000 < (864207238027139948684783270221009 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5058937240565726703377200640425983 rfl
  have hInt84 : (864207238027139948684783270221009 : Int) * 1099511627776 ≤ (169196775700 : Int) * 5615981173922445945153551073280000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 557043933356719241776350432854016 rfl
  have hBridge85 : (rup ((q11EdgeS003G023082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G023082E0LogValue.hi) - (1 : Rat))) + (q11EdgeS003G023082Y * q11EdgeS003G023082E0AtanValue.hi))) = N3.frac (169196775700) 1099511627776 := root129_rup_cert (169196775700 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS003G023082E0.g.lo = N3.frac (84598387521) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (169196775042 : Int) * 549755813888 = (84598387521 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS003G023082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G023082E0LogValue.lo) - (1 : Rat))) + (q11EdgeS003G023082Y * q11EdgeS003G023082E0AtanValue.lo))) = q11EdgeS003G023082E0.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS003G023082E0.g.hi = N3.frac (42299193925) (274877906944) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (169196775700 : Int) * 274877906944 = (42299193925 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS003G023082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G023082E0LogValue.hi) - (1 : Rat))) + (q11EdgeS003G023082Y * q11EdgeS003G023082E0AtanValue.hi))) = q11EdgeS003G023082E0.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS003G023082E0.l.lo = N3.frac (475626599029) (549755813888) := rfl
  have hInt97 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (475626599029 : Int) * 549755813888 = (475626599029 : Int) * 549755813888 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G023082E0LogValue.lo) = q11EdgeS003G023082E0.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS003G023082E0.l.hi = N3.frac (951253198337) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (951253198337 : Int) * 1099511627776 = (951253198337 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G023082E0LogValue.hi) = q11EdgeS003G023082E0.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS003G023082E0.a.lo = N3.frac (1574325103465) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1574325103465 : Int) * 1099511627776 = (1574325103465 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS003G023082E0AtanValue.lo = q11EdgeS003G023082E0.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS003G023082E0.a.hi = N3.frac (1574325103467) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1574325103467 : Int) * 1099511627776 = (1574325103467 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS003G023082E0AtanValue.hi = q11EdgeS003G023082E0.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS003G023082E0_exact : edge (q11EdgeS003G023082X) q11EdgeS003G023082Y = q11EdgeS003G023082E0 := by
  rw [q11EdgeS003G023082E0U_exact]
  exact q11EdgeS003G023082E0AtU_exact

end Li2Lean.P0.Q11Data
end
