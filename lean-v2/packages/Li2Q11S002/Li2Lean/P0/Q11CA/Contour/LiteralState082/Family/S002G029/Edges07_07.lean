/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S002G029.Coordinates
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
def q11EdgeS002G029082P07U : Rat := ((3106354589861305067 : Rat) / 2458708146870055625)
def q11EdgeS002G029082P07LogArgument : Rat := ((9870954651859278415824332985064874489 : Rat) / 6045245751485183022078239290594140625)
def q11EdgeS002G029082P07AtanArgument : Rat := ((3106354589861305067 : Rat) / 470654665234375000)
theorem q11EdgeS002G029082P07U_exact : q11EdgeS002G029082X - pinnedEdge 7 = q11EdgeS002G029082P07U := by
  have hBridge1 : q11EdgeS002G029082X = N3.frac (46979210040720941161) (19669665174960445000) := rfl
  have hBridge2 : pinnedEdge 7 = N3.frac (36) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (19669665174960445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2458708146870055625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((46979210040720941161 : Int) * 32 - (36 : Int) * 19669665174960445000) * (2458708146870055625 : Int) = (3106354589861305067 : Int) * 19669665174960445000 * 32 := rfl
  have hBridge7 : (q11EdgeS002G029082X - pinnedEdge 7) = N3.frac (3106354589861305067) (2458708146870055625) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS002G029082P07U = N3.frac (3106354589861305067) (2458708146870055625) := rfl
  have hInt9 : (2458708146870055625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2458708146870055625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (3106354589861305067 : Int) * 2458708146870055625 = (3106354589861305067 : Int) * 2458708146870055625 := rfl
  have hBridge12 : (q11EdgeS002G029082X - pinnedEdge 7) = q11EdgeS002G029082P07U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS002G029082P07LogArgument_exact : q11EdgeS002G029082P07U ^ 2 + q11EdgeS002G029082Y ^ 2 = q11EdgeS002G029082P07LogArgument := by
  have hBridge1 : q11EdgeS002G029082P07U = N3.frac (3106354589861305067) (2458708146870055625) := rfl
  have hInt2 : (2458708146870055625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2458708146870055625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6045245751485183022078239290594140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (3106354589861305067 : Int) * (3106354589861305067 : Int) * (6045245751485183022078239290594140625 : Int) = (9649438837952396816550651344439874489 : Int) * 2458708146870055625 * 2458708146870055625 := rfl
  have hBridge6 : (q11EdgeS002G029082P07U * q11EdgeS002G029082P07U) = N3.frac (9649438837952396816550651344439874489) (6045245751485183022078239290594140625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G029082P07U ^ 2) = (q11EdgeS002G029082P07U * q11EdgeS002G029082P07U) := pow_two q11EdgeS002G029082P07U
  have hBridge8 : (q11EdgeS002G029082P07U ^ 2) = N3.frac (9649438837952396816550651344439874489) (6045245751485183022078239290594140625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G029082Y = N3.frac (753047464375000) (3933933034992089) := rfl
  have hInt10 : (3933933034992089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (3933933034992089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (15475829123802068536520292583921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (753047464375000 : Int) * (753047464375000 : Int) * (15475829123802068536520292583921 : Int) = (567080483601616894140625000000 : Int) * 3933933034992089 * 3933933034992089 := rfl
  have hBridge14 : (q11EdgeS002G029082Y * q11EdgeS002G029082Y) = N3.frac (567080483601616894140625000000) (15475829123802068536520292583921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS002G029082Y ^ 2) = (q11EdgeS002G029082Y * q11EdgeS002G029082Y) := pow_two q11EdgeS002G029082Y
  have hBridge16 : (q11EdgeS002G029082Y ^ 2) = N3.frac (567080483601616894140625000000) (15475829123802068536520292583921) := hBridge15.trans hBridge14
  have hInt17 : (6045245751485183022078239290594140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (15475829123802068536520292583921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (6045245751485183022078239290594140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((9649438837952396816550651344439874489 : Int) * 15475829123802068536520292583921 + (567080483601616894140625000000 : Int) * 6045245751485183022078239290594140625) * (6045245751485183022078239290594140625 : Int) = (9870954651859278415824332985064874489 : Int) * 6045245751485183022078239290594140625 * 15475829123802068536520292583921 := rfl
  have hBridge21 : ((q11EdgeS002G029082P07U ^ 2) + (q11EdgeS002G029082Y ^ 2)) = N3.frac (9870954651859278415824332985064874489) (6045245751485183022078239290594140625) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS002G029082P07LogArgument = N3.frac (9870954651859278415824332985064874489) (6045245751485183022078239290594140625) := rfl
  have hInt23 : (6045245751485183022078239290594140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (6045245751485183022078239290594140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (9870954651859278415824332985064874489 : Int) * 6045245751485183022078239290594140625 = (9870954651859278415824332985064874489 : Int) * 6045245751485183022078239290594140625 := rfl
  have hBridge26 : ((q11EdgeS002G029082P07U ^ 2) + (q11EdgeS002G029082Y ^ 2)) = q11EdgeS002G029082P07LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS002G029082P07AtanArgument_exact : q11EdgeS002G029082P07U / q11EdgeS002G029082Y = q11EdgeS002G029082P07AtanArgument := by
  have hBridge1 : q11EdgeS002G029082P07U = N3.frac (3106354589861305067) (2458708146870055625) := rfl
  have hBridge2 : q11EdgeS002G029082Y = N3.frac (753047464375000) (3933933034992089) := rfl
  have hInt3 : (2458708146870055625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3933933034992089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (470654665234375000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (753047464375000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (3106354589861305067 : Int) * 3933933034992089 * (470654665234375000 : Int) = (3106354589861305067 : Int) * 2458708146870055625 * (753047464375000 : Int) := rfl
  have hBridge8 : (q11EdgeS002G029082P07U / q11EdgeS002G029082Y) = N3.frac (3106354589861305067) (470654665234375000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS002G029082P07AtanArgument = N3.frac (3106354589861305067) (470654665234375000) := rfl
  have hInt10 : (470654665234375000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (470654665234375000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3106354589861305067 : Int) * 470654665234375000 = (3106354589861305067 : Int) * 470654665234375000 := rfl
  have hBridge13 : (q11EdgeS002G029082P07U / q11EdgeS002G029082Y) = q11EdgeS002G029082P07AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS002G029082P07LogK : Int := 1
def q11EdgeS002G029082P07LogDown : Rat := ((448833259355 : Rat) / 549755813888)
def q11EdgeS002G029082P07LogUp : Rat := ((897666518711 : Rat) / 1099511627776)
def q11EdgeS002G029082P07LogY : Rat := ((-100922554533 : Rat) / 998589073243)
theorem q11EdgeS002G029082P07LogK_exact : logRed q11EdgeS002G029082P07LogArgument = q11EdgeS002G029082P07LogK := by
  have hBridge1 : q11EdgeS002G029082P07LogArgument = N3.frac (9870954651859278415824332985064874489) (6045245751485183022078239290594140625) := rfl
  have hInt2 : (6045245751485183022078239290594140625 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (1695947707589155477790773208420153284 : Int) * 9870954651859278415824332985064874489 + (-2769221236278848242961706041447642419 : Int) * 6045245751485183022078239290594140625 = 1 := rfl
  have hBridge4 : q11EdgeS002G029082P07LogArgument.num = (9870954651859278415824332985064874489 : Int) ∧ q11EdgeS002G029082P07LogArgument.den = (6045245751485183022078239290594140625 : Nat) := N3.canonical hInt2 (1695947707589155477790773208420153284) (-2769221236278848242961706041447642419) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 122 ≤ 9870954651859278415824332985064874489 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (9870954651859278415824332985064874489 : Nat) < 2 ^ (122 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 9870954651859278415824332985064874489 = 122 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 122 ≤ 6045245751485183022078239290594140625 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (6045245751485183022078239290594140625 : Nat) < 2 ^ (122 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 6045245751485183022078239290594140625 = 122 := N3.log2 hInt8 hInt9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : 0 ≤ (0 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 0 rfl
  have hInt13 : ((2 : Int) ^ 0) = 1 := rfl
  have hBridge14 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (0 : Int) = (1 : Rat) := hBridge14
  have hBridge16 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge15.trans hBridge11
  have hInt17 : (6045245751485183022078239290594140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (6045245751485183022078239290594140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (9870954651859278415824332985064874489 : Int) * 1 * (6045245751485183022078239290594140625 : Int) = (9870954651859278415824332985064874489 : Int) * 6045245751485183022078239290594140625 * (1 : Int) := rfl
  have hBridge22 : (q11EdgeS002G029082P07LogArgument / pow2z (0 : Int)) = N3.frac (9870954651859278415824332985064874489) (6045245751485183022078239290594140625) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (6045245751485183022078239290594140625 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6045245751485183022078239290594140624 rfl
  have hInt41 : (4 : Int) * 6045245751485183022078239290594140625 < (9870954651859278415824332985064874489 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5431880949637103159160041792818060966 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS002G029082P07LogArgument / pow2z (0 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (122 : Int) - 122 = 0 := rfl
  have he : (Nat.log2 q11EdgeS002G029082P07LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS002G029082P07LogArgument.den : Int) = 0 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 9870954651859278415824332985064874489 : Int) - (Nat.log2 6045245751485183022078239290594140625 : Int)) = 0
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS002G029082P07LogArgument (0) he hBridge42
theorem q11EdgeS002G029082P07LogDown_exact : rdn (q11EdgeS002G029082P07LogArgument / pow2z q11EdgeS002G029082P07LogK) = q11EdgeS002G029082P07LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G029082P07LogK = pow2z (1 : Int) := by simp only [q11EdgeS002G029082P07LogK]
  have hBridge8 : pow2z q11EdgeS002G029082P07LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G029082P07LogArgument = N3.frac (9870954651859278415824332985064874489) (6045245751485183022078239290594140625) := rfl
  have hInt10 : (6045245751485183022078239290594140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (12090491502970366044156478581188281250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9870954651859278415824332985064874489 : Int) * 1 * (12090491502970366044156478581188281250 : Int) = (9870954651859278415824332985064874489 : Int) * 6045245751485183022078239290594140625 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS002G029082P07LogArgument / pow2z q11EdgeS002G029082P07LogK) = N3.frac (9870954651859278415824332985064874489) (12090491502970366044156478581188281250) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (12090491502970366044156478581188281250 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (897666518710 : Int) * 12090491502970366044156478581188281250 ≤ (9870954651859278415824332985064874489 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4630484719454690810164721625659018964 rfl
  have hInt18 : (9870954651859278415824332985064874489 : Int) * 1099511627776 < ((897666518710 : Int)+1) * 12090491502970366044156478581188281250 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7460006783515675233991756955529262285 rfl
  have hBridge19 : (rdn (q11EdgeS002G029082P07LogArgument / pow2z q11EdgeS002G029082P07LogK)) = N3.frac (897666518710) 1099511627776 := root129_rdn_cert (897666518710 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G029082P07LogDown = N3.frac (448833259355) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (897666518710 : Int) * 549755813888 = (448833259355 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS002G029082P07LogArgument / pow2z q11EdgeS002G029082P07LogK)) = q11EdgeS002G029082P07LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G029082P07LogUp_exact : rup (q11EdgeS002G029082P07LogArgument / pow2z q11EdgeS002G029082P07LogK) = q11EdgeS002G029082P07LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G029082P07LogK = pow2z (1 : Int) := by simp only [q11EdgeS002G029082P07LogK]
  have hBridge8 : pow2z q11EdgeS002G029082P07LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G029082P07LogArgument = N3.frac (9870954651859278415824332985064874489) (6045245751485183022078239290594140625) := rfl
  have hInt10 : (6045245751485183022078239290594140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (12090491502970366044156478581188281250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9870954651859278415824332985064874489 : Int) * 1 * (12090491502970366044156478581188281250 : Int) = (9870954651859278415824332985064874489 : Int) * 6045245751485183022078239290594140625 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS002G029082P07LogArgument / pow2z q11EdgeS002G029082P07LogK) = N3.frac (9870954651859278415824332985064874489) (12090491502970366044156478581188281250) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (12090491502970366044156478581188281250 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((897666518711 : Int)-1) * 12090491502970366044156478581188281250 < (9870954651859278415824332985064874489 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4630484719454690810164721625659018963 rfl
  have hInt18 : (9870954651859278415824332985064874489 : Int) * 1099511627776 ≤ (897666518711 : Int) * 12090491502970366044156478581188281250 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7460006783515675233991756955529262286 rfl
  have hBridge19 : (rup (q11EdgeS002G029082P07LogArgument / pow2z q11EdgeS002G029082P07LogK)) = N3.frac (897666518711) 1099511627776 := root129_rup_cert (897666518711 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G029082P07LogUp = N3.frac (897666518711) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (897666518711 : Int) * 1099511627776 = (897666518711 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS002G029082P07LogArgument / pow2z q11EdgeS002G029082P07LogK)) = q11EdgeS002G029082P07LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G029082P07LogY_exact : logCoordinate q11EdgeS002G029082P07LogDown = q11EdgeS002G029082P07LogY := by
  have hBridge1 : q11EdgeS002G029082P07LogDown = N3.frac (448833259355) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((448833259355 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-100922554533 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS002G029082P07LogDown - (1 : Rat)) = N3.frac (-100922554533) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((448833259355 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (998589073243 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS002G029082P07LogDown + (1 : Rat)) = N3.frac (998589073243) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (998589073243 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (998589073243 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-100922554533 : Int) * 549755813888 * (998589073243 : Int) = (-100922554533 : Int) * 549755813888 * (998589073243 : Int) := rfl
  have hBridge19 : ((q11EdgeS002G029082P07LogDown - (1 : Rat)) / (q11EdgeS002G029082P07LogDown + (1 : Rat))) = N3.frac (-100922554533) (998589073243) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS002G029082P07LogDown = ((q11EdgeS002G029082P07LogDown - (1 : Rat)) / (q11EdgeS002G029082P07LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS002G029082P07LogDown = N3.frac (-100922554533) (998589073243) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS002G029082P07LogY = N3.frac (-100922554533) (998589073243) := rfl
  have hInt23 : (998589073243 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (998589073243 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-100922554533 : Int) * 998589073243 = (-100922554533 : Int) * 998589073243 := rfl
  have hBridge26 : logCoordinate q11EdgeS002G029082P07LogDown = q11EdgeS002G029082P07LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS002G029082P07LogH0 : Rat := ((380902710726147498525230068303801365485818280076622044733188428384822450103483390674038406531961615468032885333774645343148 : Rat) / 379602291666548991866518823268091324371584610336213408219469175246927275362941576415051829200933984920751993022464166695865)
def q11EdgeS002G029082P07LogH1 : Rat := ((383025873173438128156622359493476806100308623799460313122132152095359737117143571308790461497491841 : Rat) / 1142027235116179783739087115804765200867035857861892197591895490078646652955501090769121050778405155)
def q11EdgeS002G029082P07LogH2 : Rat := ((76911949115615195527206833527524257695371137198625024875679862837766319968 : Rat) / 381752233961973134659591335952119369234745643841738348666555474502574529865)
def q11EdgeS002G029082P07LogH3 : Rat := ((11025672381171926754433291435236351035790330120391 : Rat) / 76566353404066394498753667279338093318133893386877)
def q11EdgeS002G029082P07LogH4 : Rat := ((11060649767324647033540340 : Rat) / 98720833582831048235167851)
def q11EdgeS002G029082P07LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G029082P07LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G029082P07LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G029082P07LogP1 : Rat := ((10185362013466358848089 : Rat) / 997180137200313618537049)
def q11EdgeS002G029082P07LogP2 : Rat := ((103741599345363479560721767061504898978951921 : Rat) / 994368226026836292191606068562832380754985628401)
def q11EdgeS002G029082P07LogP3 : Rat := ((1056645745188511665164891681901433731689851389809431303134073728969 : Rat) / 991564244057073077037899573901608751259079594394125580952092141565128649)
def q11EdgeS002G029082P07LogP4 : Rat := ((10762319434733920330942120432421180894006657087728684693638004500739895054364979629590241 : Rat) / 988768168931757388518690143553909264819944465681291945967009082319174591303464147852052857816801)
def q11EdgeS002G029082P07LogP5 : Rat := ((109618119547329607795694630655807094443411836961482993332365850626047263126053288362507651368352787691835899449 : Rat) / 985979978354672706146802138358678764601518468405749112258361494147863052890757341337796958963464895898057124733673160249)
def q11EdgeS002G029082P07LogP6 : Rat := ((1116500230824985122794231686037327160006074805505261801313396101016619867805802835031957702434637571486673131174868798013652869802961 : Rat) / 983199650092474780974934636809915643252530403373365635900076482745490473972728708832668801312734711293807043803453331153555812053065407920565201)
theorem q11EdgeS002G029082P07LogH6_exact : hsum (q11EdgeS002G029082P07LogY ^ 2) 6 0 = q11EdgeS002G029082P07LogH6 := by
  have hBridge1 : q11EdgeS002G029082P07LogY = N3.frac (-100922554533) (998589073243) := rfl
  have hInt2 : (998589073243 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (998589073243 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (997180137200313618537049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-100922554533 : Int) * (-100922554533 : Int) * (997180137200313618537049 : Int) = (10185362013466358848089 : Int) * 998589073243 * 998589073243 := rfl
  have hBridge6 : (q11EdgeS002G029082P07LogY * q11EdgeS002G029082P07LogY) = N3.frac (10185362013466358848089) (997180137200313618537049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G029082P07LogY ^ 2) = (q11EdgeS002G029082P07LogY * q11EdgeS002G029082P07LogY) := pow_two q11EdgeS002G029082P07LogY
  have hBridge8 : (q11EdgeS002G029082P07LogY ^ 2) = N3.frac (10185362013466358848089) (997180137200313618537049) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G029082P07LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS002G029082P07LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS002G029082P07LogH5_exact : hsum (q11EdgeS002G029082P07LogY ^ 2) 5 1 = q11EdgeS002G029082P07LogH5 := by
  have hBridge1 : q11EdgeS002G029082P07LogY = N3.frac (-100922554533) (998589073243) := rfl
  have hInt2 : (998589073243 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (998589073243 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (997180137200313618537049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-100922554533 : Int) * (-100922554533 : Int) * (997180137200313618537049 : Int) = (10185362013466358848089 : Int) * 998589073243 * 998589073243 := rfl
  have hBridge6 : (q11EdgeS002G029082P07LogY * q11EdgeS002G029082P07LogY) = N3.frac (10185362013466358848089) (997180137200313618537049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G029082P07LogY ^ 2) = (q11EdgeS002G029082P07LogY * q11EdgeS002G029082P07LogY) := pow_two q11EdgeS002G029082P07LogY
  have hBridge8 : (q11EdgeS002G029082P07LogY ^ 2) = N3.frac (10185362013466358848089) (997180137200313618537049) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G029082P07LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G029082P07LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (997180137200313618537049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (10185362013466358848089 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 997180137200313618537049 * 1 := rfl
  have hBridge23 : ((q11EdgeS002G029082P07LogY ^ 2) * q11EdgeS002G029082P07LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G029082P07LogY ^ 2) * q11EdgeS002G029082P07LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G029082P07LogY ^ 2) * q11EdgeS002G029082P07LogH6)) = q11EdgeS002G029082P07LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G029082P07LogY ^ 2) 5 0 q11EdgeS002G029082P07LogH6 q11EdgeS002G029082P07LogH5 q11EdgeS002G029082P07LogH6_exact hBridge32
theorem q11EdgeS002G029082P07LogH4_exact : hsum (q11EdgeS002G029082P07LogY ^ 2) 4 2 = q11EdgeS002G029082P07LogH4 := by
  have hBridge1 : q11EdgeS002G029082P07LogY = N3.frac (-100922554533) (998589073243) := rfl
  have hInt2 : (998589073243 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (998589073243 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (997180137200313618537049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-100922554533 : Int) * (-100922554533 : Int) * (997180137200313618537049 : Int) = (10185362013466358848089 : Int) * 998589073243 * 998589073243 := rfl
  have hBridge6 : (q11EdgeS002G029082P07LogY * q11EdgeS002G029082P07LogY) = N3.frac (10185362013466358848089) (997180137200313618537049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G029082P07LogY ^ 2) = (q11EdgeS002G029082P07LogY * q11EdgeS002G029082P07LogY) := pow_two q11EdgeS002G029082P07LogY
  have hBridge8 : (q11EdgeS002G029082P07LogY ^ 2) = N3.frac (10185362013466358848089) (997180137200313618537049) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G029082P07LogH4 = N3.frac (11060649767324647033540340) (98720833582831048235167851) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G029082P07LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (997180137200313618537049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (10968981509203449803907539 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (10185362013466358848089 : Int) * (1 : Int) * (10968981509203449803907539 : Int) = (10185362013466358848089 : Int) * 997180137200313618537049 * 11 := rfl
  have hBridge23 : ((q11EdgeS002G029082P07LogY ^ 2) * q11EdgeS002G029082P07LogH5) = N3.frac (10185362013466358848089) (10968981509203449803907539) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (10968981509203449803907539 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (98720833582831048235167851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 10968981509203449803907539 + (10185362013466358848089 : Int) * 9) * (98720833582831048235167851 : Int) = (11060649767324647033540340 : Int) * 9 * 10968981509203449803907539 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G029082P07LogY ^ 2) * q11EdgeS002G029082P07LogH5)) = N3.frac (11060649767324647033540340) (98720833582831048235167851) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (98720833582831048235167851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (98720833582831048235167851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11060649767324647033540340 : Int) * 98720833582831048235167851 = (11060649767324647033540340 : Int) * 98720833582831048235167851 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G029082P07LogY ^ 2) * q11EdgeS002G029082P07LogH5)) = q11EdgeS002G029082P07LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G029082P07LogY ^ 2) 4 1 q11EdgeS002G029082P07LogH5 q11EdgeS002G029082P07LogH4 q11EdgeS002G029082P07LogH5_exact hBridge32
theorem q11EdgeS002G029082P07LogH3_exact : hsum (q11EdgeS002G029082P07LogY ^ 2) 3 3 = q11EdgeS002G029082P07LogH3 := by
  have hBridge1 : q11EdgeS002G029082P07LogY = N3.frac (-100922554533) (998589073243) := rfl
  have hInt2 : (998589073243 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (998589073243 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (997180137200313618537049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-100922554533 : Int) * (-100922554533 : Int) * (997180137200313618537049 : Int) = (10185362013466358848089 : Int) * 998589073243 * 998589073243 := rfl
  have hBridge6 : (q11EdgeS002G029082P07LogY * q11EdgeS002G029082P07LogY) = N3.frac (10185362013466358848089) (997180137200313618537049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G029082P07LogY ^ 2) = (q11EdgeS002G029082P07LogY * q11EdgeS002G029082P07LogY) := pow_two q11EdgeS002G029082P07LogY
  have hBridge8 : (q11EdgeS002G029082P07LogY ^ 2) = N3.frac (10185362013466358848089) (997180137200313618537049) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G029082P07LogH3 = N3.frac (11025672381171926754433291435236351035790330120391) (76566353404066394498753667279338093318133893386877) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G029082P07LogH4 = N3.frac (11060649767324647033540340) (98720833582831048235167851) := rfl
  have hInt19 : (997180137200313618537049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (98720833582831048235167851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (10938050486295199214107666754191156188304841912411 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (10185362013466358848089 : Int) * (11060649767324647033540340 : Int) * (10938050486295199214107666754191156188304841912411 : Int) = (12517413553818220046517811577884978212212601140 : Int) * 997180137200313618537049 * 98720833582831048235167851 := rfl
  have hBridge23 : ((q11EdgeS002G029082P07LogY ^ 2) * q11EdgeS002G029082P07LogH4) = N3.frac (12517413553818220046517811577884978212212601140) (10938050486295199214107666754191156188304841912411) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (10938050486295199214107666754191156188304841912411 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (76566353404066394498753667279338093318133893386877 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 10938050486295199214107666754191156188304841912411 + (12517413553818220046517811577884978212212601140 : Int) * 7) * (76566353404066394498753667279338093318133893386877 : Int) = (11025672381171926754433291435236351035790330120391 : Int) * 7 * 10938050486295199214107666754191156188304841912411 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G029082P07LogY ^ 2) * q11EdgeS002G029082P07LogH4)) = N3.frac (11025672381171926754433291435236351035790330120391) (76566353404066394498753667279338093318133893386877) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (76566353404066394498753667279338093318133893386877 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (76566353404066394498753667279338093318133893386877 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11025672381171926754433291435236351035790330120391 : Int) * 76566353404066394498753667279338093318133893386877 = (11025672381171926754433291435236351035790330120391 : Int) * 76566353404066394498753667279338093318133893386877 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G029082P07LogY ^ 2) * q11EdgeS002G029082P07LogH4)) = q11EdgeS002G029082P07LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G029082P07LogY ^ 2) 3 2 q11EdgeS002G029082P07LogH4 q11EdgeS002G029082P07LogH3 q11EdgeS002G029082P07LogH4_exact hBridge32
theorem q11EdgeS002G029082P07LogH2_exact : hsum (q11EdgeS002G029082P07LogY ^ 2) 2 4 = q11EdgeS002G029082P07LogH2 := by
  have hBridge1 : q11EdgeS002G029082P07LogY = N3.frac (-100922554533) (998589073243) := rfl
  have hInt2 : (998589073243 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (998589073243 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (997180137200313618537049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-100922554533 : Int) * (-100922554533 : Int) * (997180137200313618537049 : Int) = (10185362013466358848089 : Int) * 998589073243 * 998589073243 := rfl
  have hBridge6 : (q11EdgeS002G029082P07LogY * q11EdgeS002G029082P07LogY) = N3.frac (10185362013466358848089) (997180137200313618537049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G029082P07LogY ^ 2) = (q11EdgeS002G029082P07LogY * q11EdgeS002G029082P07LogY) := pow_two q11EdgeS002G029082P07LogY
  have hBridge8 : (q11EdgeS002G029082P07LogY ^ 2) = N3.frac (10185362013466358848089) (997180137200313618537049) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G029082P07LogH2 = N3.frac (76911949115615195527206833527524257695371137198625024875679862837766319968) (381752233961973134659591335952119369234745643841738348666555474502574529865) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G029082P07LogH3 = N3.frac (11025672381171926754433291435236351035790330120391) (76566353404066394498753667279338093318133893386877) := rfl
  have hInt19 : (997180137200313618537049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (76566353404066394498753667279338093318133893386877 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (76350446792394626931918267190423873846949128768347669733311094900514905973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (10185362013466358848089 : Int) * (11025672381171926754433291435236351035790330120391 : Int) * (76350446792394626931918267190423873846949128768347669733311094900514905973 : Int) = (112300464644113719057713267420076769684401686055471028473753587450282799 : Int) * 997180137200313618537049 * 76566353404066394498753667279338093318133893386877 := rfl
  have hBridge23 : ((q11EdgeS002G029082P07LogY ^ 2) * q11EdgeS002G029082P07LogH3) = N3.frac (112300464644113719057713267420076769684401686055471028473753587450282799) (76350446792394626931918267190423873846949128768347669733311094900514905973) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (76350446792394626931918267190423873846949128768347669733311094900514905973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (381752233961973134659591335952119369234745643841738348666555474502574529865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 76350446792394626931918267190423873846949128768347669733311094900514905973 + (112300464644113719057713267420076769684401686055471028473753587450282799 : Int) * 5) * (381752233961973134659591335952119369234745643841738348666555474502574529865 : Int) = (76911949115615195527206833527524257695371137198625024875679862837766319968 : Int) * 5 * 76350446792394626931918267190423873846949128768347669733311094900514905973 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G029082P07LogY ^ 2) * q11EdgeS002G029082P07LogH3)) = N3.frac (76911949115615195527206833527524257695371137198625024875679862837766319968) (381752233961973134659591335952119369234745643841738348666555474502574529865) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (381752233961973134659591335952119369234745643841738348666555474502574529865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (381752233961973134659591335952119369234745643841738348666555474502574529865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (76911949115615195527206833527524257695371137198625024875679862837766319968 : Int) * 381752233961973134659591335952119369234745643841738348666555474502574529865 = (76911949115615195527206833527524257695371137198625024875679862837766319968 : Int) * 381752233961973134659591335952119369234745643841738348666555474502574529865 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G029082P07LogY ^ 2) * q11EdgeS002G029082P07LogH3)) = q11EdgeS002G029082P07LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G029082P07LogY ^ 2) 2 3 q11EdgeS002G029082P07LogH3 q11EdgeS002G029082P07LogH2 q11EdgeS002G029082P07LogH3_exact hBridge32
theorem q11EdgeS002G029082P07LogH1_exact : hsum (q11EdgeS002G029082P07LogY ^ 2) 1 5 = q11EdgeS002G029082P07LogH1 := by
  have hBridge1 : q11EdgeS002G029082P07LogY = N3.frac (-100922554533) (998589073243) := rfl
  have hInt2 : (998589073243 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (998589073243 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (997180137200313618537049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-100922554533 : Int) * (-100922554533 : Int) * (997180137200313618537049 : Int) = (10185362013466358848089 : Int) * 998589073243 * 998589073243 := rfl
  have hBridge6 : (q11EdgeS002G029082P07LogY * q11EdgeS002G029082P07LogY) = N3.frac (10185362013466358848089) (997180137200313618537049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G029082P07LogY ^ 2) = (q11EdgeS002G029082P07LogY * q11EdgeS002G029082P07LogY) := pow_two q11EdgeS002G029082P07LogY
  have hBridge8 : (q11EdgeS002G029082P07LogY ^ 2) = N3.frac (10185362013466358848089) (997180137200313618537049) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G029082P07LogH1 = N3.frac (383025873173438128156622359493476806100308623799460313122132152095359737117143571308790461497491841) (1142027235116179783739087115804765200867035857861892197591895490078646652955501090769121050778405155) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G029082P07LogH2 = N3.frac (76911949115615195527206833527524257695371137198625024875679862837766319968) (381752233961973134659591335952119369234745643841738348666555474502574529865) := rfl
  have hInt19 : (997180137200313618537049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (381752233961973134659591335952119369234745643841738348666555474502574529865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (380675745038726594579695705268255066955678619287297399197298496692882217651833696923040350259468385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (10185362013466358848089 : Int) * (76911949115615195527206833527524257695371137198625024875679862837766319968 : Int) * (380675745038726594579695705268255066955678619287297399197298496692882217651833696923040350259468385 : Int) = (783376044903844525642218075073913048210001504054304641611218467492506488436624795250037079341152 : Int) * 997180137200313618537049 * 381752233961973134659591335952119369234745643841738348666555474502574529865 := rfl
  have hBridge23 : ((q11EdgeS002G029082P07LogY ^ 2) * q11EdgeS002G029082P07LogH2) = N3.frac (783376044903844525642218075073913048210001504054304641611218467492506488436624795250037079341152) (380675745038726594579695705268255066955678619287297399197298496692882217651833696923040350259468385) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (380675745038726594579695705268255066955678619287297399197298496692882217651833696923040350259468385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1142027235116179783739087115804765200867035857861892197591895490078646652955501090769121050778405155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 380675745038726594579695705268255066955678619287297399197298496692882217651833696923040350259468385 + (783376044903844525642218075073913048210001504054304641611218467492506488436624795250037079341152 : Int) * 3) * (1142027235116179783739087115804765200867035857861892197591895490078646652955501090769121050778405155 : Int) = (383025873173438128156622359493476806100308623799460313122132152095359737117143571308790461497491841 : Int) * 3 * 380675745038726594579695705268255066955678619287297399197298496692882217651833696923040350259468385 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G029082P07LogY ^ 2) * q11EdgeS002G029082P07LogH2)) = N3.frac (383025873173438128156622359493476806100308623799460313122132152095359737117143571308790461497491841) (1142027235116179783739087115804765200867035857861892197591895490078646652955501090769121050778405155) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1142027235116179783739087115804765200867035857861892197591895490078646652955501090769121050778405155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1142027235116179783739087115804765200867035857861892197591895490078646652955501090769121050778405155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (383025873173438128156622359493476806100308623799460313122132152095359737117143571308790461497491841 : Int) * 1142027235116179783739087115804765200867035857861892197591895490078646652955501090769121050778405155 = (383025873173438128156622359493476806100308623799460313122132152095359737117143571308790461497491841 : Int) * 1142027235116179783739087115804765200867035857861892197591895490078646652955501090769121050778405155 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G029082P07LogY ^ 2) * q11EdgeS002G029082P07LogH2)) = q11EdgeS002G029082P07LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G029082P07LogY ^ 2) 1 4 q11EdgeS002G029082P07LogH2 q11EdgeS002G029082P07LogH1 q11EdgeS002G029082P07LogH2_exact hBridge32
theorem q11EdgeS002G029082P07LogH0_exact : hsum (q11EdgeS002G029082P07LogY ^ 2) 0 6 = q11EdgeS002G029082P07LogH0 := by
  have hBridge1 : q11EdgeS002G029082P07LogY = N3.frac (-100922554533) (998589073243) := rfl
  have hInt2 : (998589073243 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (998589073243 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (997180137200313618537049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-100922554533 : Int) * (-100922554533 : Int) * (997180137200313618537049 : Int) = (10185362013466358848089 : Int) * 998589073243 * 998589073243 := rfl
  have hBridge6 : (q11EdgeS002G029082P07LogY * q11EdgeS002G029082P07LogY) = N3.frac (10185362013466358848089) (997180137200313618537049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G029082P07LogY ^ 2) = (q11EdgeS002G029082P07LogY * q11EdgeS002G029082P07LogY) := pow_two q11EdgeS002G029082P07LogY
  have hBridge8 : (q11EdgeS002G029082P07LogY ^ 2) = N3.frac (10185362013466358848089) (997180137200313618537049) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G029082P07LogH0 = N3.frac (380902710726147498525230068303801365485818280076622044733188428384822450103483390674038406531961615468032885333774645343148) (379602291666548991866518823268091324371584610336213408219469175246927275362941576415051829200933984920751993022464166695865) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G029082P07LogH1 = N3.frac (383025873173438128156622359493476806100308623799460313122132152095359737117143571308790461497491841) (1142027235116179783739087115804765200867035857861892197591895490078646652955501090769121050778405155) := rfl
  have hInt19 : (997180137200313618537049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1142027235116179783739087115804765200867035857861892197591895490078646652955501090769121050778405155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (379602291666548991866518823268091324371584610336213408219469175246927275362941576415051829200933984920751993022464166695865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (10185362013466358848089 : Int) * (383025873173438128156622359493476806100308623799460313122132152095359737117143571308790461497491841 : Int) * (379602291666548991866518823268091324371584610336213408219469175246927275362941576415051829200933984920751993022464166695865 : Int) = (1300419059598506658711245035710041114233669740408636513719253137895174740541814258986577331027630547280892311310478647283 : Int) * 997180137200313618537049 * 1142027235116179783739087115804765200867035857861892197591895490078646652955501090769121050778405155 := rfl
  have hBridge23 : ((q11EdgeS002G029082P07LogY ^ 2) * q11EdgeS002G029082P07LogH1) = N3.frac (1300419059598506658711245035710041114233669740408636513719253137895174740541814258986577331027630547280892311310478647283) (379602291666548991866518823268091324371584610336213408219469175246927275362941576415051829200933984920751993022464166695865) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (379602291666548991866518823268091324371584610336213408219469175246927275362941576415051829200933984920751993022464166695865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (379602291666548991866518823268091324371584610336213408219469175246927275362941576415051829200933984920751993022464166695865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 379602291666548991866518823268091324371584610336213408219469175246927275362941576415051829200933984920751993022464166695865 + (1300419059598506658711245035710041114233669740408636513719253137895174740541814258986577331027630547280892311310478647283 : Int) * 1) * (379602291666548991866518823268091324371584610336213408219469175246927275362941576415051829200933984920751993022464166695865 : Int) = (380902710726147498525230068303801365485818280076622044733188428384822450103483390674038406531961615468032885333774645343148 : Int) * 1 * 379602291666548991866518823268091324371584610336213408219469175246927275362941576415051829200933984920751993022464166695865 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G029082P07LogY ^ 2) * q11EdgeS002G029082P07LogH1)) = N3.frac (380902710726147498525230068303801365485818280076622044733188428384822450103483390674038406531961615468032885333774645343148) (379602291666548991866518823268091324371584610336213408219469175246927275362941576415051829200933984920751993022464166695865) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (379602291666548991866518823268091324371584610336213408219469175246927275362941576415051829200933984920751993022464166695865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (379602291666548991866518823268091324371584610336213408219469175246927275362941576415051829200933984920751993022464166695865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (380902710726147498525230068303801365485818280076622044733188428384822450103483390674038406531961615468032885333774645343148 : Int) * 379602291666548991866518823268091324371584610336213408219469175246927275362941576415051829200933984920751993022464166695865 = (380902710726147498525230068303801365485818280076622044733188428384822450103483390674038406531961615468032885333774645343148 : Int) * 379602291666548991866518823268091324371584610336213408219469175246927275362941576415051829200933984920751993022464166695865 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G029082P07LogY ^ 2) * q11EdgeS002G029082P07LogH1)) = q11EdgeS002G029082P07LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G029082P07LogY ^ 2) 0 5 q11EdgeS002G029082P07LogH1 q11EdgeS002G029082P07LogH0 q11EdgeS002G029082P07LogH1_exact hBridge32
theorem q11EdgeS002G029082P07LogP0_exact : (q11EdgeS002G029082P07LogY ^ 2) ^ (0 : Nat) = q11EdgeS002G029082P07LogP0 := by
  have hBridge1 : q11EdgeS002G029082P07LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G029082P07LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS002G029082P07LogP1_exact : (q11EdgeS002G029082P07LogY ^ 2) ^ (1 : Nat) = q11EdgeS002G029082P07LogP1 := by
  have hBridge1 : q11EdgeS002G029082P07LogP1 = N3.frac (10185362013466358848089) (997180137200313618537049) := rfl
  have hBridge2 : q11EdgeS002G029082P07LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G029082P07LogY = N3.frac (-100922554533) (998589073243) := rfl
  have hInt4 : (998589073243 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (998589073243 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (997180137200313618537049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-100922554533 : Int) * (-100922554533 : Int) * (997180137200313618537049 : Int) = (10185362013466358848089 : Int) * 998589073243 * 998589073243 := rfl
  have hBridge8 : (q11EdgeS002G029082P07LogY * q11EdgeS002G029082P07LogY) = N3.frac (10185362013466358848089) (997180137200313618537049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G029082P07LogY ^ 2) = (q11EdgeS002G029082P07LogY * q11EdgeS002G029082P07LogY) := pow_two q11EdgeS002G029082P07LogY
  have hBridge10 : (q11EdgeS002G029082P07LogY ^ 2) = N3.frac (10185362013466358848089) (997180137200313618537049) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (997180137200313618537049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (997180137200313618537049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (10185362013466358848089 : Int) * (997180137200313618537049 : Int) = (10185362013466358848089 : Int) * 1 * 997180137200313618537049 := rfl
  have hBridge15 : (q11EdgeS002G029082P07LogP0 * (q11EdgeS002G029082P07LogY ^ 2)) = N3.frac (10185362013466358848089) (997180137200313618537049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (997180137200313618537049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (997180137200313618537049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (10185362013466358848089 : Int) * 997180137200313618537049 = (10185362013466358848089 : Int) * 997180137200313618537049 := rfl
  have hBridge19 : (q11EdgeS002G029082P07LogP0 * (q11EdgeS002G029082P07LogY ^ 2)) = q11EdgeS002G029082P07LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G029082P07LogY ^ 2) 0 q11EdgeS002G029082P07LogP0 q11EdgeS002G029082P07LogP1 q11EdgeS002G029082P07LogP0_exact hBridge19
theorem q11EdgeS002G029082P07LogP2_exact : (q11EdgeS002G029082P07LogY ^ 2) ^ (2 : Nat) = q11EdgeS002G029082P07LogP2 := by
  have hBridge1 : q11EdgeS002G029082P07LogP2 = N3.frac (103741599345363479560721767061504898978951921) (994368226026836292191606068562832380754985628401) := rfl
  have hBridge2 : q11EdgeS002G029082P07LogP1 = N3.frac (10185362013466358848089) (997180137200313618537049) := rfl
  have hBridge3 : q11EdgeS002G029082P07LogY = N3.frac (-100922554533) (998589073243) := rfl
  have hInt4 : (998589073243 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (998589073243 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (997180137200313618537049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-100922554533 : Int) * (-100922554533 : Int) * (997180137200313618537049 : Int) = (10185362013466358848089 : Int) * 998589073243 * 998589073243 := rfl
  have hBridge8 : (q11EdgeS002G029082P07LogY * q11EdgeS002G029082P07LogY) = N3.frac (10185362013466358848089) (997180137200313618537049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G029082P07LogY ^ 2) = (q11EdgeS002G029082P07LogY * q11EdgeS002G029082P07LogY) := pow_two q11EdgeS002G029082P07LogY
  have hBridge10 : (q11EdgeS002G029082P07LogY ^ 2) = N3.frac (10185362013466358848089) (997180137200313618537049) := hBridge9.trans hBridge8
  have hInt11 : (997180137200313618537049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (997180137200313618537049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (994368226026836292191606068562832380754985628401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (10185362013466358848089 : Int) * (10185362013466358848089 : Int) * (994368226026836292191606068562832380754985628401 : Int) = (103741599345363479560721767061504898978951921 : Int) * 997180137200313618537049 * 997180137200313618537049 := rfl
  have hBridge15 : (q11EdgeS002G029082P07LogP1 * (q11EdgeS002G029082P07LogY ^ 2)) = N3.frac (103741599345363479560721767061504898978951921) (994368226026836292191606068562832380754985628401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (994368226026836292191606068562832380754985628401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (994368226026836292191606068562832380754985628401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (103741599345363479560721767061504898978951921 : Int) * 994368226026836292191606068562832380754985628401 = (103741599345363479560721767061504898978951921 : Int) * 994368226026836292191606068562832380754985628401 := rfl
  have hBridge19 : (q11EdgeS002G029082P07LogP1 * (q11EdgeS002G029082P07LogY ^ 2)) = q11EdgeS002G029082P07LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G029082P07LogY ^ 2) 1 q11EdgeS002G029082P07LogP1 q11EdgeS002G029082P07LogP2 q11EdgeS002G029082P07LogP1_exact hBridge19
theorem q11EdgeS002G029082P07LogP3_exact : (q11EdgeS002G029082P07LogY ^ 2) ^ (3 : Nat) = q11EdgeS002G029082P07LogP3 := by
  have hBridge1 : q11EdgeS002G029082P07LogP3 = N3.frac (1056645745188511665164891681901433731689851389809431303134073728969) (991564244057073077037899573901608751259079594394125580952092141565128649) := rfl
  have hBridge2 : q11EdgeS002G029082P07LogP2 = N3.frac (103741599345363479560721767061504898978951921) (994368226026836292191606068562832380754985628401) := rfl
  have hBridge3 : q11EdgeS002G029082P07LogY = N3.frac (-100922554533) (998589073243) := rfl
  have hInt4 : (998589073243 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (998589073243 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (997180137200313618537049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-100922554533 : Int) * (-100922554533 : Int) * (997180137200313618537049 : Int) = (10185362013466358848089 : Int) * 998589073243 * 998589073243 := rfl
  have hBridge8 : (q11EdgeS002G029082P07LogY * q11EdgeS002G029082P07LogY) = N3.frac (10185362013466358848089) (997180137200313618537049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G029082P07LogY ^ 2) = (q11EdgeS002G029082P07LogY * q11EdgeS002G029082P07LogY) := pow_two q11EdgeS002G029082P07LogY
  have hBridge10 : (q11EdgeS002G029082P07LogY ^ 2) = N3.frac (10185362013466358848089) (997180137200313618537049) := hBridge9.trans hBridge8
  have hInt11 : (994368226026836292191606068562832380754985628401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (997180137200313618537049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (991564244057073077037899573901608751259079594394125580952092141565128649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (103741599345363479560721767061504898978951921 : Int) * (10185362013466358848089 : Int) * (991564244057073077037899573901608751259079594394125580952092141565128649 : Int) = (1056645745188511665164891681901433731689851389809431303134073728969 : Int) * 994368226026836292191606068562832380754985628401 * 997180137200313618537049 := rfl
  have hBridge15 : (q11EdgeS002G029082P07LogP2 * (q11EdgeS002G029082P07LogY ^ 2)) = N3.frac (1056645745188511665164891681901433731689851389809431303134073728969) (991564244057073077037899573901608751259079594394125580952092141565128649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (991564244057073077037899573901608751259079594394125580952092141565128649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (991564244057073077037899573901608751259079594394125580952092141565128649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1056645745188511665164891681901433731689851389809431303134073728969 : Int) * 991564244057073077037899573901608751259079594394125580952092141565128649 = (1056645745188511665164891681901433731689851389809431303134073728969 : Int) * 991564244057073077037899573901608751259079594394125580952092141565128649 := rfl
  have hBridge19 : (q11EdgeS002G029082P07LogP2 * (q11EdgeS002G029082P07LogY ^ 2)) = q11EdgeS002G029082P07LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G029082P07LogY ^ 2) 2 q11EdgeS002G029082P07LogP2 q11EdgeS002G029082P07LogP3 q11EdgeS002G029082P07LogP2_exact hBridge19
theorem q11EdgeS002G029082P07LogP4_exact : (q11EdgeS002G029082P07LogY ^ 2) ^ (4 : Nat) = q11EdgeS002G029082P07LogP4 := by
  have hBridge1 : q11EdgeS002G029082P07LogP4 = N3.frac (10762319434733920330942120432421180894006657087728684693638004500739895054364979629590241) (988768168931757388518690143553909264819944465681291945967009082319174591303464147852052857816801) := rfl
  have hBridge2 : q11EdgeS002G029082P07LogP3 = N3.frac (1056645745188511665164891681901433731689851389809431303134073728969) (991564244057073077037899573901608751259079594394125580952092141565128649) := rfl
  have hBridge3 : q11EdgeS002G029082P07LogY = N3.frac (-100922554533) (998589073243) := rfl
  have hInt4 : (998589073243 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (998589073243 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (997180137200313618537049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-100922554533 : Int) * (-100922554533 : Int) * (997180137200313618537049 : Int) = (10185362013466358848089 : Int) * 998589073243 * 998589073243 := rfl
  have hBridge8 : (q11EdgeS002G029082P07LogY * q11EdgeS002G029082P07LogY) = N3.frac (10185362013466358848089) (997180137200313618537049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G029082P07LogY ^ 2) = (q11EdgeS002G029082P07LogY * q11EdgeS002G029082P07LogY) := pow_two q11EdgeS002G029082P07LogY
  have hBridge10 : (q11EdgeS002G029082P07LogY ^ 2) = N3.frac (10185362013466358848089) (997180137200313618537049) := hBridge9.trans hBridge8
  have hInt11 : (991564244057073077037899573901608751259079594394125580952092141565128649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (997180137200313618537049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (988768168931757388518690143553909264819944465681291945967009082319174591303464147852052857816801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1056645745188511665164891681901433731689851389809431303134073728969 : Int) * (10185362013466358848089 : Int) * (988768168931757388518690143553909264819944465681291945967009082319174591303464147852052857816801 : Int) = (10762319434733920330942120432421180894006657087728684693638004500739895054364979629590241 : Int) * 991564244057073077037899573901608751259079594394125580952092141565128649 * 997180137200313618537049 := rfl
  have hBridge15 : (q11EdgeS002G029082P07LogP3 * (q11EdgeS002G029082P07LogY ^ 2)) = N3.frac (10762319434733920330942120432421180894006657087728684693638004500739895054364979629590241) (988768168931757388518690143553909264819944465681291945967009082319174591303464147852052857816801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (988768168931757388518690143553909264819944465681291945967009082319174591303464147852052857816801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (988768168931757388518690143553909264819944465681291945967009082319174591303464147852052857816801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (10762319434733920330942120432421180894006657087728684693638004500739895054364979629590241 : Int) * 988768168931757388518690143553909264819944465681291945967009082319174591303464147852052857816801 = (10762319434733920330942120432421180894006657087728684693638004500739895054364979629590241 : Int) * 988768168931757388518690143553909264819944465681291945967009082319174591303464147852052857816801 := rfl
  have hBridge19 : (q11EdgeS002G029082P07LogP3 * (q11EdgeS002G029082P07LogY ^ 2)) = q11EdgeS002G029082P07LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G029082P07LogY ^ 2) 3 q11EdgeS002G029082P07LogP3 q11EdgeS002G029082P07LogP4 q11EdgeS002G029082P07LogP3_exact hBridge19
theorem q11EdgeS002G029082P07LogP5_exact : (q11EdgeS002G029082P07LogY ^ 2) ^ (5 : Nat) = q11EdgeS002G029082P07LogP5 := by
  have hBridge1 : q11EdgeS002G029082P07LogP5 = N3.frac (109618119547329607795694630655807094443411836961482993332365850626047263126053288362507651368352787691835899449) (985979978354672706146802138358678764601518468405749112258361494147863052890757341337796958963464895898057124733673160249) := rfl
  have hBridge2 : q11EdgeS002G029082P07LogP4 = N3.frac (10762319434733920330942120432421180894006657087728684693638004500739895054364979629590241) (988768168931757388518690143553909264819944465681291945967009082319174591303464147852052857816801) := rfl
  have hBridge3 : q11EdgeS002G029082P07LogY = N3.frac (-100922554533) (998589073243) := rfl
  have hInt4 : (998589073243 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (998589073243 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (997180137200313618537049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-100922554533 : Int) * (-100922554533 : Int) * (997180137200313618537049 : Int) = (10185362013466358848089 : Int) * 998589073243 * 998589073243 := rfl
  have hBridge8 : (q11EdgeS002G029082P07LogY * q11EdgeS002G029082P07LogY) = N3.frac (10185362013466358848089) (997180137200313618537049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G029082P07LogY ^ 2) = (q11EdgeS002G029082P07LogY * q11EdgeS002G029082P07LogY) := pow_two q11EdgeS002G029082P07LogY
  have hBridge10 : (q11EdgeS002G029082P07LogY ^ 2) = N3.frac (10185362013466358848089) (997180137200313618537049) := hBridge9.trans hBridge8
  have hInt11 : (988768168931757388518690143553909264819944465681291945967009082319174591303464147852052857816801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (997180137200313618537049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (985979978354672706146802138358678764601518468405749112258361494147863052890757341337796958963464895898057124733673160249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (10762319434733920330942120432421180894006657087728684693638004500739895054364979629590241 : Int) * (10185362013466358848089 : Int) * (985979978354672706146802138358678764601518468405749112258361494147863052890757341337796958963464895898057124733673160249 : Int) = (109618119547329607795694630655807094443411836961482993332365850626047263126053288362507651368352787691835899449 : Int) * 988768168931757388518690143553909264819944465681291945967009082319174591303464147852052857816801 * 997180137200313618537049 := rfl
  have hBridge15 : (q11EdgeS002G029082P07LogP4 * (q11EdgeS002G029082P07LogY ^ 2)) = N3.frac (109618119547329607795694630655807094443411836961482993332365850626047263126053288362507651368352787691835899449) (985979978354672706146802138358678764601518468405749112258361494147863052890757341337796958963464895898057124733673160249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (985979978354672706146802138358678764601518468405749112258361494147863052890757341337796958963464895898057124733673160249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (985979978354672706146802138358678764601518468405749112258361494147863052890757341337796958963464895898057124733673160249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (109618119547329607795694630655807094443411836961482993332365850626047263126053288362507651368352787691835899449 : Int) * 985979978354672706146802138358678764601518468405749112258361494147863052890757341337796958963464895898057124733673160249 = (109618119547329607795694630655807094443411836961482993332365850626047263126053288362507651368352787691835899449 : Int) * 985979978354672706146802138358678764601518468405749112258361494147863052890757341337796958963464895898057124733673160249 := rfl
  have hBridge19 : (q11EdgeS002G029082P07LogP4 * (q11EdgeS002G029082P07LogY ^ 2)) = q11EdgeS002G029082P07LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G029082P07LogY ^ 2) 4 q11EdgeS002G029082P07LogP4 q11EdgeS002G029082P07LogP5 q11EdgeS002G029082P07LogP4_exact hBridge19
theorem q11EdgeS002G029082P07LogP6_exact : (q11EdgeS002G029082P07LogY ^ 2) ^ (6 : Nat) = q11EdgeS002G029082P07LogP6 := by
  have hBridge1 : q11EdgeS002G029082P07LogP6 = N3.frac (1116500230824985122794231686037327160006074805505261801313396101016619867805802835031957702434637571486673131174868798013652869802961) (983199650092474780974934636809915643252530403373365635900076482745490473972728708832668801312734711293807043803453331153555812053065407920565201) := rfl
  have hBridge2 : q11EdgeS002G029082P07LogP5 = N3.frac (109618119547329607795694630655807094443411836961482993332365850626047263126053288362507651368352787691835899449) (985979978354672706146802138358678764601518468405749112258361494147863052890757341337796958963464895898057124733673160249) := rfl
  have hBridge3 : q11EdgeS002G029082P07LogY = N3.frac (-100922554533) (998589073243) := rfl
  have hInt4 : (998589073243 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (998589073243 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (997180137200313618537049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-100922554533 : Int) * (-100922554533 : Int) * (997180137200313618537049 : Int) = (10185362013466358848089 : Int) * 998589073243 * 998589073243 := rfl
  have hBridge8 : (q11EdgeS002G029082P07LogY * q11EdgeS002G029082P07LogY) = N3.frac (10185362013466358848089) (997180137200313618537049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G029082P07LogY ^ 2) = (q11EdgeS002G029082P07LogY * q11EdgeS002G029082P07LogY) := pow_two q11EdgeS002G029082P07LogY
  have hBridge10 : (q11EdgeS002G029082P07LogY ^ 2) = N3.frac (10185362013466358848089) (997180137200313618537049) := hBridge9.trans hBridge8
  have hInt11 : (985979978354672706146802138358678764601518468405749112258361494147863052890757341337796958963464895898057124733673160249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (997180137200313618537049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (983199650092474780974934636809915643252530403373365635900076482745490473972728708832668801312734711293807043803453331153555812053065407920565201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (109618119547329607795694630655807094443411836961482993332365850626047263126053288362507651368352787691835899449 : Int) * (10185362013466358848089 : Int) * (983199650092474780974934636809915643252530403373365635900076482745490473972728708832668801312734711293807043803453331153555812053065407920565201 : Int) = (1116500230824985122794231686037327160006074805505261801313396101016619867805802835031957702434637571486673131174868798013652869802961 : Int) * 985979978354672706146802138358678764601518468405749112258361494147863052890757341337796958963464895898057124733673160249 * 997180137200313618537049 := rfl
  have hBridge15 : (q11EdgeS002G029082P07LogP5 * (q11EdgeS002G029082P07LogY ^ 2)) = N3.frac (1116500230824985122794231686037327160006074805505261801313396101016619867805802835031957702434637571486673131174868798013652869802961) (983199650092474780974934636809915643252530403373365635900076482745490473972728708832668801312734711293807043803453331153555812053065407920565201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (983199650092474780974934636809915643252530403373365635900076482745490473972728708832668801312734711293807043803453331153555812053065407920565201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (983199650092474780974934636809915643252530403373365635900076482745490473972728708832668801312734711293807043803453331153555812053065407920565201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1116500230824985122794231686037327160006074805505261801313396101016619867805802835031957702434637571486673131174868798013652869802961 : Int) * 983199650092474780974934636809915643252530403373365635900076482745490473972728708832668801312734711293807043803453331153555812053065407920565201 = (1116500230824985122794231686037327160006074805505261801313396101016619867805802835031957702434637571486673131174868798013652869802961 : Int) * 983199650092474780974934636809915643252530403373365635900076482745490473972728708832668801312734711293807043803453331153555812053065407920565201 := rfl
  have hBridge19 : (q11EdgeS002G029082P07LogP5 * (q11EdgeS002G029082P07LogY ^ 2)) = q11EdgeS002G029082P07LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G029082P07LogY ^ 2) 5 q11EdgeS002G029082P07LogP5 q11EdgeS002G029082P07LogP6 q11EdgeS002G029082P07LogP5_exact hBridge19
def q11EdgeS002G029082P07LogPositive : QI := ⟨((134779354259 : Rat) / 274877906944), ((539117417039 : Rat) / 1099511627776)⟩
theorem q11EdgeS002G029082P07LogPositive_exact : logPos q11EdgeS002G029082P07LogArgument q11EdgeS002G029082P07LogK = q11EdgeS002G029082P07LogPositive := by
  refine q11LogPos082_exact q11EdgeS002G029082P07LogArgument q11EdgeS002G029082P07LogK q11EdgeS002G029082P07LogDown q11EdgeS002G029082P07LogUp q11EdgeS002G029082P07LogY q11EdgeS002G029082P07LogH0 q11EdgeS002G029082P07LogP6 q11EdgeS002G029082P07LogPositive
    q11EdgeS002G029082P07LogDown_exact q11EdgeS002G029082P07LogUp_exact q11EdgeS002G029082P07LogY_exact q11EdgeS002G029082P07LogH0_exact q11EdgeS002G029082P07LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G029082P07LogDown = N3.frac (448833259355) (549755813888) := rfl
  have hBridge5 : q11EdgeS002G029082P07LogUp = N3.frac (897666518711) (1099511627776) := rfl
  have hBridge6 : q11EdgeS002G029082P07LogY = N3.frac (-100922554533) (998589073243) := rfl
  have hBridge7 : q11EdgeS002G029082P07LogH0 = N3.frac (380902710726147498525230068303801365485818280076622044733188428384822450103483390674038406531961615468032885333774645343148) (379602291666548991866518823268091324371584610336213408219469175246927275362941576415051829200933984920751993022464166695865) := rfl
  have hBridge8 : q11EdgeS002G029082P07LogP6 = N3.frac (1116500230824985122794231686037327160006074805505261801313396101016619867805802835031957702434637571486673131174868798013652869802961) (983199650092474780974934636809915643252530403373365635900076482745490473972728708832668801312734711293807043803453331153555812053065407920565201) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (448833259355 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 448833259354 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS002G029082P07LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (998589073243 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 998589073242 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-100922554533 : Int) * 1 < (0 : Int) * 998589073243 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 100922554532 rfl
  have hBridge16 : q11EdgeS002G029082P07LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS002G029082P07LogY) = N3.frac (100922554533) (998589073243) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-100922554533) (998589073243))
  have hInt18 : (998589073243 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (379602291666548991866518823268091324371584610336213408219469175246927275362941576415051829200933984920751993022464166695865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (379066700636218139772042976487898220137709175399000625955750162459234663588098895258660072437572593232036669510947694701000095790240195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-100922554533 : Int) * (380902710726147498525230068303801365485818280076622044733188428384822450103483390674038406531961615468032885333774645343148 : Int) * (379066700636218139772042976487898220137709175399000625955750162459234663588098895258660072437572593232036669510947694701000095790240195 : Int) = (-38441674595027144948914068644761708119442359409161155728015174598631808830091473988560384710558319544535325188335207551376588527889884 : Int) * 998589073243 * 379602291666548991866518823268091324371584610336213408219469175246927275362941576415051829200933984920751993022464166695865 := rfl
  have hBridge22 : (q11EdgeS002G029082P07LogY * q11EdgeS002G029082P07LogH0) = N3.frac (-38441674595027144948914068644761708119442359409161155728015174598631808830091473988560384710558319544535325188335207551376588527889884) (379066700636218139772042976487898220137709175399000625955750162459234663588098895258660072437572593232036669510947694701000095790240195) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (379066700636218139772042976487898220137709175399000625955750162459234663588098895258660072437572593232036669510947694701000095790240195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (379066700636218139772042976487898220137709175399000625955750162459234663588098895258660072437572593232036669510947694701000095790240195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-38441674595027144948914068644761708119442359409161155728015174598631808830091473988560384710558319544535325188335207551376588527889884 : Int) * (379066700636218139772042976487898220137709175399000625955750162459234663588098895258660072437572593232036669510947694701000095790240195 : Int) = (-76883349190054289897828137289523416238884718818322311456030349197263617660182947977120769421116639089070650376670415102753177055779768 : Int) * 1 * 379066700636218139772042976487898220137709175399000625955750162459234663588098895258660072437572593232036669510947694701000095790240195 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS002G029082P07LogY * q11EdgeS002G029082P07LogH0)) = N3.frac (-76883349190054289897828137289523416238884718818322311456030349197263617660182947977120769421116639089070650376670415102753177055779768) (379066700636218139772042976487898220137709175399000625955750162459234663588098895258660072437572593232036669510947694701000095790240195) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (998589073243 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (983199650092474780974934636809915643252530403373365635900076482745490473972728708832668801312734711293807043803453331153555812053065407920565201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (981812427398686270782109386984514456148552541719290151263240745057638412641911973809074726665243457164799941356955967799630478482146874832658955827346016843 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (100922554533 : Int) * (1116500230824985122794231686037327160006074805505261801313396101016619867805802835031957702434637571486673131174868798013652869802961 : Int) * (981812427398686270782109386984514456148552541719290151263240745057638412641911973809074726665243457164799941356955967799630478482146874832658955827346016843 : Int) = (112680055431541648634114548671938684979275101169882152761493029028279395347962387672358754021709097176454454963741558626653043831221280487372213 : Int) * 998589073243 * 983199650092474780974934636809915643252530403373365635900076482745490473972728708832668801312734711293807043803453331153555812053065407920565201 := rfl
  have hBridge32 : ((-q11EdgeS002G029082P07LogY) * q11EdgeS002G029082P07LogP6) = N3.frac (112680055431541648634114548671938684979275101169882152761493029028279395347962387672358754021709097176454454963741558626653043831221280487372213) (981812427398686270782109386984514456148552541719290151263240745057638412641911973809074726665243457164799941356955967799630478482146874832658955827346016843) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (998589073243 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (998589073243 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (997180137200313618537049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-100922554533 : Int) * (-100922554533 : Int) * (997180137200313618537049 : Int) = (10185362013466358848089 : Int) * 998589073243 * 998589073243 := rfl
  have hBridge37 : (q11EdgeS002G029082P07LogY * q11EdgeS002G029082P07LogY) = N3.frac (10185362013466358848089) (997180137200313618537049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS002G029082P07LogY ^ 2) = (q11EdgeS002G029082P07LogY * q11EdgeS002G029082P07LogY) := pow_two q11EdgeS002G029082P07LogY
  have hBridge39 : (q11EdgeS002G029082P07LogY ^ 2) = N3.frac (10185362013466358848089) (997180137200313618537049) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (997180137200313618537049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (997180137200313618537049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 997180137200313618537049 - (10185362013466358848089 : Int) * 1) * (997180137200313618537049 : Int) = (986994775186847259688960 : Int) * 1 * 997180137200313618537049 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS002G029082P07LogY ^ 2)) = N3.frac (986994775186847259688960) (997180137200313618537049) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (981812427398686270782109386984514456148552541719290151263240745057638412641911973809074726665243457164799941356955967799630478482146874832658955827346016843 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (997180137200313618537049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (971784033701984555762178749303421710576703103306971630515803645025136124319799194443396006292651970463191913197987523342690163358389051060586936059790622720 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (986994775186847259688960 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (112680055431541648634114548671938684979275101169882152761493029028279395347962387672358754021709097176454454963741558626653043831221280487372213 : Int) * 997180137200313618537049 * (971784033701984555762178749303421710576703103306971630515803645025136124319799194443396006292651970463191913197987523342690163358389051060586936059790622720 : Int) = (112680055431541648634114548671938684979275101169882152761493029028279395347962387672358754021709097176454454963741558626653043831221280487372213 : Int) * 981812427398686270782109386984514456148552541719290151263240745057638412641911973809074726665243457164799941356955967799630478482146874832658955827346016843 * (986994775186847259688960 : Int) := rfl
  have hBridge50 : (((-q11EdgeS002G029082P07LogY) * q11EdgeS002G029082P07LogP6) / ((1 : Rat) - (q11EdgeS002G029082P07LogY ^ 2))) = N3.frac (112680055431541648634114548671938684979275101169882152761493029028279395347962387672358754021709097176454454963741558626653043831221280487372213) (971784033701984555762178749303421710576703103306971630515803645025136124319799194443396006292651970463191913197987523342690163358389051060586936059790622720) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (971784033701984555762178749303421710576703103306971630515803645025136124319799194443396006292651970463191913197987523342690163358389051060586936059790622720 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (485892016850992277881089374651710855288351551653485815257901822512568062159899597221698003146325985231595956598993761671345081679194525530293468029895311360 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (112680055431541648634114548671938684979275101169882152761493029028279395347962387672358754021709097176454454963741558626653043831221280487372213 : Int) * (485892016850992277881089374651710855288351551653485815257901822512568062159899597221698003146325985231595956598993761671345081679194525530293468029895311360 : Int) = (112680055431541648634114548671938684979275101169882152761493029028279395347962387672358754021709097176454454963741558626653043831221280487372213 : Int) * 1 * 971784033701984555762178749303421710576703103306971630515803645025136124319799194443396006292651970463191913197987523342690163358389051060586936059790622720 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS002G029082P07LogY) * q11EdgeS002G029082P07LogP6) / ((1 : Rat) - (q11EdgeS002G029082P07LogY ^ 2)))) = N3.frac (112680055431541648634114548671938684979275101169882152761493029028279395347962387672358754021709097176454454963741558626653043831221280487372213) (485892016850992277881089374651710855288351551653485815257901822512568062159899597221698003146325985231595956598993761671345081679194525530293468029895311360) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge61 : (q11EdgeS002G029082P07LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS002G029082P07LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge62 : (q11EdgeS002G029082P07LogK : Rat) = N3.frac (1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS002G029082P07LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((897666518711 : Int) * 549755813888 - (448833259355 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge71 : (q11EdgeS002G029082P07LogUp - q11EdgeS002G029082P07LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (897666518710 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (448833259355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 549755813888 * (897666518710 : Int) = (1 : Int) * 1099511627776 * (448833259355 : Int) := rfl
  have hBridge77 : ((q11EdgeS002G029082P07LogUp - q11EdgeS002G029082P07LogDown) / q11EdgeS002G029082P07LogDown) = N3.frac (1) (897666518710) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (379066700636218139772042976487898220137709175399000625955750162459234663588098895258660072437572593232036669510947694701000095790240195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (485892016850992277881089374651710855288351551653485815257901822512568062159899597221698003146325985231595956598993761671345081679194525530293468029895311360 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (37413685297526405396843881848181735857203069477318407774858440333467740786312268986070746242267100862832888658122519648693571289297978465832597038301938974720 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-76883349190054289897828137289523416238884718818322311456030349197263617660182947977120769421116639089070650376670415102753177055779768 : Int) * 485892016850992277881089374651710855288351551653485815257901822512568062159899597221698003146325985231595956598993761671345081679194525530293468029895311360 - (112680055431541648634114548671938684979275101169882152761493029028279395347962387672358754021709097176454454963741558626653043831221280487372213 : Int) * 379066700636218139772042976487898220137709175399000625955750162459234663588098895258660072437572593232036669510947694701000095790240195) * (37413685297526405396843881848181735857203069477318407774858440333467740786312268986070746242267100862832888658122519648693571289297978465832597038301938974720 : Int) = (-7588346394953627285004500880877092334403757529600408928105666490792589402961829697510886929235386800369399356590897908085485476069952108606920900878121756529 : Int) * 379066700636218139772042976487898220137709175399000625955750162459234663588098895258660072437572593232036669510947694701000095790240195 * 485892016850992277881089374651710855288351551653485815257901822512568062159899597221698003146325985231595956598993761671345081679194525530293468029895311360 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS002G029082P07LogY * q11EdgeS002G029082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS002G029082P07LogY) * q11EdgeS002G029082P07LogP6) / ((1 : Rat) - (q11EdgeS002G029082P07LogY ^ 2))))) = N3.frac (-7588346394953627285004500880877092334403757529600408928105666490792589402961829697510886929235386800369399356590897908085485476069952108606920900878121756529) (37413685297526405396843881848181735857203069477318407774858440333467740786312268986070746242267100862832888658122519648693571289297978465832597038301938974720) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS002G029082P07LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (37413685297526405396843881848181735857203069477318407774858440333467740786312268986070746242267100862832888658122519648693571289297978465832597038301938974720 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (3568047075035706081089389977281735978813464114887085702405780824038290098792292498213839172579488836558617463886501278752667550020025106986293510275072000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-7588346394953627285004500880877092334403757529600408928105666490792589402961829697510886929235386800369399356590897908085485476069952108606920900878121756529 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 37413685297526405396843881848181735857203069477318407774858440333467740786312268986070746242267100862832888658122519648693571289297978465832597038301938974720) * (3568047075035706081089389977281735978813464114887085702405780824038290098792292498213839172579488836558617463886501278752667550020025106986293510275072000000000000000000000 : Int) = (1749500664080036085291700696669272622990126101432481369953798354193851717943108456112392849433552535739624601768419284414041361066750503548657823663755010935489302546562399 : Int) * 37413685297526405396843881848181735857203069477318407774858440333467740786312268986070746242267100862832888658122519648693571289297978465832597038301938974720 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS002G029082P07LogY * q11EdgeS002G029082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS002G029082P07LogY) * q11EdgeS002G029082P07LogP6) / ((1 : Rat) - (q11EdgeS002G029082P07LogY ^ 2))))) + ((q11EdgeS002G029082P07LogK : Rat) * L2.lo)) = N3.frac (1749500664080036085291700696669272622990126101432481369953798354193851717943108456112392849433552535739624601768419284414041361066750503548657823663755010935489302546562399) (3568047075035706081089389977281735978813464114887085702405780824038290098792292498213839172579488836558617463886501278752667550020025106986293510275072000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (379066700636218139772042976487898220137709175399000625955750162459234663588098895258660072437572593232036669510947694701000095790240195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (485892016850992277881089374651710855288351551653485815257901822512568062159899597221698003146325985231595956598993761671345081679194525530293468029895311360 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (37413685297526405396843881848181735857203069477318407774858440333467740786312268986070746242267100862832888658122519648693571289297978465832597038301938974720 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-76883349190054289897828137289523416238884718818322311456030349197263617660182947977120769421116639089070650376670415102753177055779768 : Int) * 485892016850992277881089374651710855288351551653485815257901822512568062159899597221698003146325985231595956598993761671345081679194525530293468029895311360 + (112680055431541648634114548671938684979275101169882152761493029028279395347962387672358754021709097176454454963741558626653043831221280487372213 : Int) * 379066700636218139772042976487898220137709175399000625955750162459234663588098895258660072437572593232036669510947694701000095790240195) * (37413685297526405396843881848181735857203069477318407774858440333467740786312268986070746242267100862832888658122519648693571289297978465832597038301938974720 : Int) = (-7588346394936274556468043466987438693908278972113600562525504639267319476491474670627300721533843552250056155625723922021069276041447539856912823683066435727 : Int) * 379066700636218139772042976487898220137709175399000625955750162459234663588098895258660072437572593232036669510947694701000095790240195 * 485892016850992277881089374651710855288351551653485815257901822512568062159899597221698003146325985231595956598993761671345081679194525530293468029895311360 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS002G029082P07LogY * q11EdgeS002G029082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS002G029082P07LogY) * q11EdgeS002G029082P07LogP6) / ((1 : Rat) - (q11EdgeS002G029082P07LogY ^ 2))))) = N3.frac (-7588346394936274556468043466987438693908278972113600562525504639267319476491474670627300721533843552250056155625723922021069276041447539856912823683066435727) (37413685297526405396843881848181735857203069477318407774858440333467740786312268986070746242267100862832888658122519648693571289297978465832597038301938974720) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (37413685297526405396843881848181735857203069477318407774858440333467740786312268986070746242267100862832888658122519648693571289297978465832597038301938974720 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (897666518710 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (7482737059505281079368776369636347171440613895463681554971688066693548157262453797214149248453420172566577731624503929738714257859595693166519407660387794944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-7588346394936274556468043466987438693908278972113600562525504639267319476491474670627300721533843552250056155625723922021069276041447539856912823683066435727 : Int) * 897666518710 + (1 : Int) * 37413685297526405396843881848181735857203069477318407774858440333467740786312268986070746242267100862832888658122519648693571289297978465832597038301938974720) * (7482737059505281079368776369636347171440613895463681554971688066693548157262453797214149248453420172566577731624503929738714257859595693166519407660387794944 : Int) = (-1517669278978919146392564575363860185608551053070947596538648010402898899760840343081361856844626377153881360842610341216899778215227681872633386299443814019 : Int) * 37413685297526405396843881848181735857203069477318407774858440333467740786312268986070746242267100862832888658122519648693571289297978465832597038301938974720 * 897666518710 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS002G029082P07LogY * q11EdgeS002G029082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS002G029082P07LogY) * q11EdgeS002G029082P07LogP6) / ((1 : Rat) - (q11EdgeS002G029082P07LogY ^ 2))))) + ((q11EdgeS002G029082P07LogUp - q11EdgeS002G029082P07LogDown) / q11EdgeS002G029082P07LogDown)) = N3.frac (-1517669278978919146392564575363860185608551053070947596538648010402898899760840343081361856844626377153881360842610341216899778215227681872633386299443814019) (7482737059505281079368776369636347171440613895463681554971688066693548157262453797214149248453420172566577731624503929738714257859595693166519407660387794944) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS002G029082P07LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (7482737059505281079368776369636347171440613895463681554971688066693548157262453797214149248453420172566577731624503929738714257859595693166519407660387794944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (3568047075035706081089389977281735978813464114887085702405780824038290098792292498213839172579488836558617463886501278752667550020025106986293510275072000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-1517669278978919146392564575363860185608551053070947596538648010402898899760840343081361856844626377153881360842610341216899778215227681872633386299443814019 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 7482737059505281079368776369636347171440613895463681554971688066693548157262453797214149248453420172566577731624503929738714257859595693166519407660387794944) * (3568047075035706081089389977281735978813464114887085702405780824038290098792292498213839172579488836558617463886501278752667550020025106986293510275072000000000000000000000 : Int) = (1749500664085665772894610899587832442379263955636072972400319112656320181071435484619391425197118284296339927946027135715598851763842199228555851147714272343325510607618721 : Int) * 7482737059505281079368776369636347171440613895463681554971688066693548157262453797214149248453420172566577731624503929738714257859595693166519407660387794944 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS002G029082P07LogY * q11EdgeS002G029082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS002G029082P07LogY) * q11EdgeS002G029082P07LogP6) / ((1 : Rat) - (q11EdgeS002G029082P07LogY ^ 2))))) + ((q11EdgeS002G029082P07LogUp - q11EdgeS002G029082P07LogDown) / q11EdgeS002G029082P07LogDown)) + ((q11EdgeS002G029082P07LogK : Rat) * L2.hi)) = N3.frac (1749500664085665772894610899587832442379263955636072972400319112656320181071435484619391425197118284296339927946027135715598851763842199228555851147714272343325510607618721) (3568047075035706081089389977281735978813464114887085702405780824038290098792292498213839172579488836558617463886501278752667550020025106986293510275072000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (3568047075035706081089389977281735978813464114887085702405780824038290098792292498213839172579488836558617463886501278752667550020025106986293510275072000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (539117417036 : Int) * 3568047075035706081089389977281735978813464114887085702405780824038290098792292498213839172579488836558617463886501278752667550020025106986293510275072000000000000000000000 ≤ (1749500664080036085291700696669272622990126101432481369953798354193851717943108456112392849433552535739624601768419284414041361066750503548657823663755010935489302546562399 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1728709774506715201188941869762716484130877762124957323489121823847210439402700376898769162808447655878876328302565795483132193332312601706501667229931570005765357645594624 rfl
  have hInt115 : (1749500664080036085291700696669272622990126101432481369953798354193851717943108456112392849433552535739624601768419284414041361066750503548657823663755010935489302546562399 : Int) * 1099511627776 < ((539117417036 : Int)+1) * 3568047075035706081089389977281735978813464114887085702405780824038290098792292498213839172579488836558617463886501278752667550020025106986293510275072000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1839337300528990879900448107519019494682586352762128378916659000191079659389592121315070009771041180679741135583935483269535356687712505279791843045140429994234642354405375 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS002G029082P07LogY * q11EdgeS002G029082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS002G029082P07LogY) * q11EdgeS002G029082P07LogP6) / ((1 : Rat) - (q11EdgeS002G029082P07LogY ^ 2))))) + ((q11EdgeS002G029082P07LogK : Rat) * L2.lo))) = N3.frac (539117417036) 1099511627776 := root129_rdn_cert (539117417036 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (3568047075035706081089389977281735978813464114887085702405780824038290098792292498213839172579488836558617463886501278752667550020025106986293510275072000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((539117417039 : Int)-1) * 3568047075035706081089389977281735978813464114887085702405780824038290098792292498213839172579488836558617463886501278752667550020025106986293510275072000000000000000000000 < (1749500664085665772894610899587832442379263955636072972400319112656320181071435484619391425197118284296339927946027135715598851763842199228555851147714272343325510607618721 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 782522604581467764754334893378772575154716443849089043520387073062518531205274426382929127243460924150034066902800078383064359428969628313547886480474097209214753881194495 rfl
  have hInt119 : (1749500664085665772894610899587832442379263955636072972400319112656320181071435484619391425197118284296339927946027135715598851763842199228555851147714272343325510607618721 : Int) * 1099511627776 ≤ (539117417039 : Int) * 3568047075035706081089389977281735978813464114887085702405780824038290098792292498213839172579488836558617463886501278752667550020025106986293510275072000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2785524470454238316335055083902963403658747671037996658885393750975771567587018071830910045336027912408583396983701200369603190591055478672745623794597902790785246118805504 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS002G029082P07LogY * q11EdgeS002G029082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS002G029082P07LogY) * q11EdgeS002G029082P07LogP6) / ((1 : Rat) - (q11EdgeS002G029082P07LogY ^ 2))))) + ((q11EdgeS002G029082P07LogUp - q11EdgeS002G029082P07LogDown) / q11EdgeS002G029082P07LogDown)) + ((q11EdgeS002G029082P07LogK : Rat) * L2.hi))) = N3.frac (539117417039) 1099511627776 := root129_rup_cert (539117417039 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS002G029082P07LogPositive.lo = N3.frac (134779354259) (274877906944) := rfl
  have hBridge122 : q11EdgeS002G029082P07LogPositive.hi = N3.frac (539117417039) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (539117417036 : Int) * 274877906944 = (134779354259 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS002G029082P07LogY * q11EdgeS002G029082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS002G029082P07LogY) * q11EdgeS002G029082P07LogP6) / ((1 : Rat) - (q11EdgeS002G029082P07LogY ^ 2))))) + ((q11EdgeS002G029082P07LogK : Rat) * L2.lo))) = q11EdgeS002G029082P07LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (539117417039 : Int) * 1099511627776 = (539117417039 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS002G029082P07LogY * q11EdgeS002G029082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS002G029082P07LogY) * q11EdgeS002G029082P07LogP6) / ((1 : Rat) - (q11EdgeS002G029082P07LogY ^ 2))))) + ((q11EdgeS002G029082P07LogUp - q11EdgeS002G029082P07LogDown) / q11EdgeS002G029082P07LogDown)) + ((q11EdgeS002G029082P07LogK : Rat) * L2.hi))) = q11EdgeS002G029082P07LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS002G029082P07LogValue : QI := ⟨((134779354259 : Rat) / 274877906944), ((539117417039 : Rat) / 1099511627776)⟩
theorem q11EdgeS002G029082P07LogValue_exact : logI q11EdgeS002G029082P07LogArgument = q11EdgeS002G029082P07LogValue := by
  refine q11LogI082_exact q11EdgeS002G029082P07LogArgument q11EdgeS002G029082P07LogK q11EdgeS002G029082P07LogPositive q11EdgeS002G029082P07LogValue q11EdgeS002G029082P07LogK_exact q11EdgeS002G029082P07LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G029082P07LogArgument = N3.frac (9870954651859278415824332985064874489) (6045245751485183022078239290594140625) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (6045245751485183022078239290594140625 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6045245751485183022078239290594140624 rfl
  have hInt7 : (0 : Int) * 6045245751485183022078239290594140625 < (9870954651859278415824332985064874489 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9870954651859278415824332985064874488 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS002G029082P07LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G029082P07LogPositive.lo = N3.frac (134779354259) (274877906944) := rfl
  have hBridge10 : q11EdgeS002G029082P07LogPositive.hi = N3.frac (539117417039) (1099511627776) := rfl
  have hBridge11 : q11EdgeS002G029082P07LogValue.lo = N3.frac (134779354259) (274877906944) := rfl
  have hBridge12 : q11EdgeS002G029082P07LogValue.hi = N3.frac (539117417039) (1099511627776) := rfl
  have hInt13 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (134779354259 : Int) * 274877906944 = (134779354259 : Int) * 274877906944 := rfl
  have hBridge16 : q11EdgeS002G029082P07LogPositive.lo = q11EdgeS002G029082P07LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (539117417039 : Int) * 1099511627776 = (539117417039 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS002G029082P07LogPositive.hi = q11EdgeS002G029082P07LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS002G029082P07AtanMagnitude : Rat := ((3106354589861305067 : Rat) / 470654665234375000)
def q11EdgeS002G029082P07AtanReduced : Rat := ((470654665234375000 : Rat) / 3106354589861305067)
def q11EdgeS002G029082P07AtanRatio : Rat := ((-71984466407282651 : Rat) / 758592530863505604)
def q11EdgeS002G029082P07AtanDown : Rat := ((-104335008077 : Rat) / 1099511627776)
def q11EdgeS002G029082P07AtanUp : Rat := ((-26083752019 : Rat) / 274877906944)
def q11EdgeS002G029082P07AtanIndex : Nat := 1
theorem q11EdgeS002G029082P07AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS002G029082P07AtanArgument = q11EdgeS002G029082P07AtanMagnitude := by
  have hBridge1 : q11EdgeS002G029082P07AtanArgument = N3.frac (3106354589861305067) (470654665234375000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (470654665234375000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 470654665234374999 rfl
  have hInt5 : (0 : Int) * 470654665234375000 ≤ (3106354589861305067 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3106354589861305067 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS002G029082P07AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS002G029082P07AtanMagnitude = N3.frac (3106354589861305067) (470654665234375000) := rfl
  have hInt8 : (470654665234375000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (470654665234375000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (3106354589861305067 : Int) * 470654665234375000 = (3106354589861305067 : Int) * 470654665234375000 := rfl
  have hBridge11 : q11EdgeS002G029082P07AtanArgument = q11EdgeS002G029082P07AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS002G029082P07AtanReduced_exact : q11AtanPArg082 q11EdgeS002G029082P07AtanMagnitude = q11EdgeS002G029082P07AtanReduced := by
  have hBridge1 : q11EdgeS002G029082P07AtanMagnitude = N3.frac (3106354589861305067) (470654665234375000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (470654665234375000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 470654665234374999 rfl
  have hInt5 : (1 : Int) * 470654665234375000 < (3106354589861305067 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2635699924626930066 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS002G029082P07AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (470654665234375000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (3106354589861305067 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (3106354589861305067 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 470654665234375000 * (3106354589861305067 : Int) = (470654665234375000 : Int) * 1 * (3106354589861305067 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS002G029082P07AtanMagnitude) = N3.frac (470654665234375000) (3106354589861305067) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS002G029082P07AtanReduced = N3.frac (470654665234375000) (3106354589861305067) := rfl
  have hInt14 : (3106354589861305067 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3106354589861305067 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (470654665234375000 : Int) * 3106354589861305067 = (470654665234375000 : Int) * 3106354589861305067 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS002G029082P07AtanMagnitude) = q11EdgeS002G029082P07AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS002G029082P07AtanIndex_exact : atIdx q11EdgeS002G029082P07AtanReduced = q11EdgeS002G029082P07AtanIndex := by
  have hBridge1 : q11EdgeS002G029082P07AtanReduced = N3.frac (470654665234375000) (3106354589861305067) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (3106354589861305067 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3106354589861305066 rfl
  have hInt12 : (1 : Int) * 3106354589861305067 ≤ (470654665234375000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 658882732013694933 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS002G029082P07AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (3106354589861305067 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3106354589861305066 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (470654665234375000 : Int) * 8 < (3 : Int) * 3106354589861305067 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5553826447708915200 rfl
  have hBridge25 : q11EdgeS002G029082P07AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS002G029082P07AtanIndex]
theorem q11EdgeS002G029082P07AtanRatio_exact : (q11EdgeS002G029082P07AtanReduced - (q11EdgeS002G029082P07AtanIndex : Rat) / 4) / (1 + q11EdgeS002G029082P07AtanReduced * ((q11EdgeS002G029082P07AtanIndex : Rat) / 4)) = q11EdgeS002G029082P07AtanRatio := by
  have hBridge1 : q11EdgeS002G029082P07AtanReduced = N3.frac (470654665234375000) (3106354589861305067) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS002G029082P07AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS002G029082P07AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS002G029082P07AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS002G029082P07AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (3106354589861305067 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (12425418359445220268 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((470654665234375000 : Int) * 4 - (1 : Int) * 3106354589861305067) * (12425418359445220268 : Int) = (-1223735928923805067 : Int) * 3106354589861305067 * 4 := rfl
  have hBridge16 : (q11EdgeS002G029082P07AtanReduced - ((q11EdgeS002G029082P07AtanIndex : Rat) / (4 : Rat))) = N3.frac (-1223735928923805067) (12425418359445220268) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (3106354589861305067 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3106354589861305067 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (470654665234375000 : Int) * (1 : Int) * (3106354589861305067 : Int) = (117663666308593750 : Int) * 3106354589861305067 * 4 := rfl
  have hBridge22 : (q11EdgeS002G029082P07AtanReduced * ((q11EdgeS002G029082P07AtanIndex : Rat) / (4 : Rat))) = N3.frac (117663666308593750) (3106354589861305067) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (3106354589861305067 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3106354589861305067 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 3106354589861305067 + (117663666308593750 : Int) * 1) * (3106354589861305067 : Int) = (3224018256169898817 : Int) * 1 * 3106354589861305067 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS002G029082P07AtanReduced * ((q11EdgeS002G029082P07AtanIndex : Rat) / (4 : Rat)))) = N3.frac (3224018256169898817) (3106354589861305067) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (12425418359445220268 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (3106354589861305067 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (758592530863505604 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3224018256169898817 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-1223735928923805067 : Int) * 3106354589861305067 * (758592530863505604 : Int) = (-71984466407282651 : Int) * 12425418359445220268 * (3224018256169898817 : Int) := rfl
  have hBridge33 : ((q11EdgeS002G029082P07AtanReduced - ((q11EdgeS002G029082P07AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G029082P07AtanReduced * ((q11EdgeS002G029082P07AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-71984466407282651) (758592530863505604) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS002G029082P07AtanRatio = N3.frac (-71984466407282651) (758592530863505604) := rfl
  have hInt35 : (758592530863505604 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (758592530863505604 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-71984466407282651 : Int) * 758592530863505604 = (-71984466407282651 : Int) * 758592530863505604 := rfl
  have hBridge38 : ((q11EdgeS002G029082P07AtanReduced - ((q11EdgeS002G029082P07AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G029082P07AtanReduced * ((q11EdgeS002G029082P07AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS002G029082P07AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS002G029082P07AtanDown_exact : rdn q11EdgeS002G029082P07AtanRatio = q11EdgeS002G029082P07AtanDown := by
  have hBridge1 : q11EdgeS002G029082P07AtanRatio = N3.frac (-71984466407282651) (758592530863505604) := rfl
  have hInt2 : 0 < (758592530863505604 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-104335008077 : Int) * 758592530863505604 ≤ (-71984466407282651 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 737590795940249332 rfl
  have hInt4 : (-71984466407282651 : Int) * 1099511627776 < ((-104335008077 : Int)+1) * 758592530863505604 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 21001734923256271 rfl
  have hBridge5 : (rdn q11EdgeS002G029082P07AtanRatio) = N3.frac (-104335008077) 1099511627776 := root129_rdn_cert (-104335008077 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G029082P07AtanDown = N3.frac (-104335008077) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-104335008077 : Int) * 1099511627776 = (-104335008077 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS002G029082P07AtanRatio) = q11EdgeS002G029082P07AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS002G029082P07AtanUp_exact : rup q11EdgeS002G029082P07AtanRatio = q11EdgeS002G029082P07AtanUp := by
  have hBridge1 : q11EdgeS002G029082P07AtanRatio = N3.frac (-71984466407282651) (758592530863505604) := rfl
  have hInt2 : 0 < (758592530863505604 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-104335008076 : Int)-1) * 758592530863505604 < (-71984466407282651 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 737590795940249331 rfl
  have hInt4 : (-71984466407282651 : Int) * 1099511627776 ≤ (-104335008076 : Int) * 758592530863505604 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 21001734923256272 rfl
  have hBridge5 : (rup q11EdgeS002G029082P07AtanRatio) = N3.frac (-104335008076) 1099511627776 := root129_rup_cert (-104335008076 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G029082P07AtanUp = N3.frac (-26083752019) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-104335008076 : Int) * 274877906944 = (-26083752019 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS002G029082P07AtanRatio) = q11EdgeS002G029082P07AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS002G029082P07AtanH0 : Rat := ((8920784034382826882474660988085628897072008440928451603595202381968183525595451741582346662559376736989950075214957257092653 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS002G029082P07AtanH1 : Rat := ((2453821320530767897151205978249681330454700529643210389812650696087424892442554302188883599968296603 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS002G029082P07AtanH2 : Rat := ((1216604509221593441335638657007467033519606227909389886336676073922141096413 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS002G029082P07AtanH3 : Rat := ((143682798593780571737681775058425999292184312212399 : Rat) / (693 * 2 ^ 160))
def q11EdgeS002G029082P07AtanH4 : Rat := ((13200211870567072024626575 : Rat) / (99 * 2 ^ 80))
def q11EdgeS002G029082P07AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G029082P07AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G029082P07AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G029082P07AtanP1 : Rat := ((10885793910427655237929 : Rat) / (1 * 2 ^ 80))
def q11EdgeS002G029082P07AtanP2 : Rat := ((118500509060303821669437107427308109600209041 : Rat) / (1 * 2 ^ 160))
def q11EdgeS002G029082P07AtanP3 : Rat := ((1289972119911232528075776348225277499343895095927808916496991916089 : Rat) / (1 * 2 ^ 240))
def q11EdgeS002G029082P07AtanP4 : Rat := ((14042370647551148128583604855186655417159474036803771701489276534673035989077830898139681 : Rat) / (1 * 2 ^ 320))
def q11EdgeS002G029082P07AtanP5 : Rat := ((152862352883080338072008994712563870073496480680772685471648119521134632731191951931108629377185863041531160649 : Rat) / (1 * 2 ^ 400))
def q11EdgeS002G029082P07AtanP6 : Rat := ((1664028070148279272117617137203856741100928846623078133764092571847061459412872278277374982525485152748639485011597063705815617055921 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS002G029082P07AtanH6_exact : hsum (-q11EdgeS002G029082P07AtanDown ^ 2) 6 0 = q11EdgeS002G029082P07AtanH6 := by
  have hBridge1 : q11EdgeS002G029082P07AtanDown = N3.frac (-104335008077) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-104335008077 : Int) * (-104335008077 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10885793910427655237929 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G029082P07AtanDown * q11EdgeS002G029082P07AtanDown) = N3.frac (10885793910427655237929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G029082P07AtanDown ^ 2) = (q11EdgeS002G029082P07AtanDown * q11EdgeS002G029082P07AtanDown) := pow_two q11EdgeS002G029082P07AtanDown
  have hBridge8 : (q11EdgeS002G029082P07AtanDown ^ 2) = N3.frac (10885793910427655237929) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G029082P07AtanDown ^ 2)) = N3.frac (-10885793910427655237929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (10885793910427655237929) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G029082P07AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS002G029082P07AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS002G029082P07AtanH5_exact : hsum (-q11EdgeS002G029082P07AtanDown ^ 2) 5 1 = q11EdgeS002G029082P07AtanH5 := by
  have hBridge1 : q11EdgeS002G029082P07AtanDown = N3.frac (-104335008077) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-104335008077 : Int) * (-104335008077 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10885793910427655237929 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G029082P07AtanDown * q11EdgeS002G029082P07AtanDown) = N3.frac (10885793910427655237929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G029082P07AtanDown ^ 2) = (q11EdgeS002G029082P07AtanDown * q11EdgeS002G029082P07AtanDown) := pow_two q11EdgeS002G029082P07AtanDown
  have hBridge8 : (q11EdgeS002G029082P07AtanDown ^ 2) = N3.frac (10885793910427655237929) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G029082P07AtanDown ^ 2)) = N3.frac (-10885793910427655237929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (10885793910427655237929) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G029082P07AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G029082P07AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-10885793910427655237929 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS002G029082P07AtanDown ^ 2)) * q11EdgeS002G029082P07AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G029082P07AtanDown ^ 2)) * q11EdgeS002G029082P07AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G029082P07AtanDown ^ 2)) * q11EdgeS002G029082P07AtanH6)) = q11EdgeS002G029082P07AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G029082P07AtanDown ^ 2) 5 0 q11EdgeS002G029082P07AtanH6 q11EdgeS002G029082P07AtanH5 q11EdgeS002G029082P07AtanH6_exact hBridge33
private theorem root158SharedFracBridge_a967a59f115d7684 : q11EdgeS002G029082P07AtanH4 = N3.frac (13200211870567072024626575) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS002G029082P07AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G029082P07AtanH4_exact : hsum (-q11EdgeS002G029082P07AtanDown ^ 2) 4 2 = q11EdgeS002G029082P07AtanH4 := by
  have hBridge1 : q11EdgeS002G029082P07AtanDown = N3.frac (-104335008077) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-104335008077 : Int) * (-104335008077 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10885793910427655237929 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G029082P07AtanDown * q11EdgeS002G029082P07AtanDown) = N3.frac (10885793910427655237929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G029082P07AtanDown ^ 2) = (q11EdgeS002G029082P07AtanDown * q11EdgeS002G029082P07AtanDown) := pow_two q11EdgeS002G029082P07AtanDown
  have hBridge8 : (q11EdgeS002G029082P07AtanDown ^ 2) = N3.frac (10885793910427655237929) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G029082P07AtanDown ^ 2)) = N3.frac (-10885793910427655237929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (10885793910427655237929) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G029082P07AtanH4 = N3.frac (13200211870567072024626575) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_a967a59f115d7684
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G029082P07AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-10885793910427655237929 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-10885793910427655237929 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS002G029082P07AtanDown ^ 2)) * q11EdgeS002G029082P07AtanH5) = N3.frac (-10885793910427655237929) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-10885793910427655237929 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13200211870567072024626575 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G029082P07AtanDown ^ 2)) * q11EdgeS002G029082P07AtanH5)) = N3.frac (13200211870567072024626575) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13200211870567072024626575 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13200211870567072024626575 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G029082P07AtanDown ^ 2)) * q11EdgeS002G029082P07AtanH5)) = q11EdgeS002G029082P07AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G029082P07AtanDown ^ 2) 4 1 q11EdgeS002G029082P07AtanH5 q11EdgeS002G029082P07AtanH4 q11EdgeS002G029082P07AtanH5_exact hBridge33
private theorem root158SharedFracBridge_862791172f386c2b : q11EdgeS002G029082P07AtanH3 = N3.frac (143682798593780571737681775058425999292184312212399) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS002G029082P07AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G029082P07AtanH3_exact : hsum (-q11EdgeS002G029082P07AtanDown ^ 2) 3 3 = q11EdgeS002G029082P07AtanH3 := by
  have hBridge1 : q11EdgeS002G029082P07AtanDown = N3.frac (-104335008077) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-104335008077 : Int) * (-104335008077 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10885793910427655237929 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G029082P07AtanDown * q11EdgeS002G029082P07AtanDown) = N3.frac (10885793910427655237929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G029082P07AtanDown ^ 2) = (q11EdgeS002G029082P07AtanDown * q11EdgeS002G029082P07AtanDown) := pow_two q11EdgeS002G029082P07AtanDown
  have hBridge8 : (q11EdgeS002G029082P07AtanDown ^ 2) = N3.frac (10885793910427655237929) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G029082P07AtanDown ^ 2)) = N3.frac (-10885793910427655237929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (10885793910427655237929) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G029082P07AtanH3 = N3.frac (143682798593780571737681775058425999292184312212399) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_862791172f386c2b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G029082P07AtanH4 = N3.frac (13200211870567072024626575) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_a967a59f115d7684
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-10885793910427655237929 : Int) * (13200211870567072024626575 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-143694785996973880640431911498002807679001363175 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G029082P07AtanDown ^ 2)) * q11EdgeS002G029082P07AtanH4) = N3.frac (-143694785996973880640431911498002807679001363175) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-143694785996973880640431911498002807679001363175 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (143682798593780571737681775058425999292184312212399 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G029082P07AtanDown ^ 2)) * q11EdgeS002G029082P07AtanH4)) = N3.frac (143682798593780571737681775058425999292184312212399) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (143682798593780571737681775058425999292184312212399 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (143682798593780571737681775058425999292184312212399 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G029082P07AtanDown ^ 2)) * q11EdgeS002G029082P07AtanH4)) = q11EdgeS002G029082P07AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G029082P07AtanDown ^ 2) 3 2 q11EdgeS002G029082P07AtanH4 q11EdgeS002G029082P07AtanH3 q11EdgeS002G029082P07AtanH4_exact hBridge33
private theorem root158SharedFracBridge_e2b53946153bbb64 : q11EdgeS002G029082P07AtanH2 = N3.frac (1216604509221593441335638657007467033519606227909389886336676073922141096413) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS002G029082P07AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G029082P07AtanH2_exact : hsum (-q11EdgeS002G029082P07AtanDown ^ 2) 2 4 = q11EdgeS002G029082P07AtanH2 := by
  have hBridge1 : q11EdgeS002G029082P07AtanDown = N3.frac (-104335008077) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-104335008077 : Int) * (-104335008077 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10885793910427655237929 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G029082P07AtanDown * q11EdgeS002G029082P07AtanDown) = N3.frac (10885793910427655237929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G029082P07AtanDown ^ 2) = (q11EdgeS002G029082P07AtanDown * q11EdgeS002G029082P07AtanDown) := pow_two q11EdgeS002G029082P07AtanDown
  have hBridge8 : (q11EdgeS002G029082P07AtanDown ^ 2) = N3.frac (10885793910427655237929) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G029082P07AtanDown ^ 2)) = N3.frac (-10885793910427655237929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (10885793910427655237929) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G029082P07AtanH2 = N3.frac (1216604509221593441335638657007467033519606227909389886336676073922141096413) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_e2b53946153bbb64
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G029082P07AtanH3 = N3.frac (143682798593780571737681775058425999292184312212399) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_862791172f386c2b
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-10885793910427655237929 : Int) * (143682798593780571737681775058425999292184312212399 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-1564101333965379813117302201475099589768022525082810328319404714728881671 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G029082P07AtanDown ^ 2)) * q11EdgeS002G029082P07AtanH3) = N3.frac (-1564101333965379813117302201475099589768022525082810328319404714728881671) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-1564101333965379813117302201475099589768022525082810328319404714728881671 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1216604509221593441335638657007467033519606227909389886336676073922141096413 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G029082P07AtanDown ^ 2)) * q11EdgeS002G029082P07AtanH3)) = N3.frac (1216604509221593441335638657007467033519606227909389886336676073922141096413) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1216604509221593441335638657007467033519606227909389886336676073922141096413 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1216604509221593441335638657007467033519606227909389886336676073922141096413 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G029082P07AtanDown ^ 2)) * q11EdgeS002G029082P07AtanH3)) = q11EdgeS002G029082P07AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G029082P07AtanDown ^ 2) 2 3 q11EdgeS002G029082P07AtanH3 q11EdgeS002G029082P07AtanH2 q11EdgeS002G029082P07AtanH3_exact hBridge33
private theorem root158SharedFracBridge_5161c9819ab57bf7 : q11EdgeS002G029082P07AtanH1 = N3.frac (2453821320530767897151205978249681330454700529643210389812650696087424892442554302188883599968296603) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS002G029082P07AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G029082P07AtanH1_exact : hsum (-q11EdgeS002G029082P07AtanDown ^ 2) 1 5 = q11EdgeS002G029082P07AtanH1 := by
  have hBridge1 : q11EdgeS002G029082P07AtanDown = N3.frac (-104335008077) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-104335008077 : Int) * (-104335008077 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10885793910427655237929 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G029082P07AtanDown * q11EdgeS002G029082P07AtanDown) = N3.frac (10885793910427655237929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G029082P07AtanDown ^ 2) = (q11EdgeS002G029082P07AtanDown * q11EdgeS002G029082P07AtanDown) := pow_two q11EdgeS002G029082P07AtanDown
  have hBridge8 : (q11EdgeS002G029082P07AtanDown ^ 2) = N3.frac (10885793910427655237929) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G029082P07AtanDown ^ 2)) = N3.frac (-10885793910427655237929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (10885793910427655237929) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G029082P07AtanH1 = N3.frac (2453821320530767897151205978249681330454700529643210389812650696087424892442554302188883599968296603) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_5161c9819ab57bf7
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G029082P07AtanH2 = N3.frac (1216604509221593441335638657007467033519606227909389886336676073922141096413) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_e2b53946153bbb64
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-10885793910427655237929 : Int) * (1216604509221593441335638657007467033519606227909389886336676073922141096413 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-13243705957883248015044092376151361911423193678723559476182360947238890834085533087637610443448677 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G029082P07AtanDown ^ 2)) * q11EdgeS002G029082P07AtanH2) = N3.frac (-13243705957883248015044092376151361911423193678723559476182360947238890834085533087637610443448677) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-13243705957883248015044092376151361911423193678723559476182360947238890834085533087637610443448677 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2453821320530767897151205978249681330454700529643210389812650696087424892442554302188883599968296603 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G029082P07AtanDown ^ 2)) * q11EdgeS002G029082P07AtanH2)) = N3.frac (2453821320530767897151205978249681330454700529643210389812650696087424892442554302188883599968296603) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2453821320530767897151205978249681330454700529643210389812650696087424892442554302188883599968296603 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2453821320530767897151205978249681330454700529643210389812650696087424892442554302188883599968296603 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G029082P07AtanDown ^ 2)) * q11EdgeS002G029082P07AtanH2)) = q11EdgeS002G029082P07AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G029082P07AtanDown ^ 2) 1 4 q11EdgeS002G029082P07AtanH2 q11EdgeS002G029082P07AtanH1 q11EdgeS002G029082P07AtanH2_exact hBridge33
private theorem root158SharedFracBridge_4c3711e1ef8c4f29 : q11EdgeS002G029082P07AtanH0 = N3.frac (8920784034382826882474660988085628897072008440928451603595202381968183525595451741582346662559376736989950075214957257092653) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS002G029082P07AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G029082P07AtanH0_exact : hsum (-q11EdgeS002G029082P07AtanDown ^ 2) 0 6 = q11EdgeS002G029082P07AtanH0 := by
  have hBridge1 : q11EdgeS002G029082P07AtanDown = N3.frac (-104335008077) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-104335008077 : Int) * (-104335008077 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10885793910427655237929 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G029082P07AtanDown * q11EdgeS002G029082P07AtanDown) = N3.frac (10885793910427655237929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G029082P07AtanDown ^ 2) = (q11EdgeS002G029082P07AtanDown * q11EdgeS002G029082P07AtanDown) := pow_two q11EdgeS002G029082P07AtanDown
  have hBridge8 : (q11EdgeS002G029082P07AtanDown ^ 2) = N3.frac (10885793910427655237929) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G029082P07AtanDown ^ 2)) = N3.frac (-10885793910427655237929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (10885793910427655237929) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G029082P07AtanH0 = N3.frac (8920784034382826882474660988085628897072008440928451603595202381968183525595451741582346662559376736989950075214957257092653) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_4c3711e1ef8c4f29
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G029082P07AtanH1 = N3.frac (2453821320530767897151205978249681330454700529643210389812650696087424892442554302188883599968296603) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_5161c9819ab57bf7
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-10885793910427655237929 : Int) * (2453821320530767897151205978249681330454700529643210389812650696087424892442554302188883599968296603 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-26711793188311380683098942904807247480422131224807868363032288445160484692902997809374486556300848935454415670612807455187 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G029082P07AtanDown ^ 2)) * q11EdgeS002G029082P07AtanH1) = N3.frac (-26711793188311380683098942904807247480422131224807868363032288445160484692902997809374486556300848935454415670612807455187) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-26711793188311380683098942904807247480422131224807868363032288445160484692902997809374486556300848935454415670612807455187 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8920784034382826882474660988085628897072008440928451603595202381968183525595451741582346662559376736989950075214957257092653 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G029082P07AtanDown ^ 2)) * q11EdgeS002G029082P07AtanH1)) = N3.frac (8920784034382826882474660988085628897072008440928451603595202381968183525595451741582346662559376736989950075214957257092653) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8920784034382826882474660988085628897072008440928451603595202381968183525595451741582346662559376736989950075214957257092653 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8920784034382826882474660988085628897072008440928451603595202381968183525595451741582346662559376736989950075214957257092653 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G029082P07AtanDown ^ 2)) * q11EdgeS002G029082P07AtanH1)) = q11EdgeS002G029082P07AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G029082P07AtanDown ^ 2) 0 5 q11EdgeS002G029082P07AtanH1 q11EdgeS002G029082P07AtanH0 q11EdgeS002G029082P07AtanH1_exact hBridge33
theorem q11EdgeS002G029082P07AtanP0_exact : (q11EdgeS002G029082P07AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS002G029082P07AtanP0 := by
  have hBridge1 : q11EdgeS002G029082P07AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G029082P07AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_3a0c06da896dbb7f : q11EdgeS002G029082P07AtanP1 = N3.frac (10885793910427655237929) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS002G029082P07AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G029082P07AtanP1_exact : (q11EdgeS002G029082P07AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS002G029082P07AtanP1 := by
  have hBridge1 : q11EdgeS002G029082P07AtanP1 = N3.frac (10885793910427655237929) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_3a0c06da896dbb7f
  have hBridge2 : q11EdgeS002G029082P07AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G029082P07AtanDown = N3.frac (-104335008077) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-104335008077 : Int) * (-104335008077 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10885793910427655237929 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G029082P07AtanDown * q11EdgeS002G029082P07AtanDown) = N3.frac (10885793910427655237929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G029082P07AtanDown ^ 2) = (q11EdgeS002G029082P07AtanDown * q11EdgeS002G029082P07AtanDown) := pow_two q11EdgeS002G029082P07AtanDown
  have hBridge10 : (q11EdgeS002G029082P07AtanDown ^ 2) = N3.frac (10885793910427655237929) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (10885793910427655237929 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10885793910427655237929 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G029082P07AtanP0 * (q11EdgeS002G029082P07AtanDown ^ 2)) = N3.frac (10885793910427655237929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (10885793910427655237929 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (10885793910427655237929 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G029082P07AtanP0 * (q11EdgeS002G029082P07AtanDown ^ 2)) = q11EdgeS002G029082P07AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G029082P07AtanDown ^ 2) 0 q11EdgeS002G029082P07AtanP0 q11EdgeS002G029082P07AtanP1 q11EdgeS002G029082P07AtanP0_exact hBridge19
private theorem root158SharedFracBridge_e7824d46f127a310 : q11EdgeS002G029082P07AtanP2 = N3.frac (118500509060303821669437107427308109600209041) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS002G029082P07AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G029082P07AtanP2_exact : (q11EdgeS002G029082P07AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS002G029082P07AtanP2 := by
  have hBridge1 : q11EdgeS002G029082P07AtanP2 = N3.frac (118500509060303821669437107427308109600209041) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_e7824d46f127a310
  have hBridge2 : q11EdgeS002G029082P07AtanP1 = N3.frac (10885793910427655237929) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_3a0c06da896dbb7f
  have hBridge3 : q11EdgeS002G029082P07AtanDown = N3.frac (-104335008077) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-104335008077 : Int) * (-104335008077 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10885793910427655237929 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G029082P07AtanDown * q11EdgeS002G029082P07AtanDown) = N3.frac (10885793910427655237929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G029082P07AtanDown ^ 2) = (q11EdgeS002G029082P07AtanDown * q11EdgeS002G029082P07AtanDown) := pow_two q11EdgeS002G029082P07AtanDown
  have hBridge10 : (q11EdgeS002G029082P07AtanDown ^ 2) = N3.frac (10885793910427655237929) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (10885793910427655237929 : Int) * (10885793910427655237929 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (118500509060303821669437107427308109600209041 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G029082P07AtanP1 * (q11EdgeS002G029082P07AtanDown ^ 2)) = N3.frac (118500509060303821669437107427308109600209041) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (118500509060303821669437107427308109600209041 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (118500509060303821669437107427308109600209041 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G029082P07AtanP1 * (q11EdgeS002G029082P07AtanDown ^ 2)) = q11EdgeS002G029082P07AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G029082P07AtanDown ^ 2) 1 q11EdgeS002G029082P07AtanP1 q11EdgeS002G029082P07AtanP2 q11EdgeS002G029082P07AtanP1_exact hBridge19
private theorem root158SharedFracBridge_2c8495db1436c08f : q11EdgeS002G029082P07AtanP3 = N3.frac (1289972119911232528075776348225277499343895095927808916496991916089) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS002G029082P07AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G029082P07AtanP3_exact : (q11EdgeS002G029082P07AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS002G029082P07AtanP3 := by
  have hBridge1 : q11EdgeS002G029082P07AtanP3 = N3.frac (1289972119911232528075776348225277499343895095927808916496991916089) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_2c8495db1436c08f
  have hBridge2 : q11EdgeS002G029082P07AtanP2 = N3.frac (118500509060303821669437107427308109600209041) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_e7824d46f127a310
  have hBridge3 : q11EdgeS002G029082P07AtanDown = N3.frac (-104335008077) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-104335008077 : Int) * (-104335008077 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10885793910427655237929 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G029082P07AtanDown * q11EdgeS002G029082P07AtanDown) = N3.frac (10885793910427655237929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G029082P07AtanDown ^ 2) = (q11EdgeS002G029082P07AtanDown * q11EdgeS002G029082P07AtanDown) := pow_two q11EdgeS002G029082P07AtanDown
  have hBridge10 : (q11EdgeS002G029082P07AtanDown ^ 2) = N3.frac (10885793910427655237929) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (118500509060303821669437107427308109600209041 : Int) * (10885793910427655237929 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (1289972119911232528075776348225277499343895095927808916496991916089 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G029082P07AtanP2 * (q11EdgeS002G029082P07AtanDown ^ 2)) = N3.frac (1289972119911232528075776348225277499343895095927808916496991916089) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1289972119911232528075776348225277499343895095927808916496991916089 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (1289972119911232528075776348225277499343895095927808916496991916089 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G029082P07AtanP2 * (q11EdgeS002G029082P07AtanDown ^ 2)) = q11EdgeS002G029082P07AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G029082P07AtanDown ^ 2) 2 q11EdgeS002G029082P07AtanP2 q11EdgeS002G029082P07AtanP3 q11EdgeS002G029082P07AtanP2_exact hBridge19
private theorem root158SharedFracBridge_6dcfede73e6763c0 : q11EdgeS002G029082P07AtanP4 = N3.frac (14042370647551148128583604855186655417159474036803771701489276534673035989077830898139681) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS002G029082P07AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G029082P07AtanP4_exact : (q11EdgeS002G029082P07AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS002G029082P07AtanP4 := by
  have hBridge1 : q11EdgeS002G029082P07AtanP4 = N3.frac (14042370647551148128583604855186655417159474036803771701489276534673035989077830898139681) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_6dcfede73e6763c0
  have hBridge2 : q11EdgeS002G029082P07AtanP3 = N3.frac (1289972119911232528075776348225277499343895095927808916496991916089) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_2c8495db1436c08f
  have hBridge3 : q11EdgeS002G029082P07AtanDown = N3.frac (-104335008077) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-104335008077 : Int) * (-104335008077 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10885793910427655237929 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G029082P07AtanDown * q11EdgeS002G029082P07AtanDown) = N3.frac (10885793910427655237929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G029082P07AtanDown ^ 2) = (q11EdgeS002G029082P07AtanDown * q11EdgeS002G029082P07AtanDown) := pow_two q11EdgeS002G029082P07AtanDown
  have hBridge10 : (q11EdgeS002G029082P07AtanDown ^ 2) = N3.frac (10885793910427655237929) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1289972119911232528075776348225277499343895095927808916496991916089 : Int) * (10885793910427655237929 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (14042370647551148128583604855186655417159474036803771701489276534673035989077830898139681 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G029082P07AtanP3 * (q11EdgeS002G029082P07AtanDown ^ 2)) = N3.frac (14042370647551148128583604855186655417159474036803771701489276534673035989077830898139681) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (14042370647551148128583604855186655417159474036803771701489276534673035989077830898139681 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (14042370647551148128583604855186655417159474036803771701489276534673035989077830898139681 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G029082P07AtanP3 * (q11EdgeS002G029082P07AtanDown ^ 2)) = q11EdgeS002G029082P07AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G029082P07AtanDown ^ 2) 3 q11EdgeS002G029082P07AtanP3 q11EdgeS002G029082P07AtanP4 q11EdgeS002G029082P07AtanP3_exact hBridge19
private theorem root158SharedFracBridge_828a0070f7494b8c : q11EdgeS002G029082P07AtanP5 = N3.frac (152862352883080338072008994712563870073496480680772685471648119521134632731191951931108629377185863041531160649) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS002G029082P07AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G029082P07AtanP5_exact : (q11EdgeS002G029082P07AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS002G029082P07AtanP5 := by
  have hBridge1 : q11EdgeS002G029082P07AtanP5 = N3.frac (152862352883080338072008994712563870073496480680772685471648119521134632731191951931108629377185863041531160649) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_828a0070f7494b8c
  have hBridge2 : q11EdgeS002G029082P07AtanP4 = N3.frac (14042370647551148128583604855186655417159474036803771701489276534673035989077830898139681) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_6dcfede73e6763c0
  have hBridge3 : q11EdgeS002G029082P07AtanDown = N3.frac (-104335008077) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-104335008077 : Int) * (-104335008077 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10885793910427655237929 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G029082P07AtanDown * q11EdgeS002G029082P07AtanDown) = N3.frac (10885793910427655237929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G029082P07AtanDown ^ 2) = (q11EdgeS002G029082P07AtanDown * q11EdgeS002G029082P07AtanDown) := pow_two q11EdgeS002G029082P07AtanDown
  have hBridge10 : (q11EdgeS002G029082P07AtanDown ^ 2) = N3.frac (10885793910427655237929) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (14042370647551148128583604855186655417159474036803771701489276534673035989077830898139681 : Int) * (10885793910427655237929 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (152862352883080338072008994712563870073496480680772685471648119521134632731191951931108629377185863041531160649 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G029082P07AtanP4 * (q11EdgeS002G029082P07AtanDown ^ 2)) = N3.frac (152862352883080338072008994712563870073496480680772685471648119521134632731191951931108629377185863041531160649) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (152862352883080338072008994712563870073496480680772685471648119521134632731191951931108629377185863041531160649 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (152862352883080338072008994712563870073496480680772685471648119521134632731191951931108629377185863041531160649 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G029082P07AtanP4 * (q11EdgeS002G029082P07AtanDown ^ 2)) = q11EdgeS002G029082P07AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G029082P07AtanDown ^ 2) 4 q11EdgeS002G029082P07AtanP4 q11EdgeS002G029082P07AtanP5 q11EdgeS002G029082P07AtanP4_exact hBridge19
private theorem root158SharedFracBridge_c4806c7ff2c5741a : q11EdgeS002G029082P07AtanP6 = N3.frac (1664028070148279272117617137203856741100928846623078133764092571847061459412872278277374982525485152748639485011597063705815617055921) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS002G029082P07AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G029082P07AtanP6_exact : (q11EdgeS002G029082P07AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS002G029082P07AtanP6 := by
  have hBridge1 : q11EdgeS002G029082P07AtanP6 = N3.frac (1664028070148279272117617137203856741100928846623078133764092571847061459412872278277374982525485152748639485011597063705815617055921) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_c4806c7ff2c5741a
  have hBridge2 : q11EdgeS002G029082P07AtanP5 = N3.frac (152862352883080338072008994712563870073496480680772685471648119521134632731191951931108629377185863041531160649) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_828a0070f7494b8c
  have hBridge3 : q11EdgeS002G029082P07AtanDown = N3.frac (-104335008077) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-104335008077 : Int) * (-104335008077 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10885793910427655237929 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G029082P07AtanDown * q11EdgeS002G029082P07AtanDown) = N3.frac (10885793910427655237929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G029082P07AtanDown ^ 2) = (q11EdgeS002G029082P07AtanDown * q11EdgeS002G029082P07AtanDown) := pow_two q11EdgeS002G029082P07AtanDown
  have hBridge10 : (q11EdgeS002G029082P07AtanDown ^ 2) = N3.frac (10885793910427655237929) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (152862352883080338072008994712563870073496480680772685471648119521134632731191951931108629377185863041531160649 : Int) * (10885793910427655237929 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (1664028070148279272117617137203856741100928846623078133764092571847061459412872278277374982525485152748639485011597063705815617055921 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G029082P07AtanP5 * (q11EdgeS002G029082P07AtanDown ^ 2)) = N3.frac (1664028070148279272117617137203856741100928846623078133764092571847061459412872278277374982525485152748639485011597063705815617055921) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1664028070148279272117617137203856741100928846623078133764092571847061459412872278277374982525485152748639485011597063705815617055921 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (1664028070148279272117617137203856741100928846623078133764092571847061459412872278277374982525485152748639485011597063705815617055921 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G029082P07AtanP5 * (q11EdgeS002G029082P07AtanDown ^ 2)) = q11EdgeS002G029082P07AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G029082P07AtanDown ^ 2) 5 q11EdgeS002G029082P07AtanP5 q11EdgeS002G029082P07AtanP6 q11EdgeS002G029082P07AtanP5_exact hBridge19
def q11EdgeS002G029082P07AtanSeries : QI := ⟨((-14627701353277774235644823352895666340978174435202266140960849238493809738286634359925401490681468279115668283012282773747374304969675757993928059157067350887333 : Rat) / (45045 * 2 ^ 520)), ((-14627701353135951910667614304030805073936355443948591805602549188425121123753978554649241605285904444281767578376404685580633782167793022740669720707930489664603 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS002G029082P07AtanShifted : QI := ⟨((2217201137544304037482715798187241036081305457786867419622654545227506333292503065928730019435733434539991367908095936125935471049581355509395907777636588723406480951704065899 : Rat) / (4295825958251953125 * 2 ^ 520)), ((2217201137557829268394584261652497210326489279727126942330612934811441480263140331305314327878012415911085251770541129282720752721917170033430455430699799920617498284198160533 : Rat) / (4295825958251953125 * 2 ^ 520))⟩
def q11EdgeS002G029082P07AtanPositive : QI := ⟨((20944171840902667661578384366212901246602943534204799615557169391861175673921561321303291619821874935575591574227311965127508462737814925373673316547915144222867421447947851627 : Rat) / (4295825958251953125 * 2 ^ 520)), ((20944171840916192892563977769644498276115499421091858740170927101927115747613336016517821101693678199609043908744167334663724589753413711597012959861533059185122030543073667221 : Rat) / (4295825958251953125 * 2 ^ 520))⟩
def q11EdgeS002G029082P07AtanValue : QI := ⟨((780887732283 : Rat) / 549755813888), ((195221933071 : Rat) / 137438953472)⟩
private theorem root158SharedFracBridge_ce272ab651c9482f : q11EdgeS002G029082P07AtanSeries.lo = N3.frac (-14627701353277774235644823352895666340978174435202266140960849238493809738286634359925401490681468279115668283012282773747374304969675757993928059157067350887333) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G029082P07AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_2316111527bb82db : q11EdgeS002G029082P07AtanSeries.hi = N3.frac (-14627701353135951910667614304030805073936355443948591805602549188425121123753978554649241605285904444281767578376404685580633782167793022740669720707930489664603) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G029082P07AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G029082P07AtanSeries_exact : atser q11EdgeS002G029082P07AtanRatio = q11EdgeS002G029082P07AtanSeries := by
  refine q11Atser082_exact q11EdgeS002G029082P07AtanRatio q11EdgeS002G029082P07AtanDown q11EdgeS002G029082P07AtanUp q11EdgeS002G029082P07AtanH0 q11EdgeS002G029082P07AtanP6 q11EdgeS002G029082P07AtanSeries
    q11EdgeS002G029082P07AtanDown_exact q11EdgeS002G029082P07AtanUp_exact q11EdgeS002G029082P07AtanH0_exact q11EdgeS002G029082P07AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G029082P07AtanDown = N3.frac (-104335008077) (1099511627776) := rfl
  have hBridge5 : q11EdgeS002G029082P07AtanUp = N3.frac (-26083752019) (274877906944) := rfl
  have hBridge6 : q11EdgeS002G029082P07AtanH0 = N3.frac (8920784034382826882474660988085628897072008440928451603595202381968183525595451741582346662559376736989950075214957257092653) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_4c3711e1ef8c4f29
  have hBridge7 : q11EdgeS002G029082P07AtanP6 = N3.frac (1664028070148279272117617137203856741100928846623078133764092571847061459412872278277374982525485152748639485011597063705815617055921) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_c4806c7ff2c5741a
  have hInt8 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-104335008077 : Int) * 1 < (0 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 104335008076 rfl
  have hBridge11 : q11EdgeS002G029082P07AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (-104335008077 : Int) * (8920784034382826882474660988085628897072008440928451603595202381968183525595451741582346662559376736989950075214957257092653 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (-930750074280504888493086483939750891743632602334882175440209042761100067300019793692457855798746565345932345765379322929971716292358281 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS002G029082P07AtanDown * q11EdgeS002G029082P07AtanH0) = N3.frac (-930750074280504888493086483939750891743632602334882175440209042761100067300019793692457855798746565345932345765379322929971716292358281) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS002G029082P07AtanDown) = N3.frac (104335008077) (1099511627776) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-104335008077) (1099511627776))
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (104335008077 : Int) * (1664028070148279272117617137203856741100928846623078133764092571847061459412872278277374982525485152748639485011597063705815617055921 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (173616382139275440444043264904158010278316309084621151260878684896238860176557436831839310448154227270372879419446100080415755957402256495673917 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS002G029082P07AtanDown) * q11EdgeS002G029082P07AtanP6) = N3.frac (173616382139275440444043264904158010278316309084621151260878684896238860176557436831839310448154227270372879419446100080415755957402256495673917) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (173616382139275440444043264904158010278316309084621151260878684896238860176557436831839310448154227270372879419446100080415755957402256495673917 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (173616382139275440444043264904158010278316309084621151260878684896238860176557436831839310448154227270372879419446100080415755957402256495673917 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS002G029082P07AtanDown) * q11EdgeS002G029082P07AtanP6) / (13 : Rat)) = N3.frac (173616382139275440444043264904158010278316309084621151260878684896238860176557436831839310448154227270372879419446100080415755957402256495673917) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt33 : ((-930750074280504888493086483939750891743632602334882175440209042761100067300019793692457855798746565345932345765379322929971716292358281 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (173616382139275440444043264904158010278316309084621151260878684896238860176557436831839310448154227270372879419446100080415755957402256495673917 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (-14627701353277774235644823352895666340978174435202266140960849238493809738286634359925401490681468279115668283012282773747374304969675757993928059157067350887333 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS002G029082P07AtanDown * q11EdgeS002G029082P07AtanH0) - (((-q11EdgeS002G029082P07AtanDown) * q11EdgeS002G029082P07AtanP6) / (13 : Rat))) = N3.frac (-14627701353277774235644823352895666340978174435202266140960849238493809738286634359925401490681468279115668283012282773747374304969675757993928059157067350887333) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt36 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt38 : ((-930750074280504888493086483939750891743632602334882175440209042761100067300019793692457855798746565345932345765379322929971716292358281 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (173616382139275440444043264904158010278316309084621151260878684896238860176557436831839310448154227270372879419446100080415755957402256495673917 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (-14627701353276571074116598174093389121152388620191037408938892813915571849000303424624377947644223632694262574217299089692997543496118476805143261519552330642523 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS002G029082P07AtanDown * q11EdgeS002G029082P07AtanH0) + (((-q11EdgeS002G029082P07AtanDown) * q11EdgeS002G029082P07AtanP6) / (13 : Rat))) = N3.frac (-14627701353276571074116598174093389121152388620191037408938892813915571849000303424624377947644223632694262574217299089692997543496118476805143261519552330642523) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-26083752019 : Int) * 1099511627776 - (-104335008077 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge44 : (q11EdgeS002G029082P07AtanUp - q11EdgeS002G029082P07AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt48 : ((-14627701353276571074116598174093389121152388620191037408938892813915571849000303424624377947644223632694262574217299089692997543496118476805143261519552330642523 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (-14627701353135951910667614304030805073936355443948591805602549188425121123753978554649241605285904444281767578376404685580633782167793022740669720707930489664603 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS002G029082P07AtanDown * q11EdgeS002G029082P07AtanH0) + (((-q11EdgeS002G029082P07AtanDown) * q11EdgeS002G029082P07AtanP6) / (13 : Rat))) + (q11EdgeS002G029082P07AtanUp - q11EdgeS002G029082P07AtanDown)) = N3.frac (-14627701353135951910667614304030805073936355443948591805602549188425121123753978554649241605285904444281767578376404685580633782167793022740669720707930489664603) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS002G029082P07AtanSeries.lo = N3.frac (-14627701353277774235644823352895666340978174435202266140960849238493809738286634359925401490681468279115668283012282773747374304969675757993928059157067350887333) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ce272ab651c9482f
  have hBridge53 : q11EdgeS002G029082P07AtanSeries.hi = N3.frac (-14627701353135951910667614304030805073936355443948591805602549188425121123753978554649241605285904444281767578376404685580633782167793022740669720707930489664603) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2316111527bb82db
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt56 : (-14627701353277774235644823352895666340978174435202266140960849238493809738286634359925401490681468279115668283012282773747374304969675757993928059157067350887333 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (-14627701353277774235644823352895666340978174435202266140960849238493809738286634359925401490681468279115668283012282773747374304969675757993928059157067350887333 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS002G029082P07AtanDown * q11EdgeS002G029082P07AtanH0) - (((-q11EdgeS002G029082P07AtanDown) * q11EdgeS002G029082P07AtanP6) / (13 : Rat))) = q11EdgeS002G029082P07AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt60 : (-14627701353135951910667614304030805073936355443948591805602549188425121123753978554649241605285904444281767578376404685580633782167793022740669720707930489664603 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (-14627701353135951910667614304030805073936355443948591805602549188425121123753978554649241605285904444281767578376404685580633782167793022740669720707930489664603 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS002G029082P07AtanDown * q11EdgeS002G029082P07AtanH0) + (((-q11EdgeS002G029082P07AtanDown) * q11EdgeS002G029082P07AtanP6) / (13 : Rat))) + (q11EdgeS002G029082P07AtanUp - q11EdgeS002G029082P07AtanDown)) = q11EdgeS002G029082P07AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_0f881f4c84941b82 : q11EdgeS002G029082P07AtanShifted.lo = N3.frac (2217201137544304037482715798187241036081305457786867419622654545227506333292503065928730019435733434539991367908095936125935471049581355509395907777636588723406480951704065899) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G029082P07AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_cffa172c176acf1f : q11EdgeS002G029082P07AtanShifted.hi = N3.frac (2217201137557829268394584261652497210326489279727126942330612934811441480263140331305314327878012415911085251770541129282720752721917170033430455430699799920617498284198160533) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G029082P07AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G029082P07AtanShifted_exact : atanS q11EdgeS002G029082P07AtanReduced = q11EdgeS002G029082P07AtanShifted := by
  refine q11AtanS082_exact q11EdgeS002G029082P07AtanReduced q11EdgeS002G029082P07AtanRatio q11EdgeS002G029082P07AtanIndex q11EdgeS002G029082P07AtanSeries q11EdgeS002G029082P07AtanShifted
    q11EdgeS002G029082P07AtanIndex_exact q11EdgeS002G029082P07AtanRatio_exact q11EdgeS002G029082P07AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS002G029082P07AtanSeries.lo = N3.frac (-14627701353277774235644823352895666340978174435202266140960849238493809738286634359925401490681468279115668283012282773747374304969675757993928059157067350887333) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ce272ab651c9482f
  have hBridge9 : q11EdgeS002G029082P07AtanSeries.hi = N3.frac (-14627701353135951910667614304030805073936355443948591805602549188425121123753978554649241605285904444281767578376404685580633782167793022740669720707930489664603) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2316111527bb82db
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt12 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((244978663126864154172 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (-14627701353277774235644823352895666340978174435202266140960849238493809738286634359925401490681468279115668283012282773747374304969675757993928059157067350887333 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (2217201137544304037482715798187241036081305457786867419622654545227506333292503065928730019435733434539991367908095936125935471049581355509395907777636588723406480951704065899 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS002G029082P07AtanSeries.lo) = N3.frac (2217201137544304037482715798187241036081305457786867419622654545227506333292503065928730019435733434539991367908095936125935471049581355509395907777636588723406480951704065899) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt17 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((244978663126864154174 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (-14627701353135951910667614304030805073936355443948591805602549188425121123753978554649241605285904444281767578376404685580633782167793022740669720707930489664603 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (2217201137557829268394584261652497210326489279727126942330612934811441480263140331305314327878012415911085251770541129282720752721917170033430455430699799920617498284198160533 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS002G029082P07AtanSeries.hi) = N3.frac (2217201137557829268394584261652497210326489279727126942330612934811441480263140331305314327878012415911085251770541129282720752721917170033430455430699799920617498284198160533) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS002G029082P07AtanShifted.lo = N3.frac (2217201137544304037482715798187241036081305457786867419622654545227506333292503065928730019435733434539991367908095936125935471049581355509395907777636588723406480951704065899) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0f881f4c84941b82
  have hBridge21 : q11EdgeS002G029082P07AtanShifted.hi = N3.frac (2217201137557829268394584261652497210326489279727126942330612934811441480263140331305314327878012415911085251770541129282720752721917170033430455430699799920617498284198160533) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_cffa172c176acf1f
  have hInt22 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (2217201137544304037482715798187241036081305457786867419622654545227506333292503065928730019435733434539991367908095936125935471049581355509395907777636588723406480951704065899 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (2217201137544304037482715798187241036081305457786867419622654545227506333292503065928730019435733434539991367908095936125935471049581355509395907777636588723406480951704065899 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS002G029082P07AtanSeries.lo) = q11EdgeS002G029082P07AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt27 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt28 : (2217201137557829268394584261652497210326489279727126942330612934811441480263140331305314327878012415911085251770541129282720752721917170033430455430699799920617498284198160533 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (2217201137557829268394584261652497210326489279727126942330612934811441480263140331305314327878012415911085251770541129282720752721917170033430455430699799920617498284198160533 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS002G029082P07AtanSeries.hi) = q11EdgeS002G029082P07AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS002G029082P07AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_b8ac522452a36dcb : q11EdgeS002G029082P07AtanPositive.lo = N3.frac (20944171840902667661578384366212901246602943534204799615557169391861175673921561321303291619821874935575591574227311965127508462737814925373673316547915144222867421447947851627) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G029082P07AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_0c142a777e88caa8 : q11EdgeS002G029082P07AtanPositive.hi = N3.frac (20944171840916192892563977769644498276115499421091858740170927101927115747613336016517821101693678199609043908744167334663724589753413711597012959861533059185122030543073667221) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G029082P07AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G029082P07AtanPositive_exact : atanP q11EdgeS002G029082P07AtanMagnitude = q11EdgeS002G029082P07AtanPositive := by
  refine q11AtanP082_exact q11EdgeS002G029082P07AtanMagnitude q11EdgeS002G029082P07AtanReduced q11EdgeS002G029082P07AtanShifted q11EdgeS002G029082P07AtanPositive
    q11EdgeS002G029082P07AtanReduced_exact q11EdgeS002G029082P07AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G029082P07AtanMagnitude = N3.frac (3106354589861305067) (470654665234375000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (470654665234375000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 470654665234374999 rfl
  have hInt7 : (1 : Int) * 470654665234375000 < (3106354589861305067 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2635699924626930066 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS002G029082P07AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS002G029082P07AtanShifted.lo = N3.frac (2217201137544304037482715798187241036081305457786867419622654545227506333292503065928730019435733434539991367908095936125935471049581355509395907777636588723406480951704065899) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0f881f4c84941b82
  have hBridge24 : q11EdgeS002G029082P07AtanShifted.hi = N3.frac (2217201137557829268394584261652497210326489279727126942330612934811441480263140331305314327878012415911085251770541129282720752721917170033430455430699799920617498284198160533) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_cffa172c176acf1f
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt32 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt33 : ((157079632679489661923 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) - (2217201137557829268394584261652497210326489279727126942330612934811441480263140331305314327878012415911085251770541129282720752721917170033430455430699799920617498284198160533 : Int) * 100000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (20944171840902667661578384366212901246602943534204799615557169391861175673921561321303291619821874935575591574227311965127508462737814925373673316547915144222867421447947851627 : Int) * 100000000000000000000 * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G029082P07AtanShifted.hi) = N3.frac (20944171840902667661578384366212901246602943534204799615557169391861175673921561321303291619821874935575591574227311965127508462737814925373673316547915144222867421447947851627) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt42 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt43 : ((314159265358979323847 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) - (2217201137544304037482715798187241036081305457786867419622654545227506333292503065928730019435733434539991367908095936125935471049581355509395907777636588723406480951704065899 : Int) * 200000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (20944171840916192892563977769644498276115499421091858740170927101927115747613336016517821101693678199609043908744167334663724589753413711597012959861533059185122030543073667221 : Int) * 200000000000000000000 * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G029082P07AtanShifted.lo) = N3.frac (20944171840916192892563977769644498276115499421091858740170927101927115747613336016517821101693678199609043908744167334663724589753413711597012959861533059185122030543073667221) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS002G029082P07AtanPositive.lo = N3.frac (20944171840902667661578384366212901246602943534204799615557169391861175673921561321303291619821874935575591574227311965127508462737814925373673316547915144222867421447947851627) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b8ac522452a36dcb
  have hBridge46 : q11EdgeS002G029082P07AtanPositive.hi = N3.frac (20944171840916192892563977769644498276115499421091858740170927101927115747613336016517821101693678199609043908744167334663724589753413711597012959861533059185122030543073667221) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0c142a777e88caa8
  have hInt47 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt48 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt49 : (20944171840902667661578384366212901246602943534204799615557169391861175673921561321303291619821874935575591574227311965127508462737814925373673316547915144222867421447947851627 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (20944171840902667661578384366212901246602943534204799615557169391861175673921561321303291619821874935575591574227311965127508462737814925373673316547915144222867421447947851627 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G029082P07AtanShifted.hi) = q11EdgeS002G029082P07AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt52 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt53 : (20944171840916192892563977769644498276115499421091858740170927101927115747613336016517821101693678199609043908744167334663724589753413711597012959861533059185122030543073667221 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (20944171840916192892563977769644498276115499421091858740170927101927115747613336016517821101693678199609043908744167334663724589753413711597012959861533059185122030543073667221 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G029082P07AtanShifted.lo) = q11EdgeS002G029082P07AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS002G029082P07AtanValue_exact : atanI q11EdgeS002G029082P07AtanArgument = q11EdgeS002G029082P07AtanValue := by
  refine q11AtanI082_exact q11EdgeS002G029082P07AtanArgument q11EdgeS002G029082P07AtanMagnitude q11EdgeS002G029082P07AtanPositive q11EdgeS002G029082P07AtanValue
    q11EdgeS002G029082P07AtanMagnitude_exact q11EdgeS002G029082P07AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G029082P07AtanArgument = N3.frac (3106354589861305067) (470654665234375000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (470654665234375000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 470654665234374999 rfl
  have hInt7 : (0 : Int) * 470654665234375000 ≤ (3106354589861305067 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3106354589861305067 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS002G029082P07AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G029082P07AtanPositive.lo = N3.frac (20944171840902667661578384366212901246602943534204799615557169391861175673921561321303291619821874935575591574227311965127508462737814925373673316547915144222867421447947851627) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b8ac522452a36dcb
  have hBridge10 : q11EdgeS002G029082P07AtanPositive.hi = N3.frac (20944171840916192892563977769644498276115499421091858740170927101927115747613336016517821101693678199609043908744167334663724589753413711597012959861533059185122030543073667221) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0c142a777e88caa8
  have hInt11 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt12 : (1561775464566 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) ≤ (20944171840902667661578384366212901246602943534204799615557169391861175673921561321303291619821874935575591574227311965127508462737814925373673316547915144222867421447947851627 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 4664690101649913059202677957223492576460864452123007814634605904044478653029796295681471246292148743897035416722930333291707325542546068973337109190860406472957197164899991552 rfl
  have hInt13 : (20944171840902667661578384366212901246602943534204799615557169391861175673921561321303291619821874935575591574227311965127508462737814925373673316547915144222867421447947851627 : Int) * 1099511627776 < ((1561775464566 : Int)+1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 10080297891618257994271735032136427804698999644277977529592880063544556032875060236790218884589886531989133651929664006569311806568394684035381243335483785527042802835100008447 rfl
  have hBridge14 : (rdn q11EdgeS002G029082P07AtanPositive.lo) = N3.frac (1561775464566) 1099511627776 := root129_rdn_cert (1561775464566 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt16 : ((1561775464568 : Int)-1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) < (20944171840916192892563977769644498276115499421091858740170927101927115747613336016517821101693678199609043908744167334663724589753413711597012959861533059185122030543073667221 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 4790850845397937818091379158500207216662711929348389549079150656968032804698527902018071309261205109545784215601331992094078577185620018631886904528227059613317128443444330495 rfl
  have hInt17 : (20944171840916192892563977769644498276115499421091858740170927101927115747613336016517821101693678199609043908744167334663724589753413711597012959861533059185122030543073667221 : Int) * 1099511627776 ≤ (1561775464568 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 9954137147870233235383033830859713164497152167052595795148335310621001881206328630453618821620830166340384853051262347766940554925320734376831447998117132386682871556555669504 rfl
  have hBridge18 : (rup q11EdgeS002G029082P07AtanPositive.hi) = N3.frac (1561775464568) 1099511627776 := root129_rup_cert (1561775464568 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS002G029082P07AtanValue.lo = N3.frac (780887732283) (549755813888) := rfl
  have hBridge20 : q11EdgeS002G029082P07AtanValue.hi = N3.frac (195221933071) (137438953472) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1561775464566 : Int) * 549755813888 = (780887732283 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS002G029082P07AtanPositive.lo) = q11EdgeS002G029082P07AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1561775464568 : Int) * 137438953472 = (195221933071 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS002G029082P07AtanPositive.hi) = q11EdgeS002G029082P07AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS002G029082P07 : EV := ⟨⟨((-374804783969 : Rat) / 549755813888), ((-749609567935 : Rat) / 1099511627776)⟩, ⟨((134779354259 : Rat) / 549755813888), ((539117417039 : Rat) / 2199023255552)⟩, ⟨((780887732283 : Rat) / 549755813888), ((195221933071 : Rat) / 137438953472)⟩⟩
theorem q11EdgeS002G029082P07AtU_exact : edge q11EdgeS002G029082P07U q11EdgeS002G029082Y = q11EdgeS002G029082P07 := by
  refine q11Edge082_exact q11EdgeS002G029082P07U q11EdgeS002G029082Y q11EdgeS002G029082P07LogArgument q11EdgeS002G029082P07AtanArgument q11EdgeS002G029082P07LogValue q11EdgeS002G029082P07AtanValue q11EdgeS002G029082P07
    q11EdgeS002G029082P07LogArgument_exact q11EdgeS002G029082P07AtanArgument_exact q11EdgeS002G029082P07LogValue_exact q11EdgeS002G029082P07AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G029082P07U = N3.frac (3106354589861305067) (2458708146870055625) := rfl
  have hBridge5 : q11EdgeS002G029082Y = N3.frac (753047464375000) (3933933034992089) := rfl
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
  have hInt17 : 0 < (2458708146870055625 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2458708146870055624 rfl
  have hInt18 : (0 : Int) * 2458708146870055625 ≤ (3106354589861305067 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3106354589861305067 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS002G029082P07U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (3933933034992089 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3933933034992088 rfl
  have hInt22 : (0 : Int) * 3933933034992089 ≤ (753047464375000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 753047464375000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS002G029082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS002G029082P07LogValue.lo = N3.frac (134779354259) (274877906944) := rfl
  have hBridge25 : q11EdgeS002G029082P07LogValue.hi = N3.frac (539117417039) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (134779354259 : Int) * (549755813888 : Int) = (134779354259 : Int) * 2 * 274877906944 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G029082P07LogValue.lo) = N3.frac (134779354259) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (539117417039 : Int) * (2199023255552 : Int) = (539117417039 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G029082P07LogValue.hi) = N3.frac (539117417039) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS002G029082P07AtanValue.lo = N3.frac (780887732283) (549755813888) := rfl
  have hBridge37 : q11EdgeS002G029082P07AtanValue.hi = N3.frac (195221933071) (137438953472) := rfl
  have hInt38 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((134779354259 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-414976459629 : Int) * 549755813888 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G029082P07LogValue.lo) - (1 : Rat)) = N3.frac (-414976459629) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (2458708146870055625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (1351689098395603669897707520000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3106354589861305067 : Int) * (-414976459629 : Int) * (1351689098395603669897707520000 : Int) = (-1289064030052938714845178640143 : Int) * 2458708146870055625 * 549755813888 := rfl
  have hBridge47 : (q11EdgeS002G029082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G029082P07LogValue.lo) - (1 : Rat))) = N3.frac (-1289064030052938714845178640143) (1351689098395603669897707520000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (3933933034992089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (270337819679120733979541504 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (753047464375000 : Int) * (780887732283 : Int) * (270337819679120733979541504 : Int) = (73505690844657122489765625 : Int) * 3933933034992089 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS002G029082Y * q11EdgeS002G029082P07AtanValue.lo) = N3.frac (73505690844657122489765625) (270337819679120733979541504) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (1351689098395603669897707520000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (270337819679120733979541504 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (1351689098395603669897707520000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-1289064030052938714845178640143 : Int) * 270337819679120733979541504 + (73505690844657122489765625 : Int) * 1351689098395603669897707520000) * (1351689098395603669897707520000 : Int) = (-921535575829653102396350515143 : Int) * 1351689098395603669897707520000 * 270337819679120733979541504 := rfl
  have hBridge57 : ((q11EdgeS002G029082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G029082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS002G029082Y * q11EdgeS002G029082P07AtanValue.lo)) = N3.frac (-921535575829653102396350515143) (1351689098395603669897707520000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((539117417039 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1659905838513 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G029082P07LogValue.hi) - (1 : Rat)) = N3.frac (-1659905838513) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (2458708146870055625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (5406756393582414679590830080000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (3106354589861305067 : Int) * (-1659905838513 : Int) * (5406756393582414679590830080000 : Int) = (-5156256120202435795611130645371 : Int) * 2458708146870055625 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS002G029082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G029082P07LogValue.hi) - (1 : Rat))) = N3.frac (-5156256120202435795611130645371) (5406756393582414679590830080000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (3933933034992089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (67584454919780183494885376 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (753047464375000 : Int) * (195221933071 : Int) * (67584454919780183494885376 : Int) = (18376422711187813355703125 : Int) * 3933933034992089 * 137438953472 := rfl
  have hBridge72 : (q11EdgeS002G029082Y * q11EdgeS002G029082P07AtanValue.hi) = N3.frac (18376422711187813355703125) (67584454919780183494885376) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (5406756393582414679590830080000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (67584454919780183494885376 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (5406756393582414679590830080000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-5156256120202435795611130645371 : Int) * 67584454919780183494885376 + (18376422711187813355703125 : Int) * 5406756393582414679590830080000) * (5406756393582414679590830080000 : Int) = (-3686142303307410727154880645371 : Int) * 5406756393582414679590830080000 * 67584454919780183494885376 := rfl
  have hBridge77 : ((q11EdgeS002G029082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G029082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS002G029082Y * q11EdgeS002G029082P07AtanValue.hi)) = N3.frac (-3686142303307410727154880645371) (5406756393582414679590830080000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (1351689098395603669897707520000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-749609567938 : Int) * 1351689098395603669897707520000 ≤ (-921535575829653102396350515143 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 877871685487949497157426348032 rfl
  have hInt80 : (-921535575829653102396350515143 : Int) * 1099511627776 < ((-749609567938 : Int)+1) * 1351689098395603669897707520000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 473817412907654172740281171967 rfl
  have hBridge81 : (rdn ((q11EdgeS002G029082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G029082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS002G029082Y * q11EdgeS002G029082P07AtanValue.lo))) = N3.frac (-749609567938) 1099511627776 := root129_rdn_cert (-749609567938 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (5406756393582414679590830080000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-749609567935 : Int)-1) * 5406756393582414679590830080000 < (-3686142303307410727154880645371 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5014354037799389881526705455103 rfl
  have hInt84 : (-3686142303307410727154880645371 : Int) * 1099511627776 ≤ (-749609567935 : Int) * 5406756393582414679590830080000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 392402355783024798064124624896 rfl
  have hBridge85 : (rup ((q11EdgeS002G029082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G029082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS002G029082Y * q11EdgeS002G029082P07AtanValue.hi))) = N3.frac (-749609567935) 1099511627776 := root129_rup_cert (-749609567935 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS002G029082P07.g.lo = N3.frac (-374804783969) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-749609567938 : Int) * 549755813888 = (-374804783969 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS002G029082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G029082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS002G029082Y * q11EdgeS002G029082P07AtanValue.lo))) = q11EdgeS002G029082P07.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS002G029082P07.g.hi = N3.frac (-749609567935) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-749609567935 : Int) * 1099511627776 = (-749609567935 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS002G029082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G029082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS002G029082Y * q11EdgeS002G029082P07AtanValue.hi))) = q11EdgeS002G029082P07.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS002G029082P07.l.lo = N3.frac (134779354259) (549755813888) := rfl
  have hInt97 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (134779354259 : Int) * 549755813888 = (134779354259 : Int) * 549755813888 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G029082P07LogValue.lo) = q11EdgeS002G029082P07.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS002G029082P07.l.hi = N3.frac (539117417039) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (539117417039 : Int) * 2199023255552 = (539117417039 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G029082P07LogValue.hi) = q11EdgeS002G029082P07.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS002G029082P07.a.lo = N3.frac (780887732283) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (780887732283 : Int) * 549755813888 = (780887732283 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS002G029082P07AtanValue.lo = q11EdgeS002G029082P07.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS002G029082P07.a.hi = N3.frac (195221933071) (137438953472) := rfl
  have hInt112 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (195221933071 : Int) * 137438953472 = (195221933071 : Int) * 137438953472 := rfl
  have hBridge115 : q11EdgeS002G029082P07AtanValue.hi = q11EdgeS002G029082P07.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS002G029082P07_exact : edge (q11EdgeS002G029082X - pinnedEdge 7) q11EdgeS002G029082Y = q11EdgeS002G029082P07 := by
  rw [q11EdgeS002G029082P07U_exact]
  exact q11EdgeS002G029082P07AtU_exact

end Li2Lean.P0.Q11Data
end
