/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S000G015.Coordinates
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
def q11EdgeS000G015082E0U : Rat := ((12031893849000220793329 : Rat) / 5000706731023829605000)
def q11EdgeS000G015082E0LogArgument : Rat := ((144785000434419672082696690715391694130902241 : Rat) / 25007067809707036093241710360074456025000000)
def q11EdgeS000G015082E0AtanArgument : Rat := ((12031893849000220793329 : Rat) / 136128030950000000000)
theorem q11EdgeS000G015082E0U_exact : q11EdgeS000G015082X = q11EdgeS000G015082E0U := by
  have hBridge1 : q11EdgeS000G015082X = N3.frac (12031893849000220793329) (5000706731023829605000) := rfl
  have hBridge2 : q11EdgeS000G015082E0U = N3.frac (12031893849000220793329) (5000706731023829605000) := rfl
  have hInt3 : (5000706731023829605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5000706731023829605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (12031893849000220793329 : Int) * 5000706731023829605000 = (12031893849000220793329 : Int) * 5000706731023829605000 := rfl
  have hBridge6 : q11EdgeS000G015082X = q11EdgeS000G015082E0U := by simpa only [hBridge1, hBridge2] using N3.eq hInt3 hInt4 hInt5
  exact hBridge6
theorem q11EdgeS000G015082E0LogArgument_exact : q11EdgeS000G015082E0U ^ 2 + q11EdgeS000G015082Y ^ 2 = q11EdgeS000G015082E0LogArgument := by
  have hBridge1 : q11EdgeS000G015082E0U = N3.frac (12031893849000220793329) (5000706731023829605000) := rfl
  have hInt2 : (5000706731023829605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5000706731023829605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (25007067809707036093241710360074456025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (12031893849000220793329 : Int) * (12031893849000220793329 : Int) * (25007067809707036093241710360074456025000000 : Int) = (144766469593609347924794190715391694130902241 : Int) * 5000706731023829605000 * 5000706731023829605000 := rfl
  have hBridge6 : (q11EdgeS000G015082E0U * q11EdgeS000G015082E0U) = N3.frac (144766469593609347924794190715391694130902241) (25007067809707036093241710360074456025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G015082E0U ^ 2) = (q11EdgeS000G015082E0U * q11EdgeS000G015082E0U) := pow_two q11EdgeS000G015082E0U
  have hBridge8 : (q11EdgeS000G015082E0U ^ 2) = N3.frac (144766469593609347924794190715391694130902241) (25007067809707036093241710360074456025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G015082Y = N3.frac (27225606190000000) (1000141346204765921) := rfl
  have hInt10 : (1000141346204765921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1000141346204765921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1000282712388281443729668414402978241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (27225606190000000 : Int) * (27225606190000000 : Int) * (1000282712388281443729668414402978241 : Int) = (741233632412966316100000000000000 : Int) * 1000141346204765921 * 1000141346204765921 := rfl
  have hBridge14 : (q11EdgeS000G015082Y * q11EdgeS000G015082Y) = N3.frac (741233632412966316100000000000000) (1000282712388281443729668414402978241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS000G015082Y ^ 2) = (q11EdgeS000G015082Y * q11EdgeS000G015082Y) := pow_two q11EdgeS000G015082Y
  have hBridge16 : (q11EdgeS000G015082Y ^ 2) = N3.frac (741233632412966316100000000000000) (1000282712388281443729668414402978241) := hBridge15.trans hBridge14
  have hInt17 : (25007067809707036093241710360074456025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1000282712388281443729668414402978241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (25007067809707036093241710360074456025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((144766469593609347924794190715391694130902241 : Int) * 1000282712388281443729668414402978241 + (741233632412966316100000000000000 : Int) * 25007067809707036093241710360074456025000000) * (25007067809707036093241710360074456025000000 : Int) = (144785000434419672082696690715391694130902241 : Int) * 25007067809707036093241710360074456025000000 * 1000282712388281443729668414402978241 := rfl
  have hBridge21 : ((q11EdgeS000G015082E0U ^ 2) + (q11EdgeS000G015082Y ^ 2)) = N3.frac (144785000434419672082696690715391694130902241) (25007067809707036093241710360074456025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS000G015082E0LogArgument = N3.frac (144785000434419672082696690715391694130902241) (25007067809707036093241710360074456025000000) := rfl
  have hInt23 : (25007067809707036093241710360074456025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (25007067809707036093241710360074456025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (144785000434419672082696690715391694130902241 : Int) * 25007067809707036093241710360074456025000000 = (144785000434419672082696690715391694130902241 : Int) * 25007067809707036093241710360074456025000000 := rfl
  have hBridge26 : ((q11EdgeS000G015082E0U ^ 2) + (q11EdgeS000G015082Y ^ 2)) = q11EdgeS000G015082E0LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS000G015082E0AtanArgument_exact : q11EdgeS000G015082E0U / q11EdgeS000G015082Y = q11EdgeS000G015082E0AtanArgument := by
  have hBridge1 : q11EdgeS000G015082E0U = N3.frac (12031893849000220793329) (5000706731023829605000) := rfl
  have hBridge2 : q11EdgeS000G015082Y = N3.frac (27225606190000000) (1000141346204765921) := rfl
  have hInt3 : (5000706731023829605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1000141346204765921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (136128030950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (27225606190000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (12031893849000220793329 : Int) * 1000141346204765921 * (136128030950000000000 : Int) = (12031893849000220793329 : Int) * 5000706731023829605000 * (27225606190000000 : Int) := rfl
  have hBridge8 : (q11EdgeS000G015082E0U / q11EdgeS000G015082Y) = N3.frac (12031893849000220793329) (136128030950000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS000G015082E0AtanArgument = N3.frac (12031893849000220793329) (136128030950000000000) := rfl
  have hInt10 : (136128030950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (136128030950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (12031893849000220793329 : Int) * 136128030950000000000 = (12031893849000220793329 : Int) * 136128030950000000000 := rfl
  have hBridge13 : (q11EdgeS000G015082E0U / q11EdgeS000G015082Y) = q11EdgeS000G015082E0AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS000G015082E0LogK : Int := 3
def q11EdgeS000G015082E0LogDown : Rat := ((795738992255 : Rat) / 1099511627776)
def q11EdgeS000G015082E0LogUp : Rat := ((6216710877 : Rat) / 8589934592)
def q11EdgeS000G015082E0LogY : Rat := ((-303772635521 : Rat) / 1895250620031)
theorem q11EdgeS000G015082E0LogK_exact : logRed q11EdgeS000G015082E0LogArgument = q11EdgeS000G015082E0LogK := by
  have hBridge1 : q11EdgeS000G015082E0LogArgument = N3.frac (144785000434419672082696690715391694130902241) (25007067809707036093241710360074456025000000) := rfl
  have hInt2 : (25007067809707036093241710360074456025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (1389950460402774232244110125447775005051361 : Int) * 144785000434419672082696690715391694130902241 + (-8047483997109020227277811053539485354692779 : Int) * 25007067809707036093241710360074456025000000 = 1 := rfl
  have hBridge4 : q11EdgeS000G015082E0LogArgument.num = (144785000434419672082696690715391694130902241 : Int) ∧ q11EdgeS000G015082E0LogArgument.den = (25007067809707036093241710360074456025000000 : Nat) := N3.canonical hInt2 (1389950460402774232244110125447775005051361) (-8047483997109020227277811053539485354692779) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 146 ≤ 144785000434419672082696690715391694130902241 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (144785000434419672082696690715391694130902241 : Nat) < 2 ^ (146 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 144785000434419672082696690715391694130902241 = 146 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 25007067809707036093241710360074456025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (25007067809707036093241710360074456025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 25007067809707036093241710360074456025000000 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt12 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt13 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge14 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := hBridge14
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge11
  have hInt17 : (25007067809707036093241710360074456025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (100028271238828144372966841440297824100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (144785000434419672082696690715391694130902241 : Int) * 1 * (100028271238828144372966841440297824100000000 : Int) = (144785000434419672082696690715391694130902241 : Int) * 25007067809707036093241710360074456025000000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS000G015082E0LogArgument / pow2z (2 : Int)) = N3.frac (144785000434419672082696690715391694130902241) (100028271238828144372966841440297824100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (100028271238828144372966841440297824100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 100028271238828144372966841440297824099999999 rfl
  have hInt41 : (4 : Int) * 100028271238828144372966841440297824100000000 < (144785000434419672082696690715391694130902241 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 34241916347946438756222706384983785992706722 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS000G015082E0LogArgument / pow2z (2 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (146 : Int) - 144 = 2 := rfl
  have he : (Nat.log2 q11EdgeS000G015082E0LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS000G015082E0LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 144785000434419672082696690715391694130902241 : Int) - (Nat.log2 25007067809707036093241710360074456025000000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS000G015082E0LogArgument (2) he hBridge42
theorem q11EdgeS000G015082E0LogDown_exact : rdn (q11EdgeS000G015082E0LogArgument / pow2z q11EdgeS000G015082E0LogK) = q11EdgeS000G015082E0LogDown := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G015082E0LogK = pow2z (3 : Int) := by simp only [q11EdgeS000G015082E0LogK]
  have hBridge8 : pow2z q11EdgeS000G015082E0LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G015082E0LogArgument = N3.frac (144785000434419672082696690715391694130902241) (25007067809707036093241710360074456025000000) := rfl
  have hInt10 : (25007067809707036093241710360074456025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (200056542477656288745933682880595648200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (144785000434419672082696690715391694130902241 : Int) * 1 * (200056542477656288745933682880595648200000000 : Int) = (144785000434419672082696690715391694130902241 : Int) * 25007067809707036093241710360074456025000000 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS000G015082E0LogArgument / pow2z q11EdgeS000G015082E0LogK) = N3.frac (144785000434419672082696690715391694130902241) (200056542477656288745933682880595648200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (200056542477656288745933682880595648200000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (795738992255 : Int) * 200056542477656288745933682880595648200000000 ≤ (144785000434419672082696690715391694130902241 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7824728609415947702820958492123934436246016 rfl
  have hInt18 : (144785000434419672082696690715391694130902241 : Int) * 1099511627776 < ((795738992255 : Int)+1) * 200056542477656288745933682880595648200000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 192231813868240341043112724388471713763753983 rfl
  have hBridge19 : (rdn (q11EdgeS000G015082E0LogArgument / pow2z q11EdgeS000G015082E0LogK)) = N3.frac (795738992255) 1099511627776 := root129_rdn_cert (795738992255 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G015082E0LogDown = N3.frac (795738992255) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (795738992255 : Int) * 1099511627776 = (795738992255 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS000G015082E0LogArgument / pow2z q11EdgeS000G015082E0LogK)) = q11EdgeS000G015082E0LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G015082E0LogUp_exact : rup (q11EdgeS000G015082E0LogArgument / pow2z q11EdgeS000G015082E0LogK) = q11EdgeS000G015082E0LogUp := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G015082E0LogK = pow2z (3 : Int) := by simp only [q11EdgeS000G015082E0LogK]
  have hBridge8 : pow2z q11EdgeS000G015082E0LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G015082E0LogArgument = N3.frac (144785000434419672082696690715391694130902241) (25007067809707036093241710360074456025000000) := rfl
  have hInt10 : (25007067809707036093241710360074456025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (200056542477656288745933682880595648200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (144785000434419672082696690715391694130902241 : Int) * 1 * (200056542477656288745933682880595648200000000 : Int) = (144785000434419672082696690715391694130902241 : Int) * 25007067809707036093241710360074456025000000 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS000G015082E0LogArgument / pow2z q11EdgeS000G015082E0LogK) = N3.frac (144785000434419672082696690715391694130902241) (200056542477656288745933682880595648200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (200056542477656288745933682880595648200000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((795738992256 : Int)-1) * 200056542477656288745933682880595648200000000 < (144785000434419672082696690715391694130902241 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7824728609415947702820958492123934436246015 rfl
  have hInt18 : (144785000434419672082696690715391694130902241 : Int) * 1099511627776 ≤ (795738992256 : Int) * 200056542477656288745933682880595648200000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 192231813868240341043112724388471713763753984 rfl
  have hBridge19 : (rup (q11EdgeS000G015082E0LogArgument / pow2z q11EdgeS000G015082E0LogK)) = N3.frac (795738992256) 1099511627776 := root129_rup_cert (795738992256 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G015082E0LogUp = N3.frac (6216710877) (8589934592) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (795738992256 : Int) * 8589934592 = (6216710877 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS000G015082E0LogArgument / pow2z q11EdgeS000G015082E0LogK)) = q11EdgeS000G015082E0LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G015082E0LogY_exact : logCoordinate q11EdgeS000G015082E0LogDown = q11EdgeS000G015082E0LogY := by
  have hBridge1 : q11EdgeS000G015082E0LogDown = N3.frac (795738992255) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((795738992255 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-303772635521 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS000G015082E0LogDown - (1 : Rat)) = N3.frac (-303772635521) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((795738992255 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1895250620031 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS000G015082E0LogDown + (1 : Rat)) = N3.frac (1895250620031) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1895250620031 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1895250620031 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-303772635521 : Int) * 1099511627776 * (1895250620031 : Int) = (-303772635521 : Int) * 1099511627776 * (1895250620031 : Int) := rfl
  have hBridge19 : ((q11EdgeS000G015082E0LogDown - (1 : Rat)) / (q11EdgeS000G015082E0LogDown + (1 : Rat))) = N3.frac (-303772635521) (1895250620031) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS000G015082E0LogDown = ((q11EdgeS000G015082E0LogDown - (1 : Rat)) / (q11EdgeS000G015082E0LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS000G015082E0LogDown = N3.frac (-303772635521) (1895250620031) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS000G015082E0LogY = N3.frac (-303772635521) (1895250620031) := rfl
  have hInt23 : (1895250620031 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1895250620031 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-303772635521 : Int) * 1895250620031 = (-303772635521 : Int) * 1895250620031 := rfl
  have hBridge26 : logCoordinate q11EdgeS000G015082E0LogDown = q11EdgeS000G015082E0LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS000G015082E0LogH0 : Rat := ((77404644695164653477126055861656595671836562630104106440516370556479428540360571982263317576035691468171700773987715202717444 : Rat) / 76737200028016564067336877688688511420855599896652932991496724838309617005042591712199378231066387257592705937849809888202795)
def q11EdgeS000G015082E0LogH1 : Rat := ((7232991740432643684667381454236618435243284843522217789158635375186884137994347857584116977728150489 : Rat) / 21363512243948066432154079314339157082705452194489016374021175753414696295600884602142823310471671595)
def q11EdgeS000G015082E0LogH2 : Rat := ((1211786316689607907850691907402405088455233107974347887574386432515333778464 : Rat) / 5947567219427976922053505592088617553538129832446181206685512411924750372395)
def q11EdgeS000G015082E0LogH3 : Rat := ((48273516279780374957872231820172347364870868944317 : Rat) / 331158616857441001851892833569160883181778920157039)
def q11EdgeS000G015082E0LogH4 : Rat := ((1494156458030709560049020 : Rat) / 13170574680002263107616857)
def q11EdgeS000G015082E0LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G015082E0LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G015082E0LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G015082E0LogP1 : Rat := ((92277814091374310941441 : Rat) / 3591974912727889938440961)
def q11EdgeS000G015082E0LogP2 : Rat := ((8515194973482239347214179679971144447731156481 : Rat) / 12902283773666532539684136372824449994095282603521)
def q11EdgeS000G015082E0LogP3 : Rat := ((785763578714799088019673079307595776468917055672092222969870798629121 : Rat) / 46344679631906313678339004613677539378219193499580632779367629183829223681)
def q11EdgeS000G015082E0LogP4 : Rat := ((72508545436417194859594523518419634119820190134920778946003020099157752120357011813708303361 : Rat) / 166468926576218699471330488163681743501600926190823504213152018857776854251435464432281740081597441)
def q11EdgeS000G015082E0LogP5 : Rat := ((6690930075817673110274207133288389383342715392570380507359215433811846878001110376061009689882403173791414734483201 : Rat) / 597952208010518681044183462509261127954718960233659218115558894843971041597734480874280869332984835773449656658569947180801)
def q11EdgeS000G015082E0LogP6 : Rat := ((617424401634688262417888242607784782086638237934967256333366280181468744839342470601892481333824713809705438265080339627212977012909232641 : Rat) / 2147829330184031930297450110548177343168587967834346316444566968348847379156352218309423395383652786368847482300615778869426220136428177159131189761)
theorem q11EdgeS000G015082E0LogH6_exact : hsum (q11EdgeS000G015082E0LogY ^ 2) 6 0 = q11EdgeS000G015082E0LogH6 := by
  have hBridge1 : q11EdgeS000G015082E0LogY = N3.frac (-303772635521) (1895250620031) := rfl
  have hInt2 : (1895250620031 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1895250620031 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3591974912727889938440961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-303772635521 : Int) * (-303772635521 : Int) * (3591974912727889938440961 : Int) = (92277814091374310941441 : Int) * 1895250620031 * 1895250620031 := rfl
  have hBridge6 : (q11EdgeS000G015082E0LogY * q11EdgeS000G015082E0LogY) = N3.frac (92277814091374310941441) (3591974912727889938440961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G015082E0LogY ^ 2) = (q11EdgeS000G015082E0LogY * q11EdgeS000G015082E0LogY) := pow_two q11EdgeS000G015082E0LogY
  have hBridge8 : (q11EdgeS000G015082E0LogY ^ 2) = N3.frac (92277814091374310941441) (3591974912727889938440961) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G015082E0LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS000G015082E0LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS000G015082E0LogH5_exact : hsum (q11EdgeS000G015082E0LogY ^ 2) 5 1 = q11EdgeS000G015082E0LogH5 := by
  have hBridge1 : q11EdgeS000G015082E0LogY = N3.frac (-303772635521) (1895250620031) := rfl
  have hInt2 : (1895250620031 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1895250620031 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3591974912727889938440961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-303772635521 : Int) * (-303772635521 : Int) * (3591974912727889938440961 : Int) = (92277814091374310941441 : Int) * 1895250620031 * 1895250620031 := rfl
  have hBridge6 : (q11EdgeS000G015082E0LogY * q11EdgeS000G015082E0LogY) = N3.frac (92277814091374310941441) (3591974912727889938440961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G015082E0LogY ^ 2) = (q11EdgeS000G015082E0LogY * q11EdgeS000G015082E0LogY) := pow_two q11EdgeS000G015082E0LogY
  have hBridge8 : (q11EdgeS000G015082E0LogY ^ 2) = N3.frac (92277814091374310941441) (3591974912727889938440961) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G015082E0LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G015082E0LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (3591974912727889938440961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (92277814091374310941441 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3591974912727889938440961 * 1 := rfl
  have hBridge23 : ((q11EdgeS000G015082E0LogY ^ 2) * q11EdgeS000G015082E0LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G015082E0LogY ^ 2) * q11EdgeS000G015082E0LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G015082E0LogY ^ 2) * q11EdgeS000G015082E0LogH6)) = q11EdgeS000G015082E0LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G015082E0LogY ^ 2) 5 0 q11EdgeS000G015082E0LogH6 q11EdgeS000G015082E0LogH5 q11EdgeS000G015082E0LogH6_exact hBridge32
theorem q11EdgeS000G015082E0LogH4_exact : hsum (q11EdgeS000G015082E0LogY ^ 2) 4 2 = q11EdgeS000G015082E0LogH4 := by
  have hBridge1 : q11EdgeS000G015082E0LogY = N3.frac (-303772635521) (1895250620031) := rfl
  have hInt2 : (1895250620031 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1895250620031 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3591974912727889938440961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-303772635521 : Int) * (-303772635521 : Int) * (3591974912727889938440961 : Int) = (92277814091374310941441 : Int) * 1895250620031 * 1895250620031 := rfl
  have hBridge6 : (q11EdgeS000G015082E0LogY * q11EdgeS000G015082E0LogY) = N3.frac (92277814091374310941441) (3591974912727889938440961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G015082E0LogY ^ 2) = (q11EdgeS000G015082E0LogY * q11EdgeS000G015082E0LogY) := pow_two q11EdgeS000G015082E0LogY
  have hBridge8 : (q11EdgeS000G015082E0LogY ^ 2) = N3.frac (92277814091374310941441) (3591974912727889938440961) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G015082E0LogH4 = N3.frac (1494156458030709560049020) (13170574680002263107616857) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G015082E0LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (3591974912727889938440961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (39511724040006789322850571 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (92277814091374310941441 : Int) * (1 : Int) * (39511724040006789322850571 : Int) = (92277814091374310941441 : Int) * 3591974912727889938440961 * 11 := rfl
  have hBridge23 : ((q11EdgeS000G015082E0LogY ^ 2) * q11EdgeS000G015082E0LogH5) = N3.frac (92277814091374310941441) (39511724040006789322850571) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (39511724040006789322850571 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (13170574680002263107616857 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 39511724040006789322850571 + (92277814091374310941441 : Int) * 9) * (13170574680002263107616857 : Int) = (1494156458030709560049020 : Int) * 9 * 39511724040006789322850571 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G015082E0LogY ^ 2) * q11EdgeS000G015082E0LogH5)) = N3.frac (1494156458030709560049020) (13170574680002263107616857) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (13170574680002263107616857 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (13170574680002263107616857 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1494156458030709560049020 : Int) * 13170574680002263107616857 = (1494156458030709560049020 : Int) * 13170574680002263107616857 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G015082E0LogY ^ 2) * q11EdgeS000G015082E0LogH5)) = q11EdgeS000G015082E0LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G015082E0LogY ^ 2) 4 1 q11EdgeS000G015082E0LogH5 q11EdgeS000G015082E0LogH4 q11EdgeS000G015082E0LogH5_exact hBridge32
theorem q11EdgeS000G015082E0LogH3_exact : hsum (q11EdgeS000G015082E0LogY ^ 2) 3 3 = q11EdgeS000G015082E0LogH3 := by
  have hBridge1 : q11EdgeS000G015082E0LogY = N3.frac (-303772635521) (1895250620031) := rfl
  have hInt2 : (1895250620031 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1895250620031 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3591974912727889938440961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-303772635521 : Int) * (-303772635521 : Int) * (3591974912727889938440961 : Int) = (92277814091374310941441 : Int) * 1895250620031 * 1895250620031 := rfl
  have hBridge6 : (q11EdgeS000G015082E0LogY * q11EdgeS000G015082E0LogY) = N3.frac (92277814091374310941441) (3591974912727889938440961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G015082E0LogY ^ 2) = (q11EdgeS000G015082E0LogY * q11EdgeS000G015082E0LogY) := pow_two q11EdgeS000G015082E0LogY
  have hBridge8 : (q11EdgeS000G015082E0LogY ^ 2) = N3.frac (92277814091374310941441) (3591974912727889938440961) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G015082E0LogH3 = N3.frac (48273516279780374957872231820172347364870868944317) (331158616857441001851892833569160883181778920157039) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G015082E0LogH4 = N3.frac (1494156458030709560049020) (13170574680002263107616857) := rfl
  have hInt19 : (3591974912727889938440961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (13170574680002263107616857 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (47308373836777285978841833367022983311682702879577 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (92277814091374310941441 : Int) * (1494156458030709560049020 : Int) * (47308373836777285978841833367022983311682702879577 : Int) = (137877491857584139861485493307052007598309437820 : Int) * 3591974912727889938440961 * 13170574680002263107616857 := rfl
  have hBridge23 : ((q11EdgeS000G015082E0LogY ^ 2) * q11EdgeS000G015082E0LogH4) = N3.frac (137877491857584139861485493307052007598309437820) (47308373836777285978841833367022983311682702879577) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (47308373836777285978841833367022983311682702879577 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (331158616857441001851892833569160883181778920157039 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 47308373836777285978841833367022983311682702879577 + (137877491857584139861485493307052007598309437820 : Int) * 7) * (331158616857441001851892833569160883181778920157039 : Int) = (48273516279780374957872231820172347364870868944317 : Int) * 7 * 47308373836777285978841833367022983311682702879577 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G015082E0LogY ^ 2) * q11EdgeS000G015082E0LogH4)) = N3.frac (48273516279780374957872231820172347364870868944317) (331158616857441001851892833569160883181778920157039) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (331158616857441001851892833569160883181778920157039 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (331158616857441001851892833569160883181778920157039 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (48273516279780374957872231820172347364870868944317 : Int) * 331158616857441001851892833569160883181778920157039 = (48273516279780374957872231820172347364870868944317 : Int) * 331158616857441001851892833569160883181778920157039 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G015082E0LogY ^ 2) * q11EdgeS000G015082E0LogH4)) = q11EdgeS000G015082E0LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G015082E0LogY ^ 2) 3 2 q11EdgeS000G015082E0LogH4 q11EdgeS000G015082E0LogH3 q11EdgeS000G015082E0LogH4_exact hBridge32
theorem q11EdgeS000G015082E0LogH2_exact : hsum (q11EdgeS000G015082E0LogY ^ 2) 2 4 = q11EdgeS000G015082E0LogH2 := by
  have hBridge1 : q11EdgeS000G015082E0LogY = N3.frac (-303772635521) (1895250620031) := rfl
  have hInt2 : (1895250620031 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1895250620031 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3591974912727889938440961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-303772635521 : Int) * (-303772635521 : Int) * (3591974912727889938440961 : Int) = (92277814091374310941441 : Int) * 1895250620031 * 1895250620031 := rfl
  have hBridge6 : (q11EdgeS000G015082E0LogY * q11EdgeS000G015082E0LogY) = N3.frac (92277814091374310941441) (3591974912727889938440961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G015082E0LogY ^ 2) = (q11EdgeS000G015082E0LogY * q11EdgeS000G015082E0LogY) := pow_two q11EdgeS000G015082E0LogY
  have hBridge8 : (q11EdgeS000G015082E0LogY ^ 2) = N3.frac (92277814091374310941441) (3591974912727889938440961) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G015082E0LogH2 = N3.frac (1211786316689607907850691907402405088455233107974347887574386432515333778464) (5947567219427976922053505592088617553538129832446181206685512411924750372395) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G015082E0LogH3 = N3.frac (48273516279780374957872231820172347364870868944317) (331158616857441001851892833569160883181778920157039) := rfl
  have hInt19 : (3591974912727889938440961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (331158616857441001851892833569160883181778920157039 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1189513443885595384410701118417723510707625966489236241337102482384950074479 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (92277814091374310941441 : Int) * (48273516279780374957872231820172347364870868944317 : Int) * (1189513443885595384410701118417723510707625966489236241337102482384950074479 : Int) = (4454574560802504687998157796936315549521428297022329247456790026076740797 : Int) * 3591974912727889938440961 * 331158616857441001851892833569160883181778920157039 := rfl
  have hBridge23 : ((q11EdgeS000G015082E0LogY ^ 2) * q11EdgeS000G015082E0LogH3) = N3.frac (4454574560802504687998157796936315549521428297022329247456790026076740797) (1189513443885595384410701118417723510707625966489236241337102482384950074479) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1189513443885595384410701118417723510707625966489236241337102482384950074479 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (5947567219427976922053505592088617553538129832446181206685512411924750372395 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1189513443885595384410701118417723510707625966489236241337102482384950074479 + (4454574560802504687998157796936315549521428297022329247456790026076740797 : Int) * 5) * (5947567219427976922053505592088617553538129832446181206685512411924750372395 : Int) = (1211786316689607907850691907402405088455233107974347887574386432515333778464 : Int) * 5 * 1189513443885595384410701118417723510707625966489236241337102482384950074479 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G015082E0LogY ^ 2) * q11EdgeS000G015082E0LogH3)) = N3.frac (1211786316689607907850691907402405088455233107974347887574386432515333778464) (5947567219427976922053505592088617553538129832446181206685512411924750372395) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (5947567219427976922053505592088617553538129832446181206685512411924750372395 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (5947567219427976922053505592088617553538129832446181206685512411924750372395 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1211786316689607907850691907402405088455233107974347887574386432515333778464 : Int) * 5947567219427976922053505592088617553538129832446181206685512411924750372395 = (1211786316689607907850691907402405088455233107974347887574386432515333778464 : Int) * 5947567219427976922053505592088617553538129832446181206685512411924750372395 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G015082E0LogY ^ 2) * q11EdgeS000G015082E0LogH3)) = q11EdgeS000G015082E0LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G015082E0LogY ^ 2) 2 3 q11EdgeS000G015082E0LogH3 q11EdgeS000G015082E0LogH2 q11EdgeS000G015082E0LogH3_exact hBridge32
theorem q11EdgeS000G015082E0LogH1_exact : hsum (q11EdgeS000G015082E0LogY ^ 2) 1 5 = q11EdgeS000G015082E0LogH1 := by
  have hBridge1 : q11EdgeS000G015082E0LogY = N3.frac (-303772635521) (1895250620031) := rfl
  have hInt2 : (1895250620031 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1895250620031 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3591974912727889938440961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-303772635521 : Int) * (-303772635521 : Int) * (3591974912727889938440961 : Int) = (92277814091374310941441 : Int) * 1895250620031 * 1895250620031 := rfl
  have hBridge6 : (q11EdgeS000G015082E0LogY * q11EdgeS000G015082E0LogY) = N3.frac (92277814091374310941441) (3591974912727889938440961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G015082E0LogY ^ 2) = (q11EdgeS000G015082E0LogY * q11EdgeS000G015082E0LogY) := pow_two q11EdgeS000G015082E0LogY
  have hBridge8 : (q11EdgeS000G015082E0LogY ^ 2) = N3.frac (92277814091374310941441) (3591974912727889938440961) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G015082E0LogH1 = N3.frac (7232991740432643684667381454236618435243284843522217789158635375186884137994347857584116977728150489) (21363512243948066432154079314339157082705452194489016374021175753414696295600884602142823310471671595) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G015082E0LogH2 = N3.frac (1211786316689607907850691907402405088455233107974347887574386432515333778464) (5947567219427976922053505592088617553538129832446181206685512411924750372395) := rfl
  have hInt19 : (3591974912727889938440961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (5947567219427976922053505592088617553538129832446181206685512411924750372395 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (21363512243948066432154079314339157082705452194489016374021175753414696295600884602142823310471671595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (92277814091374310941441 : Int) * (1211786316689607907850691907402405088455233107974347887574386432515333778464 : Int) * (21363512243948066432154079314339157082705452194489016374021175753414696295600884602142823310471671595 : Int) = (111820992449954873949355016123566074341467445359212331151576790715318706127386323536509207570926624 : Int) * 3591974912727889938440961 * 5947567219427976922053505592088617553538129832446181206685512411924750372395 := rfl
  have hBridge23 : ((q11EdgeS000G015082E0LogY ^ 2) * q11EdgeS000G015082E0LogH2) = N3.frac (111820992449954873949355016123566074341467445359212331151576790715318706127386323536509207570926624) (21363512243948066432154079314339157082705452194489016374021175753414696295600884602142823310471671595) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (21363512243948066432154079314339157082705452194489016374021175753414696295600884602142823310471671595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (21363512243948066432154079314339157082705452194489016374021175753414696295600884602142823310471671595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 21363512243948066432154079314339157082705452194489016374021175753414696295600884602142823310471671595 + (111820992449954873949355016123566074341467445359212331151576790715318706127386323536509207570926624 : Int) * 3) * (21363512243948066432154079314339157082705452194489016374021175753414696295600884602142823310471671595 : Int) = (7232991740432643684667381454236618435243284843522217789158635375186884137994347857584116977728150489 : Int) * 3 * 21363512243948066432154079314339157082705452194489016374021175753414696295600884602142823310471671595 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G015082E0LogY ^ 2) * q11EdgeS000G015082E0LogH2)) = N3.frac (7232991740432643684667381454236618435243284843522217789158635375186884137994347857584116977728150489) (21363512243948066432154079314339157082705452194489016374021175753414696295600884602142823310471671595) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (21363512243948066432154079314339157082705452194489016374021175753414696295600884602142823310471671595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (21363512243948066432154079314339157082705452194489016374021175753414696295600884602142823310471671595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (7232991740432643684667381454236618435243284843522217789158635375186884137994347857584116977728150489 : Int) * 21363512243948066432154079314339157082705452194489016374021175753414696295600884602142823310471671595 = (7232991740432643684667381454236618435243284843522217789158635375186884137994347857584116977728150489 : Int) * 21363512243948066432154079314339157082705452194489016374021175753414696295600884602142823310471671595 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G015082E0LogY ^ 2) * q11EdgeS000G015082E0LogH2)) = q11EdgeS000G015082E0LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G015082E0LogY ^ 2) 1 4 q11EdgeS000G015082E0LogH2 q11EdgeS000G015082E0LogH1 q11EdgeS000G015082E0LogH2_exact hBridge32
theorem q11EdgeS000G015082E0LogH0_exact : hsum (q11EdgeS000G015082E0LogY ^ 2) 0 6 = q11EdgeS000G015082E0LogH0 := by
  have hBridge1 : q11EdgeS000G015082E0LogY = N3.frac (-303772635521) (1895250620031) := rfl
  have hInt2 : (1895250620031 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1895250620031 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3591974912727889938440961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-303772635521 : Int) * (-303772635521 : Int) * (3591974912727889938440961 : Int) = (92277814091374310941441 : Int) * 1895250620031 * 1895250620031 := rfl
  have hBridge6 : (q11EdgeS000G015082E0LogY * q11EdgeS000G015082E0LogY) = N3.frac (92277814091374310941441) (3591974912727889938440961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G015082E0LogY ^ 2) = (q11EdgeS000G015082E0LogY * q11EdgeS000G015082E0LogY) := pow_two q11EdgeS000G015082E0LogY
  have hBridge8 : (q11EdgeS000G015082E0LogY ^ 2) = N3.frac (92277814091374310941441) (3591974912727889938440961) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G015082E0LogH0 = N3.frac (77404644695164653477126055861656595671836562630104106440516370556479428540360571982263317576035691468171700773987715202717444) (76737200028016564067336877688688511420855599896652932991496724838309617005042591712199378231066387257592705937849809888202795) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G015082E0LogH1 = N3.frac (7232991740432643684667381454236618435243284843522217789158635375186884137994347857584116977728150489) (21363512243948066432154079314339157082705452194489016374021175753414696295600884602142823310471671595) := rfl
  have hInt19 : (3591974912727889938440961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (21363512243948066432154079314339157082705452194489016374021175753414696295600884602142823310471671595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (76737200028016564067336877688688511420855599896652932991496724838309617005042591712199378231066387257592705937849809888202795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (92277814091374310941441 : Int) * (7232991740432643684667381454236618435243284843522217789158635375186884137994347857584116977728150489 : Int) * (76737200028016564067336877688688511420855599896652932991496724838309617005042591712199378231066387257592705937849809888202795 : Int) = (667444667148089409789178172968084250980962733451173449019645718169811535317980270063939344969304210578994836137905314514649 : Int) * 3591974912727889938440961 * 21363512243948066432154079314339157082705452194489016374021175753414696295600884602142823310471671595 := rfl
  have hBridge23 : ((q11EdgeS000G015082E0LogY ^ 2) * q11EdgeS000G015082E0LogH1) = N3.frac (667444667148089409789178172968084250980962733451173449019645718169811535317980270063939344969304210578994836137905314514649) (76737200028016564067336877688688511420855599896652932991496724838309617005042591712199378231066387257592705937849809888202795) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (76737200028016564067336877688688511420855599896652932991496724838309617005042591712199378231066387257592705937849809888202795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (76737200028016564067336877688688511420855599896652932991496724838309617005042591712199378231066387257592705937849809888202795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 76737200028016564067336877688688511420855599896652932991496724838309617005042591712199378231066387257592705937849809888202795 + (667444667148089409789178172968084250980962733451173449019645718169811535317980270063939344969304210578994836137905314514649 : Int) * 1) * (76737200028016564067336877688688511420855599896652932991496724838309617005042591712199378231066387257592705937849809888202795 : Int) = (77404644695164653477126055861656595671836562630104106440516370556479428540360571982263317576035691468171700773987715202717444 : Int) * 1 * 76737200028016564067336877688688511420855599896652932991496724838309617005042591712199378231066387257592705937849809888202795 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G015082E0LogY ^ 2) * q11EdgeS000G015082E0LogH1)) = N3.frac (77404644695164653477126055861656595671836562630104106440516370556479428540360571982263317576035691468171700773987715202717444) (76737200028016564067336877688688511420855599896652932991496724838309617005042591712199378231066387257592705937849809888202795) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (76737200028016564067336877688688511420855599896652932991496724838309617005042591712199378231066387257592705937849809888202795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (76737200028016564067336877688688511420855599896652932991496724838309617005042591712199378231066387257592705937849809888202795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (77404644695164653477126055861656595671836562630104106440516370556479428540360571982263317576035691468171700773987715202717444 : Int) * 76737200028016564067336877688688511420855599896652932991496724838309617005042591712199378231066387257592705937849809888202795 = (77404644695164653477126055861656595671836562630104106440516370556479428540360571982263317576035691468171700773987715202717444 : Int) * 76737200028016564067336877688688511420855599896652932991496724838309617005042591712199378231066387257592705937849809888202795 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G015082E0LogY ^ 2) * q11EdgeS000G015082E0LogH1)) = q11EdgeS000G015082E0LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G015082E0LogY ^ 2) 0 5 q11EdgeS000G015082E0LogH1 q11EdgeS000G015082E0LogH0 q11EdgeS000G015082E0LogH1_exact hBridge32
theorem q11EdgeS000G015082E0LogP0_exact : (q11EdgeS000G015082E0LogY ^ 2) ^ (0 : Nat) = q11EdgeS000G015082E0LogP0 := by
  have hBridge1 : q11EdgeS000G015082E0LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G015082E0LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS000G015082E0LogP1_exact : (q11EdgeS000G015082E0LogY ^ 2) ^ (1 : Nat) = q11EdgeS000G015082E0LogP1 := by
  have hBridge1 : q11EdgeS000G015082E0LogP1 = N3.frac (92277814091374310941441) (3591974912727889938440961) := rfl
  have hBridge2 : q11EdgeS000G015082E0LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G015082E0LogY = N3.frac (-303772635521) (1895250620031) := rfl
  have hInt4 : (1895250620031 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1895250620031 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3591974912727889938440961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-303772635521 : Int) * (-303772635521 : Int) * (3591974912727889938440961 : Int) = (92277814091374310941441 : Int) * 1895250620031 * 1895250620031 := rfl
  have hBridge8 : (q11EdgeS000G015082E0LogY * q11EdgeS000G015082E0LogY) = N3.frac (92277814091374310941441) (3591974912727889938440961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G015082E0LogY ^ 2) = (q11EdgeS000G015082E0LogY * q11EdgeS000G015082E0LogY) := pow_two q11EdgeS000G015082E0LogY
  have hBridge10 : (q11EdgeS000G015082E0LogY ^ 2) = N3.frac (92277814091374310941441) (3591974912727889938440961) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3591974912727889938440961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3591974912727889938440961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (92277814091374310941441 : Int) * (3591974912727889938440961 : Int) = (92277814091374310941441 : Int) * 1 * 3591974912727889938440961 := rfl
  have hBridge15 : (q11EdgeS000G015082E0LogP0 * (q11EdgeS000G015082E0LogY ^ 2)) = N3.frac (92277814091374310941441) (3591974912727889938440961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3591974912727889938440961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3591974912727889938440961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (92277814091374310941441 : Int) * 3591974912727889938440961 = (92277814091374310941441 : Int) * 3591974912727889938440961 := rfl
  have hBridge19 : (q11EdgeS000G015082E0LogP0 * (q11EdgeS000G015082E0LogY ^ 2)) = q11EdgeS000G015082E0LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G015082E0LogY ^ 2) 0 q11EdgeS000G015082E0LogP0 q11EdgeS000G015082E0LogP1 q11EdgeS000G015082E0LogP0_exact hBridge19
theorem q11EdgeS000G015082E0LogP2_exact : (q11EdgeS000G015082E0LogY ^ 2) ^ (2 : Nat) = q11EdgeS000G015082E0LogP2 := by
  have hBridge1 : q11EdgeS000G015082E0LogP2 = N3.frac (8515194973482239347214179679971144447731156481) (12902283773666532539684136372824449994095282603521) := rfl
  have hBridge2 : q11EdgeS000G015082E0LogP1 = N3.frac (92277814091374310941441) (3591974912727889938440961) := rfl
  have hBridge3 : q11EdgeS000G015082E0LogY = N3.frac (-303772635521) (1895250620031) := rfl
  have hInt4 : (1895250620031 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1895250620031 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3591974912727889938440961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-303772635521 : Int) * (-303772635521 : Int) * (3591974912727889938440961 : Int) = (92277814091374310941441 : Int) * 1895250620031 * 1895250620031 := rfl
  have hBridge8 : (q11EdgeS000G015082E0LogY * q11EdgeS000G015082E0LogY) = N3.frac (92277814091374310941441) (3591974912727889938440961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G015082E0LogY ^ 2) = (q11EdgeS000G015082E0LogY * q11EdgeS000G015082E0LogY) := pow_two q11EdgeS000G015082E0LogY
  have hBridge10 : (q11EdgeS000G015082E0LogY ^ 2) = N3.frac (92277814091374310941441) (3591974912727889938440961) := hBridge9.trans hBridge8
  have hInt11 : (3591974912727889938440961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3591974912727889938440961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (12902283773666532539684136372824449994095282603521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (92277814091374310941441 : Int) * (92277814091374310941441 : Int) * (12902283773666532539684136372824449994095282603521 : Int) = (8515194973482239347214179679971144447731156481 : Int) * 3591974912727889938440961 * 3591974912727889938440961 := rfl
  have hBridge15 : (q11EdgeS000G015082E0LogP1 * (q11EdgeS000G015082E0LogY ^ 2)) = N3.frac (8515194973482239347214179679971144447731156481) (12902283773666532539684136372824449994095282603521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (12902283773666532539684136372824449994095282603521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (12902283773666532539684136372824449994095282603521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8515194973482239347214179679971144447731156481 : Int) * 12902283773666532539684136372824449994095282603521 = (8515194973482239347214179679971144447731156481 : Int) * 12902283773666532539684136372824449994095282603521 := rfl
  have hBridge19 : (q11EdgeS000G015082E0LogP1 * (q11EdgeS000G015082E0LogY ^ 2)) = q11EdgeS000G015082E0LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G015082E0LogY ^ 2) 1 q11EdgeS000G015082E0LogP1 q11EdgeS000G015082E0LogP2 q11EdgeS000G015082E0LogP1_exact hBridge19
theorem q11EdgeS000G015082E0LogP3_exact : (q11EdgeS000G015082E0LogY ^ 2) ^ (3 : Nat) = q11EdgeS000G015082E0LogP3 := by
  have hBridge1 : q11EdgeS000G015082E0LogP3 = N3.frac (785763578714799088019673079307595776468917055672092222969870798629121) (46344679631906313678339004613677539378219193499580632779367629183829223681) := rfl
  have hBridge2 : q11EdgeS000G015082E0LogP2 = N3.frac (8515194973482239347214179679971144447731156481) (12902283773666532539684136372824449994095282603521) := rfl
  have hBridge3 : q11EdgeS000G015082E0LogY = N3.frac (-303772635521) (1895250620031) := rfl
  have hInt4 : (1895250620031 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1895250620031 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3591974912727889938440961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-303772635521 : Int) * (-303772635521 : Int) * (3591974912727889938440961 : Int) = (92277814091374310941441 : Int) * 1895250620031 * 1895250620031 := rfl
  have hBridge8 : (q11EdgeS000G015082E0LogY * q11EdgeS000G015082E0LogY) = N3.frac (92277814091374310941441) (3591974912727889938440961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G015082E0LogY ^ 2) = (q11EdgeS000G015082E0LogY * q11EdgeS000G015082E0LogY) := pow_two q11EdgeS000G015082E0LogY
  have hBridge10 : (q11EdgeS000G015082E0LogY ^ 2) = N3.frac (92277814091374310941441) (3591974912727889938440961) := hBridge9.trans hBridge8
  have hInt11 : (12902283773666532539684136372824449994095282603521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3591974912727889938440961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (46344679631906313678339004613677539378219193499580632779367629183829223681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (8515194973482239347214179679971144447731156481 : Int) * (92277814091374310941441 : Int) * (46344679631906313678339004613677539378219193499580632779367629183829223681 : Int) = (785763578714799088019673079307595776468917055672092222969870798629121 : Int) * 12902283773666532539684136372824449994095282603521 * 3591974912727889938440961 := rfl
  have hBridge15 : (q11EdgeS000G015082E0LogP2 * (q11EdgeS000G015082E0LogY ^ 2)) = N3.frac (785763578714799088019673079307595776468917055672092222969870798629121) (46344679631906313678339004613677539378219193499580632779367629183829223681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (46344679631906313678339004613677539378219193499580632779367629183829223681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (46344679631906313678339004613677539378219193499580632779367629183829223681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (785763578714799088019673079307595776468917055672092222969870798629121 : Int) * 46344679631906313678339004613677539378219193499580632779367629183829223681 = (785763578714799088019673079307595776468917055672092222969870798629121 : Int) * 46344679631906313678339004613677539378219193499580632779367629183829223681 := rfl
  have hBridge19 : (q11EdgeS000G015082E0LogP2 * (q11EdgeS000G015082E0LogY ^ 2)) = q11EdgeS000G015082E0LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G015082E0LogY ^ 2) 2 q11EdgeS000G015082E0LogP2 q11EdgeS000G015082E0LogP3 q11EdgeS000G015082E0LogP2_exact hBridge19
theorem q11EdgeS000G015082E0LogP4_exact : (q11EdgeS000G015082E0LogY ^ 2) ^ (4 : Nat) = q11EdgeS000G015082E0LogP4 := by
  have hBridge1 : q11EdgeS000G015082E0LogP4 = N3.frac (72508545436417194859594523518419634119820190134920778946003020099157752120357011813708303361) (166468926576218699471330488163681743501600926190823504213152018857776854251435464432281740081597441) := rfl
  have hBridge2 : q11EdgeS000G015082E0LogP3 = N3.frac (785763578714799088019673079307595776468917055672092222969870798629121) (46344679631906313678339004613677539378219193499580632779367629183829223681) := rfl
  have hBridge3 : q11EdgeS000G015082E0LogY = N3.frac (-303772635521) (1895250620031) := rfl
  have hInt4 : (1895250620031 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1895250620031 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3591974912727889938440961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-303772635521 : Int) * (-303772635521 : Int) * (3591974912727889938440961 : Int) = (92277814091374310941441 : Int) * 1895250620031 * 1895250620031 := rfl
  have hBridge8 : (q11EdgeS000G015082E0LogY * q11EdgeS000G015082E0LogY) = N3.frac (92277814091374310941441) (3591974912727889938440961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G015082E0LogY ^ 2) = (q11EdgeS000G015082E0LogY * q11EdgeS000G015082E0LogY) := pow_two q11EdgeS000G015082E0LogY
  have hBridge10 : (q11EdgeS000G015082E0LogY ^ 2) = N3.frac (92277814091374310941441) (3591974912727889938440961) := hBridge9.trans hBridge8
  have hInt11 : (46344679631906313678339004613677539378219193499580632779367629183829223681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3591974912727889938440961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (166468926576218699471330488163681743501600926190823504213152018857776854251435464432281740081597441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (785763578714799088019673079307595776468917055672092222969870798629121 : Int) * (92277814091374310941441 : Int) * (166468926576218699471330488163681743501600926190823504213152018857776854251435464432281740081597441 : Int) = (72508545436417194859594523518419634119820190134920778946003020099157752120357011813708303361 : Int) * 46344679631906313678339004613677539378219193499580632779367629183829223681 * 3591974912727889938440961 := rfl
  have hBridge15 : (q11EdgeS000G015082E0LogP3 * (q11EdgeS000G015082E0LogY ^ 2)) = N3.frac (72508545436417194859594523518419634119820190134920778946003020099157752120357011813708303361) (166468926576218699471330488163681743501600926190823504213152018857776854251435464432281740081597441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (166468926576218699471330488163681743501600926190823504213152018857776854251435464432281740081597441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (166468926576218699471330488163681743501600926190823504213152018857776854251435464432281740081597441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (72508545436417194859594523518419634119820190134920778946003020099157752120357011813708303361 : Int) * 166468926576218699471330488163681743501600926190823504213152018857776854251435464432281740081597441 = (72508545436417194859594523518419634119820190134920778946003020099157752120357011813708303361 : Int) * 166468926576218699471330488163681743501600926190823504213152018857776854251435464432281740081597441 := rfl
  have hBridge19 : (q11EdgeS000G015082E0LogP3 * (q11EdgeS000G015082E0LogY ^ 2)) = q11EdgeS000G015082E0LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G015082E0LogY ^ 2) 3 q11EdgeS000G015082E0LogP3 q11EdgeS000G015082E0LogP4 q11EdgeS000G015082E0LogP3_exact hBridge19
theorem q11EdgeS000G015082E0LogP5_exact : (q11EdgeS000G015082E0LogY ^ 2) ^ (5 : Nat) = q11EdgeS000G015082E0LogP5 := by
  have hBridge1 : q11EdgeS000G015082E0LogP5 = N3.frac (6690930075817673110274207133288389383342715392570380507359215433811846878001110376061009689882403173791414734483201) (597952208010518681044183462509261127954718960233659218115558894843971041597734480874280869332984835773449656658569947180801) := rfl
  have hBridge2 : q11EdgeS000G015082E0LogP4 = N3.frac (72508545436417194859594523518419634119820190134920778946003020099157752120357011813708303361) (166468926576218699471330488163681743501600926190823504213152018857776854251435464432281740081597441) := rfl
  have hBridge3 : q11EdgeS000G015082E0LogY = N3.frac (-303772635521) (1895250620031) := rfl
  have hInt4 : (1895250620031 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1895250620031 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3591974912727889938440961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-303772635521 : Int) * (-303772635521 : Int) * (3591974912727889938440961 : Int) = (92277814091374310941441 : Int) * 1895250620031 * 1895250620031 := rfl
  have hBridge8 : (q11EdgeS000G015082E0LogY * q11EdgeS000G015082E0LogY) = N3.frac (92277814091374310941441) (3591974912727889938440961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G015082E0LogY ^ 2) = (q11EdgeS000G015082E0LogY * q11EdgeS000G015082E0LogY) := pow_two q11EdgeS000G015082E0LogY
  have hBridge10 : (q11EdgeS000G015082E0LogY ^ 2) = N3.frac (92277814091374310941441) (3591974912727889938440961) := hBridge9.trans hBridge8
  have hInt11 : (166468926576218699471330488163681743501600926190823504213152018857776854251435464432281740081597441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3591974912727889938440961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (597952208010518681044183462509261127954718960233659218115558894843971041597734480874280869332984835773449656658569947180801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (72508545436417194859594523518419634119820190134920778946003020099157752120357011813708303361 : Int) * (92277814091374310941441 : Int) * (597952208010518681044183462509261127954718960233659218115558894843971041597734480874280869332984835773449656658569947180801 : Int) = (6690930075817673110274207133288389383342715392570380507359215433811846878001110376061009689882403173791414734483201 : Int) * 166468926576218699471330488163681743501600926190823504213152018857776854251435464432281740081597441 * 3591974912727889938440961 := rfl
  have hBridge15 : (q11EdgeS000G015082E0LogP4 * (q11EdgeS000G015082E0LogY ^ 2)) = N3.frac (6690930075817673110274207133288389383342715392570380507359215433811846878001110376061009689882403173791414734483201) (597952208010518681044183462509261127954718960233659218115558894843971041597734480874280869332984835773449656658569947180801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (597952208010518681044183462509261127954718960233659218115558894843971041597734480874280869332984835773449656658569947180801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (597952208010518681044183462509261127954718960233659218115558894843971041597734480874280869332984835773449656658569947180801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (6690930075817673110274207133288389383342715392570380507359215433811846878001110376061009689882403173791414734483201 : Int) * 597952208010518681044183462509261127954718960233659218115558894843971041597734480874280869332984835773449656658569947180801 = (6690930075817673110274207133288389383342715392570380507359215433811846878001110376061009689882403173791414734483201 : Int) * 597952208010518681044183462509261127954718960233659218115558894843971041597734480874280869332984835773449656658569947180801 := rfl
  have hBridge19 : (q11EdgeS000G015082E0LogP4 * (q11EdgeS000G015082E0LogY ^ 2)) = q11EdgeS000G015082E0LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G015082E0LogY ^ 2) 4 q11EdgeS000G015082E0LogP4 q11EdgeS000G015082E0LogP5 q11EdgeS000G015082E0LogP4_exact hBridge19
theorem q11EdgeS000G015082E0LogP6_exact : (q11EdgeS000G015082E0LogY ^ 2) ^ (6 : Nat) = q11EdgeS000G015082E0LogP6 := by
  have hBridge1 : q11EdgeS000G015082E0LogP6 = N3.frac (617424401634688262417888242607784782086638237934967256333366280181468744839342470601892481333824713809705438265080339627212977012909232641) (2147829330184031930297450110548177343168587967834346316444566968348847379156352218309423395383652786368847482300615778869426220136428177159131189761) := rfl
  have hBridge2 : q11EdgeS000G015082E0LogP5 = N3.frac (6690930075817673110274207133288389383342715392570380507359215433811846878001110376061009689882403173791414734483201) (597952208010518681044183462509261127954718960233659218115558894843971041597734480874280869332984835773449656658569947180801) := rfl
  have hBridge3 : q11EdgeS000G015082E0LogY = N3.frac (-303772635521) (1895250620031) := rfl
  have hInt4 : (1895250620031 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1895250620031 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3591974912727889938440961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-303772635521 : Int) * (-303772635521 : Int) * (3591974912727889938440961 : Int) = (92277814091374310941441 : Int) * 1895250620031 * 1895250620031 := rfl
  have hBridge8 : (q11EdgeS000G015082E0LogY * q11EdgeS000G015082E0LogY) = N3.frac (92277814091374310941441) (3591974912727889938440961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G015082E0LogY ^ 2) = (q11EdgeS000G015082E0LogY * q11EdgeS000G015082E0LogY) := pow_two q11EdgeS000G015082E0LogY
  have hBridge10 : (q11EdgeS000G015082E0LogY ^ 2) = N3.frac (92277814091374310941441) (3591974912727889938440961) := hBridge9.trans hBridge8
  have hInt11 : (597952208010518681044183462509261127954718960233659218115558894843971041597734480874280869332984835773449656658569947180801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3591974912727889938440961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2147829330184031930297450110548177343168587967834346316444566968348847379156352218309423395383652786368847482300615778869426220136428177159131189761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (6690930075817673110274207133288389383342715392570380507359215433811846878001110376061009689882403173791414734483201 : Int) * (92277814091374310941441 : Int) * (2147829330184031930297450110548177343168587967834346316444566968348847379156352218309423395383652786368847482300615778869426220136428177159131189761 : Int) = (617424401634688262417888242607784782086638237934967256333366280181468744839342470601892481333824713809705438265080339627212977012909232641 : Int) * 597952208010518681044183462509261127954718960233659218115558894843971041597734480874280869332984835773449656658569947180801 * 3591974912727889938440961 := rfl
  have hBridge15 : (q11EdgeS000G015082E0LogP5 * (q11EdgeS000G015082E0LogY ^ 2)) = N3.frac (617424401634688262417888242607784782086638237934967256333366280181468744839342470601892481333824713809705438265080339627212977012909232641) (2147829330184031930297450110548177343168587967834346316444566968348847379156352218309423395383652786368847482300615778869426220136428177159131189761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2147829330184031930297450110548177343168587967834346316444566968348847379156352218309423395383652786368847482300615778869426220136428177159131189761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2147829330184031930297450110548177343168587967834346316444566968348847379156352218309423395383652786368847482300615778869426220136428177159131189761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (617424401634688262417888242607784782086638237934967256333366280181468744839342470601892481333824713809705438265080339627212977012909232641 : Int) * 2147829330184031930297450110548177343168587967834346316444566968348847379156352218309423395383652786368847482300615778869426220136428177159131189761 = (617424401634688262417888242607784782086638237934967256333366280181468744839342470601892481333824713809705438265080339627212977012909232641 : Int) * 2147829330184031930297450110548177343168587967834346316444566968348847379156352218309423395383652786368847482300615778869426220136428177159131189761 := rfl
  have hBridge19 : (q11EdgeS000G015082E0LogP5 * (q11EdgeS000G015082E0LogY ^ 2)) = q11EdgeS000G015082E0LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G015082E0LogY ^ 2) 5 q11EdgeS000G015082E0LogP5 q11EdgeS000G015082E0LogP6 q11EdgeS000G015082E0LogP5_exact hBridge19
def q11EdgeS000G015082E0LogPositive : QI := ⟨((482710725421 : Rat) / 274877906944), ((965421450947 : Rat) / 549755813888)⟩
theorem q11EdgeS000G015082E0LogPositive_exact : logPos q11EdgeS000G015082E0LogArgument q11EdgeS000G015082E0LogK = q11EdgeS000G015082E0LogPositive := by
  refine q11LogPos082_exact q11EdgeS000G015082E0LogArgument q11EdgeS000G015082E0LogK q11EdgeS000G015082E0LogDown q11EdgeS000G015082E0LogUp q11EdgeS000G015082E0LogY q11EdgeS000G015082E0LogH0 q11EdgeS000G015082E0LogP6 q11EdgeS000G015082E0LogPositive
    q11EdgeS000G015082E0LogDown_exact q11EdgeS000G015082E0LogUp_exact q11EdgeS000G015082E0LogY_exact q11EdgeS000G015082E0LogH0_exact q11EdgeS000G015082E0LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G015082E0LogDown = N3.frac (795738992255) (1099511627776) := rfl
  have hBridge5 : q11EdgeS000G015082E0LogUp = N3.frac (6216710877) (8589934592) := rfl
  have hBridge6 : q11EdgeS000G015082E0LogY = N3.frac (-303772635521) (1895250620031) := rfl
  have hBridge7 : q11EdgeS000G015082E0LogH0 = N3.frac (77404644695164653477126055861656595671836562630104106440516370556479428540360571982263317576035691468171700773987715202717444) (76737200028016564067336877688688511420855599896652932991496724838309617005042591712199378231066387257592705937849809888202795) := rfl
  have hBridge8 : q11EdgeS000G015082E0LogP6 = N3.frac (617424401634688262417888242607784782086638237934967256333366280181468744839342470601892481333824713809705438265080339627212977012909232641) (2147829330184031930297450110548177343168587967834346316444566968348847379156352218309423395383652786368847482300615778869426220136428177159131189761) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (795738992255 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 795738992254 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS000G015082E0LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1895250620031 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1895250620030 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-303772635521 : Int) * 1 < (0 : Int) * 1895250620031 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 303772635520 rfl
  have hBridge16 : q11EdgeS000G015082E0LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS000G015082E0LogY) = N3.frac (303772635521) (1895250620031) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-303772635521) (1895250620031))
  have hInt18 : (1895250620031 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (76737200028016564067336877688688511420855599896652932991496724838309617005042591712199378231066387257592705937849809888202795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (145436225932541263619758452674438511465603000488649930773748863400512099850757113196109053499121254436275733641172907541571822016017186645 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-303772635521 : Int) * (77404644695164653477126055861656595671836562630104106440516370556479428540360571982263317576035691468171700773987715202717444 : Int) * (145436225932541263619758452674438511465603000488649930773748863400512099850757113196109053499121254436275733641172907541571822016017186645 : Int) = (-23513412920616758431789278677835294636286474264516103868040368100087201390925317070687159246673363308448131431463243808006636744960728324 : Int) * 1895250620031 * 76737200028016564067336877688688511420855599896652932991496724838309617005042591712199378231066387257592705937849809888202795 := rfl
  have hBridge22 : (q11EdgeS000G015082E0LogY * q11EdgeS000G015082E0LogH0) = N3.frac (-23513412920616758431789278677835294636286474264516103868040368100087201390925317070687159246673363308448131431463243808006636744960728324) (145436225932541263619758452674438511465603000488649930773748863400512099850757113196109053499121254436275733641172907541571822016017186645) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (145436225932541263619758452674438511465603000488649930773748863400512099850757113196109053499121254436275733641172907541571822016017186645 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (145436225932541263619758452674438511465603000488649930773748863400512099850757113196109053499121254436275733641172907541571822016017186645 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-23513412920616758431789278677835294636286474264516103868040368100087201390925317070687159246673363308448131431463243808006636744960728324 : Int) * (145436225932541263619758452674438511465603000488649930773748863400512099850757113196109053499121254436275733641172907541571822016017186645 : Int) = (-47026825841233516863578557355670589272572948529032207736080736200174402781850634141374318493346726616896262862926487616013273489921456648 : Int) * 1 * 145436225932541263619758452674438511465603000488649930773748863400512099850757113196109053499121254436275733641172907541571822016017186645 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS000G015082E0LogY * q11EdgeS000G015082E0LogH0)) = N3.frac (-47026825841233516863578557355670589272572948529032207736080736200174402781850634141374318493346726616896262862926487616013273489921456648) (145436225932541263619758452674438511465603000488649930773748863400512099850757113196109053499121254436275733641172907541571822016017186645) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1895250620031 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (2147829330184031930297450110548177343168587967834346316444566968348847379156352218309423395383652786368847482300615778869426220136428177159131189761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4070674869752053939231744096274722602937212608200811140539146478204454947650265887443156960710965206487178975893115353235382031902774200170542499547805968702591 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (303772635521 : Int) * (617424401634688262417888242607784782086638237934967256333366280181468744839342470601892481333824713809705438265080339627212977012909232641 : Int) * (4070674869752053939231744096274722602937212608200811140539146478204454947650265887443156960710965206487178975893115353235382031902774200170542499547805968702591 : Int) = (187556637719545674129925967312205829166014767296400484059225053900556870764534930023444342225050230717017785450469816591360260679183827638910289240961 : Int) * 1895250620031 * 2147829330184031930297450110548177343168587967834346316444566968348847379156352218309423395383652786368847482300615778869426220136428177159131189761 := rfl
  have hBridge32 : ((-q11EdgeS000G015082E0LogY) * q11EdgeS000G015082E0LogP6) = N3.frac (187556637719545674129925967312205829166014767296400484059225053900556870764534930023444342225050230717017785450469816591360260679183827638910289240961) (4070674869752053939231744096274722602937212608200811140539146478204454947650265887443156960710965206487178975893115353235382031902774200170542499547805968702591) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1895250620031 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1895250620031 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (3591974912727889938440961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-303772635521 : Int) * (-303772635521 : Int) * (3591974912727889938440961 : Int) = (92277814091374310941441 : Int) * 1895250620031 * 1895250620031 := rfl
  have hBridge37 : (q11EdgeS000G015082E0LogY * q11EdgeS000G015082E0LogY) = N3.frac (92277814091374310941441) (3591974912727889938440961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS000G015082E0LogY ^ 2) = (q11EdgeS000G015082E0LogY * q11EdgeS000G015082E0LogY) := pow_two q11EdgeS000G015082E0LogY
  have hBridge39 : (q11EdgeS000G015082E0LogY ^ 2) = N3.frac (92277814091374310941441) (3591974912727889938440961) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (3591974912727889938440961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (3591974912727889938440961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 3591974912727889938440961 - (92277814091374310941441 : Int) * 1) * (3591974912727889938440961 : Int) = (3499697098636515627499520 : Int) * 1 * 3591974912727889938440961 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS000G015082E0LogY ^ 2)) = N3.frac (3499697098636515627499520) (3591974912727889938440961) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (4070674869752053939231744096274722602937212608200811140539146478204454947650265887443156960710965206487178975893115353235382031902774200170542499547805968702591 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3591974912727889938440961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (3966099256618904685708585179063599873648615682404918852232743789851587329165700616301522861329217566489692840822707223368564991654829859097566724755006024581120 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3499697098636515627499520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (187556637719545674129925967312205829166014767296400484059225053900556870764534930023444342225050230717017785450469816591360260679183827638910289240961 : Int) * 3591974912727889938440961 * (3966099256618904685708585179063599873648615682404918852232743789851587329165700616301522861329217566489692840822707223368564991654829859097566724755006024581120 : Int) = (187556637719545674129925967312205829166014767296400484059225053900556870764534930023444342225050230717017785450469816591360260679183827638910289240961 : Int) * 4070674869752053939231744096274722602937212608200811140539146478204454947650265887443156960710965206487178975893115353235382031902774200170542499547805968702591 * (3499697098636515627499520 : Int) := rfl
  have hBridge50 : (((-q11EdgeS000G015082E0LogY) * q11EdgeS000G015082E0LogP6) / ((1 : Rat) - (q11EdgeS000G015082E0LogY ^ 2))) = N3.frac (187556637719545674129925967312205829166014767296400484059225053900556870764534930023444342225050230717017785450469816591360260679183827638910289240961) (3966099256618904685708585179063599873648615682404918852232743789851587329165700616301522861329217566489692840822707223368564991654829859097566724755006024581120) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (3966099256618904685708585179063599873648615682404918852232743789851587329165700616301522861329217566489692840822707223368564991654829859097566724755006024581120 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (1983049628309452342854292589531799936824307841202459426116371894925793664582850308150761430664608783244846420411353611684282495827414929548783362377503012290560 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (187556637719545674129925967312205829166014767296400484059225053900556870764534930023444342225050230717017785450469816591360260679183827638910289240961 : Int) * (1983049628309452342854292589531799936824307841202459426116371894925793664582850308150761430664608783244846420411353611684282495827414929548783362377503012290560 : Int) = (187556637719545674129925967312205829166014767296400484059225053900556870764534930023444342225050230717017785450469816591360260679183827638910289240961 : Int) * 1 * 3966099256618904685708585179063599873648615682404918852232743789851587329165700616301522861329217566489692840822707223368564991654829859097566724755006024581120 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS000G015082E0LogY) * q11EdgeS000G015082E0LogP6) / ((1 : Rat) - (q11EdgeS000G015082E0LogY ^ 2)))) = N3.frac (187556637719545674129925967312205829166014767296400484059225053900556870764534930023444342225050230717017785450469816591360260679183827638910289240961) (1983049628309452342854292589531799936824307841202459426116371894925793664582850308150761430664608783244846420411353611684282495827414929548783362377503012290560) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge61 : (q11EdgeS000G015082E0LogK : Rat) = (3 : Rat) := by simp only [q11EdgeS000G015082E0LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS000G015082E0LogK : Rat) = N3.frac (3) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (3 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS000G015082E0LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((6216710877 : Int) * 1099511627776 - (795738992255 : Int) * 8589934592) * (1099511627776 : Int) = (1 : Int) * 8589934592 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS000G015082E0LogUp - q11EdgeS000G015082E0LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (795738992255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (795738992255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (795738992255 : Int) = (1 : Int) * 1099511627776 * (795738992255 : Int) := rfl
  have hBridge77 : ((q11EdgeS000G015082E0LogUp - q11EdgeS000G015082E0LogDown) / q11EdgeS000G015082E0LogDown) = N3.frac (1) (795738992255) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (145436225932541263619758452674438511465603000488649930773748863400512099850757113196109053499121254436275733641172907541571822016017186645 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (1983049628309452342854292589531799936824307841202459426116371894925793664582850308150761430664608783244846420411353611684282495827414929548783362377503012290560 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (30538964275965566079956105878789719027094340754517875162192127181857222434575894745521726032234975261970634874334845619937950435742189915051263780613546389274624 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-47026825841233516863578557355670589272572948529032207736080736200174402781850634141374318493346726616896262862926487616013273489921456648 : Int) * 1983049628309452342854292589531799936824307841202459426116371894925793664582850308150761430664608783244846420411353611684282495827414929548783362377503012290560 - (187556637719545674129925967312205829166014767296400484059225053900556870764534930023444342225050230717017785450469816591360260679183827638910289240961 : Int) * 145436225932541263619758452674438511465603000488649930773748863400512099850757113196109053499121254436275733641172907541571822016017186645) * (30538964275965566079956105878789719027094340754517875162192127181857222434575894745521726032234975261970634874334845619937950435742189915051263780613546389274624 : Int) = (-9874778760167351656927603395003799518440071793173819605492139756492171024644282702780562469440709741830221283232686151552380041942663045778382467843654713559337 : Int) * 145436225932541263619758452674438511465603000488649930773748863400512099850757113196109053499121254436275733641172907541571822016017186645 * 1983049628309452342854292589531799936824307841202459426116371894925793664582850308150761430664608783244846420411353611684282495827414929548783362377503012290560 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS000G015082E0LogY * q11EdgeS000G015082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS000G015082E0LogY) * q11EdgeS000G015082E0LogP6) / ((1 : Rat) - (q11EdgeS000G015082E0LogY ^ 2))))) = N3.frac (-9874778760167351656927603395003799518440071793173819605492139756492171024644282702780562469440709741830221283232686151552380041942663045778382467843654713559337) (30538964275965566079956105878789719027094340754517875162192127181857222434575894745521726032234975261970634874334845619937950435742189915051263780613546389274624) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (3 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (2079441541679835928251 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS000G015082E0LogK : Rat) * L2.lo) = N3.frac (2079441541679835928251) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (30538964275965566079956105878789719027094340754517875162192127181857222434575894745521726032234975261970634874334845619937950435742189915051263780613546389274624 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (14562112939818175353982975901980266107127352120646417218299926367691622941291758892784941688649642592416112363021300134629225938674063642049438371950886912000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-9874778760167351656927603395003799518440071793173819605492139756492171024644282702780562469440709741830221283232686151552380041942663045778382467843654713559337 : Int) * 1000000000000000000000 + (2079441541679835928251 : Int) * 30538964275965566079956105878789719027094340754517875162192127181857222434575894745521726032234975261970634874334845619937950435742189915051263780613546389274624) * (14562112939818175353982975901980266107127352120646417218299926367691622941291758892784941688649642592416112363021300134629225938674063642049438371950886912000000000000000000000 : Int) = (25572401139808616381496824918377633836584211170673413848885937457789430999456472896699630680961818186488652206407706753571374151594160040567254157607684547506780114466260622787 : Int) * 30538964275965566079956105878789719027094340754517875162192127181857222434575894745521726032234975261970634874334845619937950435742189915051263780613546389274624 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS000G015082E0LogY * q11EdgeS000G015082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS000G015082E0LogY) * q11EdgeS000G015082E0LogP6) / ((1 : Rat) - (q11EdgeS000G015082E0LogY ^ 2))))) + ((q11EdgeS000G015082E0LogK : Rat) * L2.lo)) = N3.frac (25572401139808616381496824918377633836584211170673413848885937457789430999456472896699630680961818186488652206407706753571374151594160040567254157607684547506780114466260622787) (14562112939818175353982975901980266107127352120646417218299926367691622941291758892784941688649642592416112363021300134629225938674063642049438371950886912000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (145436225932541263619758452674438511465603000488649930773748863400512099850757113196109053499121254436275733641172907541571822016017186645 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1983049628309452342854292589531799936824307841202459426116371894925793664582850308150761430664608783244846420411353611684282495827414929548783362377503012290560 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (152694821379827830399780529393948595135471703772589375810960635909286112172879473727608630161174876309853174371674228099689752178710949575256318903067731946373120 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-47026825841233516863578557355670589272572948529032207736080736200174402781850634141374318493346726616896262862926487616013273489921456648 : Int) * 1983049628309452342854292589531799936824307841202459426116371894925793664582850308150761430664608783244846420411353611684282495827414929548783362377503012290560 + (187556637719545674129925967312205829166014767296400484059225053900556870764534930023444342225050230717017785450469816591360260679183827638910289240961 : Int) * 145436225932541263619758452674438511465603000488649930773748863400512099850757113196109053499121254436275733641172907541571822016017186645) * (152694821379827830399780529393948595135471703772589375810960635909286112172879473727608630161174876309853174371674228099689752178710949575256318903067731946373120 : Int) = (-49373893771953036075827983159010398626120661274302823863815024237340196822535655416164433123593120006493370885742691798389548454643835084297602882826089024688691 : Int) * 145436225932541263619758452674438511465603000488649930773748863400512099850757113196109053499121254436275733641172907541571822016017186645 * 1983049628309452342854292589531799936824307841202459426116371894925793664582850308150761430664608783244846420411353611684282495827414929548783362377503012290560 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS000G015082E0LogY * q11EdgeS000G015082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS000G015082E0LogY) * q11EdgeS000G015082E0LogP6) / ((1 : Rat) - (q11EdgeS000G015082E0LogY ^ 2))))) = N3.frac (-49373893771953036075827983159010398626120661274302823863815024237340196822535655416164433123593120006493370885742691798389548454643835084297602882826089024688691) (152694821379827830399780529393948595135471703772589375810960635909286112172879473727608630161174876309853174371674228099689752178710949575256318903067731946373120) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (152694821379827830399780529393948595135471703772589375810960635909286112172879473727608630161174876309853174371674228099689752178710949575256318903067731946373120 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (795738992255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (152694821379827830399780529393948595135471703772589375810960635909286112172879473727608630161174876309853174371674228099689752178710949575256318903067731946373120 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-49373893771953036075827983159010398626120661274302823863815024237340196822535655416164433123593120006493370885742691798389548454643835084297602882826089024688691 : Int) * 795738992255 + (1 : Int) * 152694821379827830399780529393948595135471703772589375810960635909286112172879473727608630161174876309853174371674228099689752178710949575256318903067731946373120) * (152694821379827830399780529393948595135471703772589375810960635909286112172879473727608630161174876309853174371674228099689752178710949575256318903067731946373120 : Int) = (-49373893771761145490012759301013380370661452936308782750414225986782987628974863100717765363357602540106455510881697486598778902165949827800268629827165874786867 : Int) * 152694821379827830399780529393948595135471703772589375810960635909286112172879473727608630161174876309853174371674228099689752178710949575256318903067731946373120 * 795738992255 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS000G015082E0LogY * q11EdgeS000G015082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS000G015082E0LogY) * q11EdgeS000G015082E0LogP6) / ((1 : Rat) - (q11EdgeS000G015082E0LogY ^ 2))))) + ((q11EdgeS000G015082E0LogUp - q11EdgeS000G015082E0LogDown) / q11EdgeS000G015082E0LogDown)) = N3.frac (-49373893771761145490012759301013380370661452936308782750414225986782987628974863100717765363357602540106455510881697486598778902165949827800268629827165874786867) (152694821379827830399780529393948595135471703772589375810960635909286112172879473727608630161174876309853174371674228099689752178710949575256318903067731946373120) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (3 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (1039720770839917964127 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS000G015082E0LogK : Rat) * L2.hi) = N3.frac (1039720770839917964127) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (152694821379827830399780529393948595135471703772589375810960635909286112172879473727608630161174876309853174371674228099689752178710949575256318903067731946373120 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (14562112939818175353982975901980266107127352120646417218299926367691622941291758892784941688649642592416112363021300134629225938674063642049438371950886912000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-49373893771761145490012759301013380370661452936308782750414225986782987628974863100717765363357602540106455510881697486598778902165949827800268629827165874786867 : Int) * 500000000000000000000 + (1039720770839917964127 : Int) * 152694821379827830399780529393948595135471703772589375810960635909286112172879473727608630161174876309853174371674228099689752178710949575256318903067731946373120) * (14562112939818175353982975901980266107127352120646417218299926367691622941291758892784941688649642592416112363021300134629225938674063642049438371950886912000000000000000000000 : Int) = (25572401142581482897141217135836845254043531965517293649916371866644453012327207332821848366696050573099396377146428400842786126564251677739067451629981504688289795854085939773 : Int) * 152694821379827830399780529393948595135471703772589375810960635909286112172879473727608630161174876309853174371674228099689752178710949575256318903067731946373120 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS000G015082E0LogY * q11EdgeS000G015082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS000G015082E0LogY) * q11EdgeS000G015082E0LogP6) / ((1 : Rat) - (q11EdgeS000G015082E0LogY ^ 2))))) + ((q11EdgeS000G015082E0LogUp - q11EdgeS000G015082E0LogDown) / q11EdgeS000G015082E0LogDown)) + ((q11EdgeS000G015082E0LogK : Rat) * L2.hi)) = N3.frac (25572401142581482897141217135836845254043531965517293649916371866644453012327207332821848366696050573099396377146428400842786126564251677739067451629981504688289795854085939773) (14562112939818175353982975901980266107127352120646417218299926367691622941291758892784941688649642592416112363021300134629225938674063642049438371950886912000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (14562112939818175353982975901980266107127352120646417218299926367691622941291758892784941688649642592416112363021300134629225938674063642049438371950886912000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1930842901684 : Int) * 14562112939818175353982975901980266107127352120646417218299926367691622941291758892784941688649642592416112363021300134629225938674063642049438371950886912000000000000000000000 ≤ (25572401139808616381496824918377633836584211170673413848885937457789430999456472896699630680961818186488652206407706753571374151594160040567254157607684547506780114466260622787 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3160186883089936064046344741746641615508747514748885172553019998218566128848966269345256740455789849038457084775631916158213413133110553745529732083446245305822792385887731712 rfl
  have hInt115 : (25572401139808616381496824918377633836584211170673413848885937457789430999456472896699630680961818186488652206407706753571374151594160040567254157607684547506780114466260622787 : Int) * 1099511627776 < ((1930842901684 : Int)+1) * 14562112939818175353982975901980266107127352120646417218299926367691622941291758892784941688649642592416112363021300134629225938674063642049438371950886912000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11401926056728239289936631160233624491618604605897532045746906369473056812442792623439684948193852743377655278245668218471012525540953088303908639867440666694177207614112268287 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS000G015082E0LogY * q11EdgeS000G015082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS000G015082E0LogY) * q11EdgeS000G015082E0LogP6) / ((1 : Rat) - (q11EdgeS000G015082E0LogY ^ 2))))) + ((q11EdgeS000G015082E0LogK : Rat) * L2.lo))) = N3.frac (1930842901684) 1099511627776 := root129_rdn_cert (1930842901684 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (14562112939818175353982975901980266107127352120646417218299926367691622941291758892784941688649642592416112363021300134629225938674063642049438371950886912000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1930842901894 : Int)-1) * 14562112939818175353982975901980266107127352120646417218299926367691622941291758892784941688649642592416112363021300134629225938674063642049438371950886912000000000000000000000 < (25572401142581482897141217135836845254043531965517293649916371866644453012327207332821848366696050573099396377146428400842786126564251677739067451629981504688289795854085939773 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8477558682822343666368093723893098628052582121907625544453970914482613932228418597953908940917158893706079998082193247914417132919033261425127823441564509136767820405929934847 rfl
  have hInt119 : (25572401142581482897141217135836845254043531965517293649916371866644453012327207332821848366696050573099396377146428400842786126564251677739067451629981504688289795854085939773 : Int) * 1099511627776 ≤ (1930842901894 : Int) * 14562112939818175353982975901980266107127352120646417218299926367691622941291758892784941688649642592416112363021300134629225938674063642049438371950886912000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6084554256995831687614882178087167479074769998738791673845955453209009009063340294831032747732483698710032364939106886714808805755030380624310548509322402863232179594070065152 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS000G015082E0LogY * q11EdgeS000G015082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS000G015082E0LogY) * q11EdgeS000G015082E0LogP6) / ((1 : Rat) - (q11EdgeS000G015082E0LogY ^ 2))))) + ((q11EdgeS000G015082E0LogUp - q11EdgeS000G015082E0LogDown) / q11EdgeS000G015082E0LogDown)) + ((q11EdgeS000G015082E0LogK : Rat) * L2.hi))) = N3.frac (1930842901894) 1099511627776 := root129_rup_cert (1930842901894 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS000G015082E0LogPositive.lo = N3.frac (482710725421) (274877906944) := rfl
  have hBridge122 : q11EdgeS000G015082E0LogPositive.hi = N3.frac (965421450947) (549755813888) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1930842901684 : Int) * 274877906944 = (482710725421 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS000G015082E0LogY * q11EdgeS000G015082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS000G015082E0LogY) * q11EdgeS000G015082E0LogP6) / ((1 : Rat) - (q11EdgeS000G015082E0LogY ^ 2))))) + ((q11EdgeS000G015082E0LogK : Rat) * L2.lo))) = q11EdgeS000G015082E0LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1930842901894 : Int) * 549755813888 = (965421450947 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS000G015082E0LogY * q11EdgeS000G015082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS000G015082E0LogY) * q11EdgeS000G015082E0LogP6) / ((1 : Rat) - (q11EdgeS000G015082E0LogY ^ 2))))) + ((q11EdgeS000G015082E0LogUp - q11EdgeS000G015082E0LogDown) / q11EdgeS000G015082E0LogDown)) + ((q11EdgeS000G015082E0LogK : Rat) * L2.hi))) = q11EdgeS000G015082E0LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS000G015082E0LogValue : QI := ⟨((482710725421 : Rat) / 274877906944), ((965421450947 : Rat) / 549755813888)⟩
theorem q11EdgeS000G015082E0LogValue_exact : logI q11EdgeS000G015082E0LogArgument = q11EdgeS000G015082E0LogValue := by
  refine q11LogI082_exact q11EdgeS000G015082E0LogArgument q11EdgeS000G015082E0LogK q11EdgeS000G015082E0LogPositive q11EdgeS000G015082E0LogValue q11EdgeS000G015082E0LogK_exact q11EdgeS000G015082E0LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G015082E0LogArgument = N3.frac (144785000434419672082696690715391694130902241) (25007067809707036093241710360074456025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (25007067809707036093241710360074456025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25007067809707036093241710360074456024999999 rfl
  have hInt7 : (0 : Int) * 25007067809707036093241710360074456025000000 < (144785000434419672082696690715391694130902241 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 144785000434419672082696690715391694130902240 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS000G015082E0LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G015082E0LogPositive.lo = N3.frac (482710725421) (274877906944) := rfl
  have hBridge10 : q11EdgeS000G015082E0LogPositive.hi = N3.frac (965421450947) (549755813888) := rfl
  have hBridge11 : q11EdgeS000G015082E0LogValue.lo = N3.frac (482710725421) (274877906944) := rfl
  have hBridge12 : q11EdgeS000G015082E0LogValue.hi = N3.frac (965421450947) (549755813888) := rfl
  have hInt13 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (482710725421 : Int) * 274877906944 = (482710725421 : Int) * 274877906944 := rfl
  have hBridge16 : q11EdgeS000G015082E0LogPositive.lo = q11EdgeS000G015082E0LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (965421450947 : Int) * 549755813888 = (965421450947 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS000G015082E0LogPositive.hi = q11EdgeS000G015082E0LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS000G015082E0AtanMagnitude : Rat := ((12031893849000220793329 : Rat) / 136128030950000000000)
def q11EdgeS000G015082E0AtanReduced : Rat := ((136128030950000000000 : Rat) / 12031893849000220793329)
def q11EdgeS000G015082E0AtanRatio : Rat := ((136128030950000000000 : Rat) / 12031893849000220793329)
def q11EdgeS000G015082E0AtanDown : Rat := ((6219899991 : Rat) / 549755813888)
def q11EdgeS000G015082E0AtanUp : Rat := ((12439799983 : Rat) / 1099511627776)
def q11EdgeS000G015082E0AtanIndex : Nat := 0
theorem q11EdgeS000G015082E0AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS000G015082E0AtanArgument = q11EdgeS000G015082E0AtanMagnitude := by
  have hBridge1 : q11EdgeS000G015082E0AtanArgument = N3.frac (12031893849000220793329) (136128030950000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (136128030950000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 136128030949999999999 rfl
  have hInt5 : (0 : Int) * 136128030950000000000 ≤ (12031893849000220793329 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 12031893849000220793329 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS000G015082E0AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS000G015082E0AtanMagnitude = N3.frac (12031893849000220793329) (136128030950000000000) := rfl
  have hInt8 : (136128030950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (136128030950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (12031893849000220793329 : Int) * 136128030950000000000 = (12031893849000220793329 : Int) * 136128030950000000000 := rfl
  have hBridge11 : q11EdgeS000G015082E0AtanArgument = q11EdgeS000G015082E0AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS000G015082E0AtanReduced_exact : q11AtanPArg082 q11EdgeS000G015082E0AtanMagnitude = q11EdgeS000G015082E0AtanReduced := by
  have hBridge1 : q11EdgeS000G015082E0AtanMagnitude = N3.frac (12031893849000220793329) (136128030950000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (136128030950000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 136128030949999999999 rfl
  have hInt5 : (1 : Int) * 136128030950000000000 < (12031893849000220793329 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11895765818050220793328 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS000G015082E0AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (136128030950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (12031893849000220793329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (12031893849000220793329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 136128030950000000000 * (12031893849000220793329 : Int) = (136128030950000000000 : Int) * 1 * (12031893849000220793329 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS000G015082E0AtanMagnitude) = N3.frac (136128030950000000000) (12031893849000220793329) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS000G015082E0AtanReduced = N3.frac (136128030950000000000) (12031893849000220793329) := rfl
  have hInt14 : (12031893849000220793329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (12031893849000220793329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (136128030950000000000 : Int) * 12031893849000220793329 = (136128030950000000000 : Int) * 12031893849000220793329 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS000G015082E0AtanMagnitude) = q11EdgeS000G015082E0AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS000G015082E0AtanIndex_exact : atIdx q11EdgeS000G015082E0AtanReduced = q11EdgeS000G015082E0AtanIndex := by
  have hBridge1 : q11EdgeS000G015082E0AtanReduced = N3.frac (136128030950000000000) (12031893849000220793329) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (12031893849000220793329 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12031893849000220793328 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (136128030950000000000 : Int) * 8 < (1 : Int) * 12031893849000220793329 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10942869601400220793328 rfl
  have hBridge13 : q11EdgeS000G015082E0AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS000G015082E0AtanIndex]
theorem q11EdgeS000G015082E0AtanRatio_exact : (q11EdgeS000G015082E0AtanReduced - (q11EdgeS000G015082E0AtanIndex : Rat) / 4) / (1 + q11EdgeS000G015082E0AtanReduced * ((q11EdgeS000G015082E0AtanIndex : Rat) / 4)) = q11EdgeS000G015082E0AtanRatio := by
  have hBridge1 : q11EdgeS000G015082E0AtanReduced = N3.frac (136128030950000000000) (12031893849000220793329) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS000G015082E0AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS000G015082E0AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS000G015082E0AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS000G015082E0AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (12031893849000220793329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (12031893849000220793329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((136128030950000000000 : Int) * 1 - (0 : Int) * 12031893849000220793329) * (12031893849000220793329 : Int) = (136128030950000000000 : Int) * 12031893849000220793329 * 1 := rfl
  have hBridge16 : (q11EdgeS000G015082E0AtanReduced - ((q11EdgeS000G015082E0AtanIndex : Rat) / (4 : Rat))) = N3.frac (136128030950000000000) (12031893849000220793329) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (12031893849000220793329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (136128030950000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 12031893849000220793329 * 1 := rfl
  have hBridge22 : (q11EdgeS000G015082E0AtanReduced * ((q11EdgeS000G015082E0AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS000G015082E0AtanReduced * ((q11EdgeS000G015082E0AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (12031893849000220793329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (12031893849000220793329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (136128030950000000000 : Int) * 1 * (12031893849000220793329 : Int) = (136128030950000000000 : Int) * 12031893849000220793329 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS000G015082E0AtanReduced - ((q11EdgeS000G015082E0AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G015082E0AtanReduced * ((q11EdgeS000G015082E0AtanIndex : Rat) / (4 : Rat))))) = N3.frac (136128030950000000000) (12031893849000220793329) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS000G015082E0AtanRatio = N3.frac (136128030950000000000) (12031893849000220793329) := rfl
  have hInt35 : (12031893849000220793329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (12031893849000220793329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (136128030950000000000 : Int) * 12031893849000220793329 = (136128030950000000000 : Int) * 12031893849000220793329 := rfl
  have hBridge38 : ((q11EdgeS000G015082E0AtanReduced - ((q11EdgeS000G015082E0AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G015082E0AtanReduced * ((q11EdgeS000G015082E0AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS000G015082E0AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS000G015082E0AtanDown_exact : rdn q11EdgeS000G015082E0AtanRatio = q11EdgeS000G015082E0AtanDown := by
  have hBridge1 : q11EdgeS000G015082E0AtanRatio = N3.frac (136128030950000000000) (12031893849000220793329) := rfl
  have hInt2 : 0 < (12031893849000220793329 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (12439799982 : Int) * 12031893849000220793329 ≤ (136128030950000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9557350324349880079922 rfl
  have hInt4 : (136128030950000000000 : Int) * 1099511627776 < ((12439799982 : Int)+1) * 12031893849000220793329 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2474543524650340713406 rfl
  have hBridge5 : (rdn q11EdgeS000G015082E0AtanRatio) = N3.frac (12439799982) 1099511627776 := root129_rdn_cert (12439799982 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G015082E0AtanDown = N3.frac (6219899991) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (12439799982 : Int) * 549755813888 = (6219899991 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS000G015082E0AtanRatio) = q11EdgeS000G015082E0AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS000G015082E0AtanUp_exact : rup q11EdgeS000G015082E0AtanRatio = q11EdgeS000G015082E0AtanUp := by
  have hBridge1 : q11EdgeS000G015082E0AtanRatio = N3.frac (136128030950000000000) (12031893849000220793329) := rfl
  have hInt2 : 0 < (12031893849000220793329 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((12439799983 : Int)-1) * 12031893849000220793329 < (136128030950000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9557350324349880079921 rfl
  have hInt4 : (136128030950000000000 : Int) * 1099511627776 ≤ (12439799983 : Int) * 12031893849000220793329 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2474543524650340713407 rfl
  have hBridge5 : (rup q11EdgeS000G015082E0AtanRatio) = N3.frac (12439799983) 1099511627776 := root129_rup_cert (12439799983 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G015082E0AtanUp = N3.frac (12439799983) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (12439799983 : Int) * 1099511627776 = (12439799983 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS000G015082E0AtanRatio) = q11EdgeS000G015082E0AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS000G015082E0AtanH0 : Rat := ((970824010630725814391476485467871111523209495078977602787150365673881380797978904354032213812141324171342240145720239213 : Rat) / (385 * 2 ^ 390))
def q11EdgeS000G015082E0AtanH1 : Rat := ((3212077559538308869432747138388585677557694183906844652684964482024491123637071732126022154041001 : Rat) / (1155 * 2 ^ 312))
def q11EdgeS000G015082E0AtanH2 : Rat := ((2125543533297880969888674416803280052570098889967840449496849113484369613 : Rat) / (385 * 2 ^ 234))
def q11EdgeS000G015082E0AtanH3 : Rat := ((1004682350518888806284273103601116029596279424231 : Rat) / (77 * 2 ^ 156))
def q11EdgeS000G015082E0AtanH4 : Rat := ((3324197819537147854241255 : Rat) / (99 * 2 ^ 78))
def q11EdgeS000G015082E0AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G015082E0AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G015082E0AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G015082E0AtanP1 : Rat := ((38687155898041800081 : Rat) / (1 * 2 ^ 78))
def q11EdgeS000G015082E0AtanP2 : Rat := ((1496696031479390438904393802722771606561 : Rat) / (1 * 2 ^ 156))
def q11EdgeS000G015082E0AtanP3 : Rat := ((57902912701823655499253144433297751229883036520476749931441 : Rat) / (1 * 2 ^ 234))
def q11EdgeS000G015082E0AtanP4 : Rat := ((2240099010646156495644923578905285840960122815271838454429100665094768978246721 : Rat) / (1 * 2 ^ 312))
def q11EdgeS000G015082E0AtanP5 : Rat := ((86663059651917054381613545753261531458313356195128555787018296902870865622283181250277458175784401 : Rat) / (1 * 2 ^ 390))
def q11EdgeS000G015082E0AtanP6 : Rat := ((3352747299355011220339585194023417560617183637285684092296305162297126125650500267048426132582945088947768998200336481 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS000G015082E0AtanH6_exact : hsum (-q11EdgeS000G015082E0AtanDown ^ 2) 6 0 = q11EdgeS000G015082E0AtanH6 := by
  have hBridge1 : q11EdgeS000G015082E0AtanDown = N3.frac (6219899991) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (6219899991 : Int) * (6219899991 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (38687155898041800081 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G015082E0AtanDown * q11EdgeS000G015082E0AtanDown) = N3.frac (38687155898041800081) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G015082E0AtanDown ^ 2) = (q11EdgeS000G015082E0AtanDown * q11EdgeS000G015082E0AtanDown) := pow_two q11EdgeS000G015082E0AtanDown
  have hBridge8 : (q11EdgeS000G015082E0AtanDown ^ 2) = N3.frac (38687155898041800081) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G015082E0AtanDown ^ 2)) = N3.frac (-38687155898041800081) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (38687155898041800081) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G015082E0AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS000G015082E0AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS000G015082E0AtanH5_exact : hsum (-q11EdgeS000G015082E0AtanDown ^ 2) 5 1 = q11EdgeS000G015082E0AtanH5 := by
  have hBridge1 : q11EdgeS000G015082E0AtanDown = N3.frac (6219899991) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (6219899991 : Int) * (6219899991 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (38687155898041800081 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G015082E0AtanDown * q11EdgeS000G015082E0AtanDown) = N3.frac (38687155898041800081) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G015082E0AtanDown ^ 2) = (q11EdgeS000G015082E0AtanDown * q11EdgeS000G015082E0AtanDown) := pow_two q11EdgeS000G015082E0AtanDown
  have hBridge8 : (q11EdgeS000G015082E0AtanDown ^ 2) = N3.frac (38687155898041800081) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G015082E0AtanDown ^ 2)) = N3.frac (-38687155898041800081) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (38687155898041800081) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G015082E0AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G015082E0AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-38687155898041800081 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS000G015082E0AtanDown ^ 2)) * q11EdgeS000G015082E0AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G015082E0AtanDown ^ 2)) * q11EdgeS000G015082E0AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G015082E0AtanDown ^ 2)) * q11EdgeS000G015082E0AtanH6)) = q11EdgeS000G015082E0AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G015082E0AtanDown ^ 2) 5 0 q11EdgeS000G015082E0AtanH6 q11EdgeS000G015082E0AtanH5 q11EdgeS000G015082E0AtanH6_exact hBridge33
private theorem root158SharedFracBridge_686e01020268c40c : q11EdgeS000G015082E0AtanH4 = N3.frac (3324197819537147854241255) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS000G015082E0AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G015082E0AtanH4_exact : hsum (-q11EdgeS000G015082E0AtanDown ^ 2) 4 2 = q11EdgeS000G015082E0AtanH4 := by
  have hBridge1 : q11EdgeS000G015082E0AtanDown = N3.frac (6219899991) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (6219899991 : Int) * (6219899991 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (38687155898041800081 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G015082E0AtanDown * q11EdgeS000G015082E0AtanDown) = N3.frac (38687155898041800081) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G015082E0AtanDown ^ 2) = (q11EdgeS000G015082E0AtanDown * q11EdgeS000G015082E0AtanDown) := pow_two q11EdgeS000G015082E0AtanDown
  have hBridge8 : (q11EdgeS000G015082E0AtanDown ^ 2) = N3.frac (38687155898041800081) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G015082E0AtanDown ^ 2)) = N3.frac (-38687155898041800081) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (38687155898041800081) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G015082E0AtanH4 = N3.frac (3324197819537147854241255) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_686e01020268c40c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G015082E0AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-38687155898041800081 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-38687155898041800081 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS000G015082E0AtanDown ^ 2)) * q11EdgeS000G015082E0AtanH5) = N3.frac (-38687155898041800081) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-38687155898041800081 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3324197819537147854241255 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G015082E0AtanDown ^ 2)) * q11EdgeS000G015082E0AtanH5)) = N3.frac (3324197819537147854241255) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3324197819537147854241255 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3324197819537147854241255 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G015082E0AtanDown ^ 2)) * q11EdgeS000G015082E0AtanH5)) = q11EdgeS000G015082E0AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G015082E0AtanDown ^ 2) 4 1 q11EdgeS000G015082E0AtanH5 q11EdgeS000G015082E0AtanH4 q11EdgeS000G015082E0AtanH5_exact hBridge33
private theorem root158SharedFracBridge_3bb3c5fbcfa492e1 : q11EdgeS000G015082E0AtanH3 = N3.frac (1004682350518888806284273103601116029596279424231) (((77 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS000G015082E0AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G015082E0AtanH3_exact : hsum (-q11EdgeS000G015082E0AtanDown ^ 2) 3 3 = q11EdgeS000G015082E0AtanH3 := by
  have hBridge1 : q11EdgeS000G015082E0AtanDown = N3.frac (6219899991) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (6219899991 : Int) * (6219899991 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (38687155898041800081 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G015082E0AtanDown * q11EdgeS000G015082E0AtanDown) = N3.frac (38687155898041800081) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G015082E0AtanDown ^ 2) = (q11EdgeS000G015082E0AtanDown * q11EdgeS000G015082E0AtanDown) := pow_two q11EdgeS000G015082E0AtanDown
  have hBridge8 : (q11EdgeS000G015082E0AtanDown ^ 2) = N3.frac (38687155898041800081) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G015082E0AtanDown ^ 2)) = N3.frac (-38687155898041800081) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (38687155898041800081) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G015082E0AtanH3 = N3.frac (1004682350518888806284273103601116029596279424231) (((77 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_3bb3c5fbcfa492e1
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G015082E0AtanH4 = N3.frac (3324197819537147854241255) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_686e01020268c40c
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-38687155898041800081 : Int) * (3324197819537147854241255 : Int) * (((11 * 2 ^ 156 : Nat) : Int) : Int) = (-14289306586707140108602698761220916739171295 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G015082E0AtanDown ^ 2)) * q11EdgeS000G015082E0AtanH4) = N3.frac (-14289306586707140108602698761220916739171295) (((11 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 156 : Nat) : Int) + (-14289306586707140108602698761220916739171295 : Int) * 7) * (((77 * 2 ^ 156 : Nat) : Int) : Int) = (1004682350518888806284273103601116029596279424231 : Int) * 7 * ((11 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G015082E0AtanDown ^ 2)) * q11EdgeS000G015082E0AtanH4)) = N3.frac (1004682350518888806284273103601116029596279424231) (((77 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (1004682350518888806284273103601116029596279424231 : Int) * ((77 * 2 ^ 156 : Nat) : Int) = (1004682350518888806284273103601116029596279424231 : Int) * ((77 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G015082E0AtanDown ^ 2)) * q11EdgeS000G015082E0AtanH4)) = q11EdgeS000G015082E0AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G015082E0AtanDown ^ 2) 3 2 q11EdgeS000G015082E0AtanH4 q11EdgeS000G015082E0AtanH3 q11EdgeS000G015082E0AtanH4_exact hBridge33
private theorem root158SharedFracBridge_a32234f204031105 : q11EdgeS000G015082E0AtanH2 = N3.frac (2125543533297880969888674416803280052570098889967840449496849113484369613) (((385 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS000G015082E0AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G015082E0AtanH2_exact : hsum (-q11EdgeS000G015082E0AtanDown ^ 2) 2 4 = q11EdgeS000G015082E0AtanH2 := by
  have hBridge1 : q11EdgeS000G015082E0AtanDown = N3.frac (6219899991) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (6219899991 : Int) * (6219899991 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (38687155898041800081 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G015082E0AtanDown * q11EdgeS000G015082E0AtanDown) = N3.frac (38687155898041800081) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G015082E0AtanDown ^ 2) = (q11EdgeS000G015082E0AtanDown * q11EdgeS000G015082E0AtanDown) := pow_two q11EdgeS000G015082E0AtanDown
  have hBridge8 : (q11EdgeS000G015082E0AtanDown ^ 2) = N3.frac (38687155898041800081) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G015082E0AtanDown ^ 2)) = N3.frac (-38687155898041800081) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (38687155898041800081) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G015082E0AtanH2 = N3.frac (2125543533297880969888674416803280052570098889967840449496849113484369613) (((385 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_a32234f204031105
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G015082E0AtanH3 = N3.frac (1004682350518888806284273103601116029596279424231) (((77 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_3bb3c5fbcfa492e1
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-38687155898041800081 : Int) * (1004682350518888806284273103601116029596279424231 : Int) * (((77 * 2 ^ 234 : Nat) : Int) : Int) = (-38868302722535328246077755608757356968534692127721898641669489162711 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((77 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G015082E0AtanDown ^ 2)) * q11EdgeS000G015082E0AtanH3) = N3.frac (-38868302722535328246077755608757356968534692127721898641669489162711) (((77 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 234 : Nat) : Int) + (-38868302722535328246077755608757356968534692127721898641669489162711 : Int) * 5) * (((385 * 2 ^ 234 : Nat) : Int) : Int) = (2125543533297880969888674416803280052570098889967840449496849113484369613 : Int) * 5 * ((77 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G015082E0AtanDown ^ 2)) * q11EdgeS000G015082E0AtanH3)) = N3.frac (2125543533297880969888674416803280052570098889967840449496849113484369613) (((385 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (2125543533297880969888674416803280052570098889967840449496849113484369613 : Int) * ((385 * 2 ^ 234 : Nat) : Int) = (2125543533297880969888674416803280052570098889967840449496849113484369613 : Int) * ((385 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G015082E0AtanDown ^ 2)) * q11EdgeS000G015082E0AtanH3)) = q11EdgeS000G015082E0AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G015082E0AtanDown ^ 2) 2 3 q11EdgeS000G015082E0AtanH3 q11EdgeS000G015082E0AtanH2 q11EdgeS000G015082E0AtanH3_exact hBridge33
private theorem root158SharedFracBridge_c8a674684485bbd1 : q11EdgeS000G015082E0AtanH1 = N3.frac (3212077559538308869432747138388585677557694183906844652684964482024491123637071732126022154041001) (((1155 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS000G015082E0AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G015082E0AtanH1_exact : hsum (-q11EdgeS000G015082E0AtanDown ^ 2) 1 5 = q11EdgeS000G015082E0AtanH1 := by
  have hBridge1 : q11EdgeS000G015082E0AtanDown = N3.frac (6219899991) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (6219899991 : Int) * (6219899991 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (38687155898041800081 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G015082E0AtanDown * q11EdgeS000G015082E0AtanDown) = N3.frac (38687155898041800081) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G015082E0AtanDown ^ 2) = (q11EdgeS000G015082E0AtanDown * q11EdgeS000G015082E0AtanDown) := pow_two q11EdgeS000G015082E0AtanDown
  have hBridge8 : (q11EdgeS000G015082E0AtanDown ^ 2) = N3.frac (38687155898041800081) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G015082E0AtanDown ^ 2)) = N3.frac (-38687155898041800081) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (38687155898041800081) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G015082E0AtanH1 = N3.frac (3212077559538308869432747138388585677557694183906844652684964482024491123637071732126022154041001) (((1155 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_c8a674684485bbd1
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G015082E0AtanH2 = N3.frac (2125543533297880969888674416803280052570098889967840449496849113484369613) (((385 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_a32234f204031105
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-38687155898041800081 : Int) * (2125543533297880969888674416803280052570098889967840449496849113484369613 : Int) * (((385 * 2 ^ 312 : Nat) : Int) : Int) = (-82231234040769723046991468489102431343138056196725706067853663131336945906573352316057338653 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((385 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G015082E0AtanDown ^ 2)) * q11EdgeS000G015082E0AtanH2) = N3.frac (-82231234040769723046991468489102431343138056196725706067853663131336945906573352316057338653) (((385 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 312 : Nat) : Int) + (-82231234040769723046991468489102431343138056196725706067853663131336945906573352316057338653 : Int) * 3) * (((1155 * 2 ^ 312 : Nat) : Int) : Int) = (3212077559538308869432747138388585677557694183906844652684964482024491123637071732126022154041001 : Int) * 3 * ((385 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G015082E0AtanDown ^ 2)) * q11EdgeS000G015082E0AtanH2)) = N3.frac (3212077559538308869432747138388585677557694183906844652684964482024491123637071732126022154041001) (((1155 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (3212077559538308869432747138388585677557694183906844652684964482024491123637071732126022154041001 : Int) * ((1155 * 2 ^ 312 : Nat) : Int) = (3212077559538308869432747138388585677557694183906844652684964482024491123637071732126022154041001 : Int) * ((1155 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G015082E0AtanDown ^ 2)) * q11EdgeS000G015082E0AtanH2)) = q11EdgeS000G015082E0AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G015082E0AtanDown ^ 2) 1 4 q11EdgeS000G015082E0AtanH2 q11EdgeS000G015082E0AtanH1 q11EdgeS000G015082E0AtanH2_exact hBridge33
private theorem root158SharedFracBridge_810ba3c30414758c : q11EdgeS000G015082E0AtanH0 = N3.frac (970824010630725814391476485467871111523209495078977602787150365673881380797978904354032213812141324171342240145720239213) (((385 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS000G015082E0AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G015082E0AtanH0_exact : hsum (-q11EdgeS000G015082E0AtanDown ^ 2) 0 6 = q11EdgeS000G015082E0AtanH0 := by
  have hBridge1 : q11EdgeS000G015082E0AtanDown = N3.frac (6219899991) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (6219899991 : Int) * (6219899991 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (38687155898041800081 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G015082E0AtanDown * q11EdgeS000G015082E0AtanDown) = N3.frac (38687155898041800081) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G015082E0AtanDown ^ 2) = (q11EdgeS000G015082E0AtanDown * q11EdgeS000G015082E0AtanDown) := pow_two q11EdgeS000G015082E0AtanDown
  have hBridge8 : (q11EdgeS000G015082E0AtanDown ^ 2) = N3.frac (38687155898041800081) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G015082E0AtanDown ^ 2)) = N3.frac (-38687155898041800081) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (38687155898041800081) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G015082E0AtanH0 = N3.frac (970824010630725814391476485467871111523209495078977602787150365673881380797978904354032213812141324171342240145720239213) (((385 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_810ba3c30414758c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G015082E0AtanH1 = N3.frac (3212077559538308869432747138388585677557694183906844652684964482024491123637071732126022154041001) (((1155 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_c8a674684485bbd1
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-38687155898041800081 : Int) * (3212077559538308869432747138388585677557694183906844652684964482024491123637071732126022154041001 : Int) * (((385 * 2 ^ 390 : Nat) : Int) : Int) = (-41422048434153399079062599667532633955280545291003111095583806733203651712365111215306708222997218133073535439707027 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1155 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G015082E0AtanDown ^ 2)) * q11EdgeS000G015082E0AtanH1) = N3.frac (-41422048434153399079062599667532633955280545291003111095583806733203651712365111215306708222997218133073535439707027) (((385 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 390 : Nat) : Int) + (-41422048434153399079062599667532633955280545291003111095583806733203651712365111215306708222997218133073535439707027 : Int) * 1) * (((385 * 2 ^ 390 : Nat) : Int) : Int) = (970824010630725814391476485467871111523209495078977602787150365673881380797978904354032213812141324171342240145720239213 : Int) * 1 * ((385 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G015082E0AtanDown ^ 2)) * q11EdgeS000G015082E0AtanH1)) = N3.frac (970824010630725814391476485467871111523209495078977602787150365673881380797978904354032213812141324171342240145720239213) (((385 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (970824010630725814391476485467871111523209495078977602787150365673881380797978904354032213812141324171342240145720239213 : Int) * ((385 * 2 ^ 390 : Nat) : Int) = (970824010630725814391476485467871111523209495078977602787150365673881380797978904354032213812141324171342240145720239213 : Int) * ((385 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G015082E0AtanDown ^ 2)) * q11EdgeS000G015082E0AtanH1)) = q11EdgeS000G015082E0AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G015082E0AtanDown ^ 2) 0 5 q11EdgeS000G015082E0AtanH1 q11EdgeS000G015082E0AtanH0 q11EdgeS000G015082E0AtanH1_exact hBridge33
theorem q11EdgeS000G015082E0AtanP0_exact : (q11EdgeS000G015082E0AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS000G015082E0AtanP0 := by
  have hBridge1 : q11EdgeS000G015082E0AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G015082E0AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_4edcc7323b8be766 : q11EdgeS000G015082E0AtanP1 = N3.frac (38687155898041800081) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS000G015082E0AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G015082E0AtanP1_exact : (q11EdgeS000G015082E0AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS000G015082E0AtanP1 := by
  have hBridge1 : q11EdgeS000G015082E0AtanP1 = N3.frac (38687155898041800081) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_4edcc7323b8be766
  have hBridge2 : q11EdgeS000G015082E0AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G015082E0AtanDown = N3.frac (6219899991) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (6219899991 : Int) * (6219899991 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (38687155898041800081 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G015082E0AtanDown * q11EdgeS000G015082E0AtanDown) = N3.frac (38687155898041800081) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G015082E0AtanDown ^ 2) = (q11EdgeS000G015082E0AtanDown * q11EdgeS000G015082E0AtanDown) := pow_two q11EdgeS000G015082E0AtanDown
  have hBridge10 : (q11EdgeS000G015082E0AtanDown ^ 2) = N3.frac (38687155898041800081) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (38687155898041800081 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (38687155898041800081 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G015082E0AtanP0 * (q11EdgeS000G015082E0AtanDown ^ 2)) = N3.frac (38687155898041800081) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (38687155898041800081 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (38687155898041800081 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G015082E0AtanP0 * (q11EdgeS000G015082E0AtanDown ^ 2)) = q11EdgeS000G015082E0AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G015082E0AtanDown ^ 2) 0 q11EdgeS000G015082E0AtanP0 q11EdgeS000G015082E0AtanP1 q11EdgeS000G015082E0AtanP0_exact hBridge19
private theorem root158SharedFracBridge_b44bf73d858672ae : q11EdgeS000G015082E0AtanP2 = N3.frac (1496696031479390438904393802722771606561) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS000G015082E0AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G015082E0AtanP2_exact : (q11EdgeS000G015082E0AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS000G015082E0AtanP2 := by
  have hBridge1 : q11EdgeS000G015082E0AtanP2 = N3.frac (1496696031479390438904393802722771606561) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_b44bf73d858672ae
  have hBridge2 : q11EdgeS000G015082E0AtanP1 = N3.frac (38687155898041800081) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_4edcc7323b8be766
  have hBridge3 : q11EdgeS000G015082E0AtanDown = N3.frac (6219899991) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (6219899991 : Int) * (6219899991 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (38687155898041800081 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G015082E0AtanDown * q11EdgeS000G015082E0AtanDown) = N3.frac (38687155898041800081) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G015082E0AtanDown ^ 2) = (q11EdgeS000G015082E0AtanDown * q11EdgeS000G015082E0AtanDown) := pow_two q11EdgeS000G015082E0AtanDown
  have hBridge10 : (q11EdgeS000G015082E0AtanDown ^ 2) = N3.frac (38687155898041800081) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (38687155898041800081 : Int) * (38687155898041800081 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (1496696031479390438904393802722771606561 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G015082E0AtanP1 * (q11EdgeS000G015082E0AtanDown ^ 2)) = N3.frac (1496696031479390438904393802722771606561) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1496696031479390438904393802722771606561 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (1496696031479390438904393802722771606561 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G015082E0AtanP1 * (q11EdgeS000G015082E0AtanDown ^ 2)) = q11EdgeS000G015082E0AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G015082E0AtanDown ^ 2) 1 q11EdgeS000G015082E0AtanP1 q11EdgeS000G015082E0AtanP2 q11EdgeS000G015082E0AtanP1_exact hBridge19
private theorem root158SharedFracBridge_aaa295afcd325972 : q11EdgeS000G015082E0AtanP3 = N3.frac (57902912701823655499253144433297751229883036520476749931441) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS000G015082E0AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G015082E0AtanP3_exact : (q11EdgeS000G015082E0AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS000G015082E0AtanP3 := by
  have hBridge1 : q11EdgeS000G015082E0AtanP3 = N3.frac (57902912701823655499253144433297751229883036520476749931441) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_aaa295afcd325972
  have hBridge2 : q11EdgeS000G015082E0AtanP2 = N3.frac (1496696031479390438904393802722771606561) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_b44bf73d858672ae
  have hBridge3 : q11EdgeS000G015082E0AtanDown = N3.frac (6219899991) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (6219899991 : Int) * (6219899991 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (38687155898041800081 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G015082E0AtanDown * q11EdgeS000G015082E0AtanDown) = N3.frac (38687155898041800081) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G015082E0AtanDown ^ 2) = (q11EdgeS000G015082E0AtanDown * q11EdgeS000G015082E0AtanDown) := pow_two q11EdgeS000G015082E0AtanDown
  have hBridge10 : (q11EdgeS000G015082E0AtanDown ^ 2) = N3.frac (38687155898041800081) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1496696031479390438904393802722771606561 : Int) * (38687155898041800081 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (57902912701823655499253144433297751229883036520476749931441 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G015082E0AtanP2 * (q11EdgeS000G015082E0AtanDown ^ 2)) = N3.frac (57902912701823655499253144433297751229883036520476749931441) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (57902912701823655499253144433297751229883036520476749931441 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (57902912701823655499253144433297751229883036520476749931441 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G015082E0AtanP2 * (q11EdgeS000G015082E0AtanDown ^ 2)) = q11EdgeS000G015082E0AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G015082E0AtanDown ^ 2) 2 q11EdgeS000G015082E0AtanP2 q11EdgeS000G015082E0AtanP3 q11EdgeS000G015082E0AtanP2_exact hBridge19
private theorem root158SharedFracBridge_e73ba0936a5ee673 : q11EdgeS000G015082E0AtanP4 = N3.frac (2240099010646156495644923578905285840960122815271838454429100665094768978246721) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS000G015082E0AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G015082E0AtanP4_exact : (q11EdgeS000G015082E0AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS000G015082E0AtanP4 := by
  have hBridge1 : q11EdgeS000G015082E0AtanP4 = N3.frac (2240099010646156495644923578905285840960122815271838454429100665094768978246721) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_e73ba0936a5ee673
  have hBridge2 : q11EdgeS000G015082E0AtanP3 = N3.frac (57902912701823655499253144433297751229883036520476749931441) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_aaa295afcd325972
  have hBridge3 : q11EdgeS000G015082E0AtanDown = N3.frac (6219899991) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (6219899991 : Int) * (6219899991 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (38687155898041800081 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G015082E0AtanDown * q11EdgeS000G015082E0AtanDown) = N3.frac (38687155898041800081) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G015082E0AtanDown ^ 2) = (q11EdgeS000G015082E0AtanDown * q11EdgeS000G015082E0AtanDown) := pow_two q11EdgeS000G015082E0AtanDown
  have hBridge10 : (q11EdgeS000G015082E0AtanDown ^ 2) = N3.frac (38687155898041800081) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (57902912701823655499253144433297751229883036520476749931441 : Int) * (38687155898041800081 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (2240099010646156495644923578905285840960122815271838454429100665094768978246721 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G015082E0AtanP3 * (q11EdgeS000G015082E0AtanDown ^ 2)) = N3.frac (2240099010646156495644923578905285840960122815271838454429100665094768978246721) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2240099010646156495644923578905285840960122815271838454429100665094768978246721 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (2240099010646156495644923578905285840960122815271838454429100665094768978246721 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G015082E0AtanP3 * (q11EdgeS000G015082E0AtanDown ^ 2)) = q11EdgeS000G015082E0AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G015082E0AtanDown ^ 2) 3 q11EdgeS000G015082E0AtanP3 q11EdgeS000G015082E0AtanP4 q11EdgeS000G015082E0AtanP3_exact hBridge19
private theorem root158SharedFracBridge_22faf742daa2e192 : q11EdgeS000G015082E0AtanP5 = N3.frac (86663059651917054381613545753261531458313356195128555787018296902870865622283181250277458175784401) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS000G015082E0AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G015082E0AtanP5_exact : (q11EdgeS000G015082E0AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS000G015082E0AtanP5 := by
  have hBridge1 : q11EdgeS000G015082E0AtanP5 = N3.frac (86663059651917054381613545753261531458313356195128555787018296902870865622283181250277458175784401) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_22faf742daa2e192
  have hBridge2 : q11EdgeS000G015082E0AtanP4 = N3.frac (2240099010646156495644923578905285840960122815271838454429100665094768978246721) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_e73ba0936a5ee673
  have hBridge3 : q11EdgeS000G015082E0AtanDown = N3.frac (6219899991) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (6219899991 : Int) * (6219899991 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (38687155898041800081 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G015082E0AtanDown * q11EdgeS000G015082E0AtanDown) = N3.frac (38687155898041800081) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G015082E0AtanDown ^ 2) = (q11EdgeS000G015082E0AtanDown * q11EdgeS000G015082E0AtanDown) := pow_two q11EdgeS000G015082E0AtanDown
  have hBridge10 : (q11EdgeS000G015082E0AtanDown ^ 2) = N3.frac (38687155898041800081) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2240099010646156495644923578905285840960122815271838454429100665094768978246721 : Int) * (38687155898041800081 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (86663059651917054381613545753261531458313356195128555787018296902870865622283181250277458175784401 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G015082E0AtanP4 * (q11EdgeS000G015082E0AtanDown ^ 2)) = N3.frac (86663059651917054381613545753261531458313356195128555787018296902870865622283181250277458175784401) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (86663059651917054381613545753261531458313356195128555787018296902870865622283181250277458175784401 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (86663059651917054381613545753261531458313356195128555787018296902870865622283181250277458175784401 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G015082E0AtanP4 * (q11EdgeS000G015082E0AtanDown ^ 2)) = q11EdgeS000G015082E0AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G015082E0AtanDown ^ 2) 4 q11EdgeS000G015082E0AtanP4 q11EdgeS000G015082E0AtanP5 q11EdgeS000G015082E0AtanP4_exact hBridge19
private theorem root158SharedFracBridge_4e3d1c41e7b5ea5b : q11EdgeS000G015082E0AtanP6 = N3.frac (3352747299355011220339585194023417560617183637285684092296305162297126125650500267048426132582945088947768998200336481) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS000G015082E0AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G015082E0AtanP6_exact : (q11EdgeS000G015082E0AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS000G015082E0AtanP6 := by
  have hBridge1 : q11EdgeS000G015082E0AtanP6 = N3.frac (3352747299355011220339585194023417560617183637285684092296305162297126125650500267048426132582945088947768998200336481) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_4e3d1c41e7b5ea5b
  have hBridge2 : q11EdgeS000G015082E0AtanP5 = N3.frac (86663059651917054381613545753261531458313356195128555787018296902870865622283181250277458175784401) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_22faf742daa2e192
  have hBridge3 : q11EdgeS000G015082E0AtanDown = N3.frac (6219899991) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (6219899991 : Int) * (6219899991 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (38687155898041800081 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G015082E0AtanDown * q11EdgeS000G015082E0AtanDown) = N3.frac (38687155898041800081) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G015082E0AtanDown ^ 2) = (q11EdgeS000G015082E0AtanDown * q11EdgeS000G015082E0AtanDown) := pow_two q11EdgeS000G015082E0AtanDown
  have hBridge10 : (q11EdgeS000G015082E0AtanDown ^ 2) = N3.frac (38687155898041800081) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (86663059651917054381613545753261531458313356195128555787018296902870865622283181250277458175784401 : Int) * (38687155898041800081 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (3352747299355011220339585194023417560617183637285684092296305162297126125650500267048426132582945088947768998200336481 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G015082E0AtanP5 * (q11EdgeS000G015082E0AtanDown ^ 2)) = N3.frac (3352747299355011220339585194023417560617183637285684092296305162297126125650500267048426132582945088947768998200336481) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3352747299355011220339585194023417560617183637285684092296305162297126125650500267048426132582945088947768998200336481 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (3352747299355011220339585194023417560617183637285684092296305162297126125650500267048426132582945088947768998200336481 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G015082E0AtanP5 * (q11EdgeS000G015082E0AtanDown ^ 2)) = q11EdgeS000G015082E0AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G015082E0AtanDown ^ 2) 5 q11EdgeS000G015082E0AtanP5 q11EdgeS000G015082E0AtanP6 q11EdgeS000G015082E0AtanP5_exact hBridge19
def q11EdgeS000G015082E0AtanSeries : QI := ⟨((23725038438859664903519192737576960989120096460309206890010934702310148420259979267239670976524856162314674587233719872962870943902180977575980742597781641 : Rat) / (5005 * 2 ^ 507)), ((23725038440766934373042101997855472765774595297667175750670525006798496596569601996753458009465403400312585760101168717862264318580143368406348326057432951 : Rat) / (5005 * 2 ^ 507))⟩
def q11EdgeS000G015082E0AtanShifted : QI := ⟨((23725038438859664903519192737576960989120096460309206890010934702310148420259979267239670976524856162314674587233719872962870943902180977575980742597781641 : Rat) / (5005 * 2 ^ 507)), ((23725038440766934373042101997855472765774595297667175750670525006798496596569601996753458009465403400312585760101168717862264318580143368406348326057432951 : Rat) / (5005 * 2 ^ 507))⟩
def q11EdgeS000G015082E0AtanPositive : QI := ⟨((62376726079437539123976010059117234060452148954929481956355469286345934312581574540388816178577565467198971781065922720981879799993802794997820733808115285120350937858469 : Rat) / (95462799072265625 * 2 ^ 507)), ((62376726079473917402326997189387074938265120986985072289627257656599945339154421937998513955554799368646267960505577739618299355682190910123230666891219063979077857787483 : Rat) / (95462799072265625 * 2 ^ 507))⟩
def q11EdgeS000G015082E0AtanValue : QI := ⟨((428667389235 : Rat) / 274877906944), ((857334778471 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_48de6db850acbccc : q11EdgeS000G015082E0AtanSeries.lo = N3.frac (23725038438859664903519192737576960989120096460309206890010934702310148420259979267239670976524856162314674587233719872962870943902180977575980742597781641) (((5005 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G015082E0AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_ff49509b51667f2d : q11EdgeS000G015082E0AtanSeries.hi = N3.frac (23725038440766934373042101997855472765774595297667175750670525006798496596569601996753458009465403400312585760101168717862264318580143368406348326057432951) (((5005 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G015082E0AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G015082E0AtanSeries_exact : atser q11EdgeS000G015082E0AtanRatio = q11EdgeS000G015082E0AtanSeries := by
  refine q11Atser082_exact q11EdgeS000G015082E0AtanRatio q11EdgeS000G015082E0AtanDown q11EdgeS000G015082E0AtanUp q11EdgeS000G015082E0AtanH0 q11EdgeS000G015082E0AtanP6 q11EdgeS000G015082E0AtanSeries
    q11EdgeS000G015082E0AtanDown_exact q11EdgeS000G015082E0AtanUp_exact q11EdgeS000G015082E0AtanH0_exact q11EdgeS000G015082E0AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G015082E0AtanDown = N3.frac (6219899991) (549755813888) := rfl
  have hBridge5 : q11EdgeS000G015082E0AtanUp = N3.frac (12439799983) (1099511627776) := rfl
  have hBridge6 : q11EdgeS000G015082E0AtanH0 = N3.frac (970824010630725814391476485467871111523209495078977602787150365673881380797978904354032213812141324171342240145720239213) (((385 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_810ba3c30414758c
  have hBridge7 : q11EdgeS000G015082E0AtanP6 = N3.frac (3352747299355011220339585194023417560617183637285684092296305162297126125650500267048426132582945088947768998200336481) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_4e3d1c41e7b5ea5b
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt10 : (0 : Int) * 549755813888 ≤ (6219899991 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6219899991 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS000G015082E0AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (6219899991 : Int) * (970824010630725814391476485467871111523209495078977602787150365673881380797978904354032213812141324171342240145720239213 : Int) * (((385 * 2 ^ 429 : Nat) : Int) : Int) = (6038428254984635397257012262438323157352370734732847335864998134370621509360416560009834827503847897904059681940285154569456547083 : Int) * 549755813888 * ((385 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS000G015082E0AtanDown * q11EdgeS000G015082E0AtanH0) = N3.frac (6038428254984635397257012262438323157352370734732847335864998134370621509360416560009834827503847897904059681940285154569456547083) (((385 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (6219899991 : Int) * (3352747299355011220339585194023417560617183637285684092296305162297126125650500267048426132582945088947768998200336481 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (20853752897083508595195084965249988139072062459998573750102631648305148328259411480160003298616824965499722591376351894368871671 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS000G015082E0AtanDown * q11EdgeS000G015082E0AtanP6) = N3.frac (20853752897083508595195084965249988139072062459998573750102631648305148328259411480160003298616824965499722591376351894368871671) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (20853752897083508595195084965249988139072062459998573750102631648305148328259411480160003298616824965499722591376351894368871671 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (20853752897083508595195084965249988139072062459998573750102631648305148328259411480160003298616824965499722591376351894368871671 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS000G015082E0AtanDown * q11EdgeS000G015082E0AtanP6) / (13 : Rat)) = N3.frac (20853752897083508595195084965249988139072062459998573750102631648305148328259411480160003298616824965499722591376351894368871671) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((385 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt30 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : ((6038428254984635397257012262438323157352370734732847335864998134370621509360416560009834827503847897904059681940285154569456547083 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (20853752897083508595195084965249988139072062459998573750102631648305148328259411480160003298616824965499722591376351894368871671 : Int) * ((385 * 2 ^ 429 : Nat) : Int)) * (((5005 * 2 ^ 507 : Nat) : Int) : Int) = (23725038438859664903519192737576960989120096460309206890010934702310148420259979267239670976524856162314674587233719872962870943902180977575980742597781641 : Int) * ((385 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS000G015082E0AtanDown * q11EdgeS000G015082E0AtanH0) - ((q11EdgeS000G015082E0AtanDown * q11EdgeS000G015082E0AtanP6) / (13 : Rat))) = N3.frac (23725038438859664903519192737576960989120096460309206890010934702310148420259979267239670976524856162314674587233719872962870943902180977575980742597781641) (((5005 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((385 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt35 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt37 : ((6038428254984635397257012262438323157352370734732847335864998134370621509360416560009834827503847897904059681940285154569456547083 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (20853752897083508595195084965249988139072062459998573750102631648305148328259411480160003298616824965499722591376351894368871671 : Int) * ((385 * 2 ^ 429 : Nat) : Int)) * (((5005 * 2 ^ 507 : Nat) : Int) : Int) = (23725038438859664903519208794966691743421714760524630132501801787798242619161766846266040171489068922061514310436259807918094378688576337366939406628968311 : Int) * ((385 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS000G015082E0AtanDown * q11EdgeS000G015082E0AtanH0) + ((q11EdgeS000G015082E0AtanDown * q11EdgeS000G015082E0AtanP6) / (13 : Rat))) = N3.frac (23725038438859664903519208794966691743421714760524630132501801787798242619161766846266040171489068922061514310436259807918094378688576337366939406628968311) (((5005 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((12439799983 : Int) * 549755813888 - (6219899991 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge43 : (q11EdgeS000G015082E0AtanUp - q11EdgeS000G015082E0AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt47 : ((23725038438859664903519208794966691743421714760524630132501801787798242619161766846266040171489068922061514310436259807918094378688576337366939406628968311 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 507 : Nat) : Int)) * (((5005 * 2 ^ 507 : Nat) : Int) : Int) = (23725038440766934373042101997855472765774595297667175750670525006798496596569601996753458009465403400312585760101168717862264318580143368406348326057432951 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS000G015082E0AtanDown * q11EdgeS000G015082E0AtanH0) + ((q11EdgeS000G015082E0AtanDown * q11EdgeS000G015082E0AtanP6) / (13 : Rat))) + (q11EdgeS000G015082E0AtanUp - q11EdgeS000G015082E0AtanDown)) = N3.frac (23725038440766934373042101997855472765774595297667175750670525006798496596569601996753458009465403400312585760101168717862264318580143368406348326057432951) (((5005 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS000G015082E0AtanSeries.lo = N3.frac (23725038438859664903519192737576960989120096460309206890010934702310148420259979267239670976524856162314674587233719872962870943902180977575980742597781641) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_48de6db850acbccc
  have hBridge52 : q11EdgeS000G015082E0AtanSeries.hi = N3.frac (23725038440766934373042101997855472765774595297667175750670525006798496596569601996753458009465403400312585760101168717862264318580143368406348326057432951) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_ff49509b51667f2d
  have hInt53 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt54 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (23725038438859664903519192737576960989120096460309206890010934702310148420259979267239670976524856162314674587233719872962870943902180977575980742597781641 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) = (23725038438859664903519192737576960989120096460309206890010934702310148420259979267239670976524856162314674587233719872962870943902180977575980742597781641 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS000G015082E0AtanDown * q11EdgeS000G015082E0AtanH0) - ((q11EdgeS000G015082E0AtanDown * q11EdgeS000G015082E0AtanP6) / (13 : Rat))) = q11EdgeS000G015082E0AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt58 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (23725038440766934373042101997855472765774595297667175750670525006798496596569601996753458009465403400312585760101168717862264318580143368406348326057432951 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) = (23725038440766934373042101997855472765774595297667175750670525006798496596569601996753458009465403400312585760101168717862264318580143368406348326057432951 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS000G015082E0AtanDown * q11EdgeS000G015082E0AtanH0) + ((q11EdgeS000G015082E0AtanDown * q11EdgeS000G015082E0AtanP6) / (13 : Rat))) + (q11EdgeS000G015082E0AtanUp - q11EdgeS000G015082E0AtanDown)) = q11EdgeS000G015082E0AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_cda49c52e89c637a : q11EdgeS000G015082E0AtanShifted.lo = N3.frac (23725038438859664903519192737576960989120096460309206890010934702310148420259979267239670976524856162314674587233719872962870943902180977575980742597781641) (((5005 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G015082E0AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_067087146faa16bc : q11EdgeS000G015082E0AtanShifted.hi = N3.frac (23725038440766934373042101997855472765774595297667175750670525006798496596569601996753458009465403400312585760101168717862264318580143368406348326057432951) (((5005 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G015082E0AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G015082E0AtanShifted_exact : atanS q11EdgeS000G015082E0AtanReduced = q11EdgeS000G015082E0AtanShifted := by
  refine q11AtanS082_exact q11EdgeS000G015082E0AtanReduced q11EdgeS000G015082E0AtanRatio q11EdgeS000G015082E0AtanIndex q11EdgeS000G015082E0AtanSeries q11EdgeS000G015082E0AtanShifted
    q11EdgeS000G015082E0AtanIndex_exact q11EdgeS000G015082E0AtanRatio_exact q11EdgeS000G015082E0AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G015082E0AtanSeries.lo = N3.frac (23725038438859664903519192737576960989120096460309206890010934702310148420259979267239670976524856162314674587233719872962870943902180977575980742597781641) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_48de6db850acbccc
  have hBridge5 : q11EdgeS000G015082E0AtanSeries.hi = N3.frac (23725038440766934373042101997855472765774595297667175750670525006798496596569601996753458009465403400312585760101168717862264318580143368406348326057432951) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_ff49509b51667f2d
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt8 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt9 : ((0 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) + (23725038438859664903519192737576960989120096460309206890010934702310148420259979267239670976524856162314674587233719872962870943902180977575980742597781641 : Int) * 1) * (((5005 * 2 ^ 507 : Nat) : Int) : Int) = (23725038438859664903519192737576960989120096460309206890010934702310148420259979267239670976524856162314674587233719872962870943902180977575980742597781641 : Int) * 1 * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS000G015082E0AtanSeries.lo) = N3.frac (23725038438859664903519192737576960989120096460309206890010934702310148420259979267239670976524856162314674587233719872962870943902180977575980742597781641) (((5005 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt13 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt14 : ((0 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) + (23725038440766934373042101997855472765774595297667175750670525006798496596569601996753458009465403400312585760101168717862264318580143368406348326057432951 : Int) * 1) * (((5005 * 2 ^ 507 : Nat) : Int) : Int) = (23725038440766934373042101997855472765774595297667175750670525006798496596569601996753458009465403400312585760101168717862264318580143368406348326057432951 : Int) * 1 * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS000G015082E0AtanSeries.hi) = N3.frac (23725038440766934373042101997855472765774595297667175750670525006798496596569601996753458009465403400312585760101168717862264318580143368406348326057432951) (((5005 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS000G015082E0AtanShifted.lo = N3.frac (23725038438859664903519192737576960989120096460309206890010934702310148420259979267239670976524856162314674587233719872962870943902180977575980742597781641) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_cda49c52e89c637a
  have hBridge17 : q11EdgeS000G015082E0AtanShifted.hi = N3.frac (23725038440766934373042101997855472765774595297667175750670525006798496596569601996753458009465403400312585760101168717862264318580143368406348326057432951) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_067087146faa16bc
  have hInt18 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt19 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt20 : (23725038438859664903519192737576960989120096460309206890010934702310148420259979267239670976524856162314674587233719872962870943902180977575980742597781641 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) = (23725038438859664903519192737576960989120096460309206890010934702310148420259979267239670976524856162314674587233719872962870943902180977575980742597781641 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS000G015082E0AtanSeries.lo) = q11EdgeS000G015082E0AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt23 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt24 : (23725038440766934373042101997855472765774595297667175750670525006798496596569601996753458009465403400312585760101168717862264318580143368406348326057432951 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) = (23725038440766934373042101997855472765774595297667175750670525006798496596569601996753458009465403400312585760101168717862264318580143368406348326057432951 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS000G015082E0AtanSeries.hi) = q11EdgeS000G015082E0AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS000G015082E0AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_ba86f12600a1163b : q11EdgeS000G015082E0AtanPositive.lo = N3.frac (62376726079437539123976010059117234060452148954929481956355469286345934312581574540388816178577565467198971781065922720981879799993802794997820733808115285120350937858469) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G015082E0AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_932ae3c1173ca60e : q11EdgeS000G015082E0AtanPositive.hi = N3.frac (62376726079473917402326997189387074938265120986985072289627257656599945339154421937998513955554799368646267960505577739618299355682190910123230666891219063979077857787483) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G015082E0AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G015082E0AtanPositive_exact : atanP q11EdgeS000G015082E0AtanMagnitude = q11EdgeS000G015082E0AtanPositive := by
  refine q11AtanP082_exact q11EdgeS000G015082E0AtanMagnitude q11EdgeS000G015082E0AtanReduced q11EdgeS000G015082E0AtanShifted q11EdgeS000G015082E0AtanPositive
    q11EdgeS000G015082E0AtanReduced_exact q11EdgeS000G015082E0AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G015082E0AtanMagnitude = N3.frac (12031893849000220793329) (136128030950000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (136128030950000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 136128030949999999999 rfl
  have hInt7 : (1 : Int) * 136128030950000000000 < (12031893849000220793329 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11895765818050220793328 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS000G015082E0AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS000G015082E0AtanShifted.lo = N3.frac (23725038438859664903519192737576960989120096460309206890010934702310148420259979267239670976524856162314674587233719872962870943902180977575980742597781641) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_cda49c52e89c637a
  have hBridge24 : q11EdgeS000G015082E0AtanShifted.hi = N3.frac (23725038440766934373042101997855472765774595297667175750670525006798496596569601996753458009465403400312585760101168717862264318580143368406348326057432951) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_067087146faa16bc
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt33 : ((157079632679489661923 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) - (23725038440766934373042101997855472765774595297667175750670525006798496596569601996753458009465403400312585760101168717862264318580143368406348326057432951 : Int) * 100000000000000000000) * (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) = (62376726079437539123976010059117234060452148954929481956355469286345934312581574540388816178577565467198971781065922720981879799993802794997820733808115285120350937858469 : Int) * 100000000000000000000 * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G015082E0AtanShifted.hi) = N3.frac (62376726079437539123976010059117234060452148954929481956355469286345934312581574540388816178577565467198971781065922720981879799993802794997820733808115285120350937858469) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt42 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt43 : ((314159265358979323847 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) - (23725038438859664903519192737576960989120096460309206890010934702310148420259979267239670976524856162314674587233719872962870943902180977575980742597781641 : Int) * 200000000000000000000) * (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) = (62376726079473917402326997189387074938265120986985072289627257656599945339154421937998513955554799368646267960505577739618299355682190910123230666891219063979077857787483 : Int) * 200000000000000000000 * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G015082E0AtanShifted.lo) = N3.frac (62376726079473917402326997189387074938265120986985072289627257656599945339154421937998513955554799368646267960505577739618299355682190910123230666891219063979077857787483) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS000G015082E0AtanPositive.lo = N3.frac (62376726079437539123976010059117234060452148954929481956355469286345934312581574540388816178577565467198971781065922720981879799993802794997820733808115285120350937858469) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_ba86f12600a1163b
  have hBridge46 : q11EdgeS000G015082E0AtanPositive.hi = N3.frac (62376726079473917402326997189387074938265120986985072289627257656599945339154421937998513955554799368646267960505577739618299355682190910123230666891219063979077857787483) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_932ae3c1173ca60e
  have hInt47 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt48 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt49 : (62376726079437539123976010059117234060452148954929481956355469286345934312581574540388816178577565467198971781065922720981879799993802794997820733808115285120350937858469 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) = (62376726079437539123976010059117234060452148954929481956355469286345934312581574540388816178577565467198971781065922720981879799993802794997820733808115285120350937858469 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G015082E0AtanShifted.hi) = q11EdgeS000G015082E0AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt52 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt53 : (62376726079473917402326997189387074938265120986985072289627257656599945339154421937998513955554799368646267960505577739618299355682190910123230666891219063979077857787483 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) = (62376726079473917402326997189387074938265120986985072289627257656599945339154421937998513955554799368646267960505577739618299355682190910123230666891219063979077857787483 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G015082E0AtanShifted.lo) = q11EdgeS000G015082E0AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS000G015082E0AtanValue_exact : atanI q11EdgeS000G015082E0AtanArgument = q11EdgeS000G015082E0AtanValue := by
  refine q11AtanI082_exact q11EdgeS000G015082E0AtanArgument q11EdgeS000G015082E0AtanMagnitude q11EdgeS000G015082E0AtanPositive q11EdgeS000G015082E0AtanValue
    q11EdgeS000G015082E0AtanMagnitude_exact q11EdgeS000G015082E0AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G015082E0AtanArgument = N3.frac (12031893849000220793329) (136128030950000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (136128030950000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 136128030949999999999 rfl
  have hInt7 : (0 : Int) * 136128030950000000000 ≤ (12031893849000220793329 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 12031893849000220793329 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS000G015082E0AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G015082E0AtanPositive.lo = N3.frac (62376726079437539123976010059117234060452148954929481956355469286345934312581574540388816178577565467198971781065922720981879799993802794997820733808115285120350937858469) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_ba86f12600a1163b
  have hBridge10 : q11EdgeS000G015082E0AtanPositive.hi = N3.frac (62376726079473917402326997189387074938265120986985072289627257656599945339154421937998513955554799368646267960505577739618299355682190910123230666891219063979077857787483) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_932ae3c1173ca60e
  have hInt11 : 0 < ((95462799072265625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt12 : (1714669556940 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) ≤ (62376726079437539123976010059117234060452148954929481956355469286345934312581574540388816178577565467198971781065922720981879799993802794997820733808115285120350937858469 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 33695566950453791800987151838493401921172642300450327612269604983965188895078238344114931016004107202111852959500481923867075883661973686526946794911411749133473697234944 rfl
  have hInt13 : (62376726079437539123976010059117234060452148954929481956355469286345934312581574540388816178577565467198971781065922720981879799993802794997820733808115285120350937858469 : Int) * 1099511627776 < ((1714669556940 : Int)+1) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 6302772875034953461258977147400479321122995981887414749458601308322774120071654593362527021327802725964777543571876853967719939121611255445487972141388250866526302765055 rfl
  have hBridge14 : (rdn q11EdgeS000G015082E0AtanPositive.lo) = N3.frac (1714669556940) 1099511627776 := root129_rdn_cert (1714669556940 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((95462799072265625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt16 : ((1714669556942 : Int)-1) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) < (62376726079473917402326997189387074938265120986985072289627257656599945339154421937998513955554799368646267960505577739618299355682190910123230666891219063979077857787483 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 33695567170347327198160728537245122532681582674386948047115241111841458669012639694284536852879981803716095561245404737450576744070350648037182203154183023354471207927807 rfl
  have hInt17 : (62376726079473917402326997189387074938265120986985072289627257656599945339154421937998513955554799368646267960505577739618299355682190910123230666891219063979077857787483 : Int) * 1099511627776 ≤ (1714669556942 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 6302772655141418064085400448648758709614055607950794314612965180446504346137253243192921184451928124360534941826954040384219078713234293935252563898616976645528792072192 rfl
  have hBridge18 : (rup q11EdgeS000G015082E0AtanPositive.hi) = N3.frac (1714669556942) 1099511627776 := root129_rup_cert (1714669556942 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS000G015082E0AtanValue.lo = N3.frac (428667389235) (274877906944) := rfl
  have hBridge20 : q11EdgeS000G015082E0AtanValue.hi = N3.frac (857334778471) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1714669556940 : Int) * 274877906944 = (428667389235 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS000G015082E0AtanPositive.lo) = q11EdgeS000G015082E0AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1714669556942 : Int) * 549755813888 = (857334778471 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS000G015082E0AtanPositive.hi) = q11EdgeS000G015082E0AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS000G015082E0 : EV := ⟨⟨((-1077929033 : Rat) / 4294967296), ((-275949832195 : Rat) / 1099511627776)⟩, ⟨((482710725421 : Rat) / 549755813888), ((965421450947 : Rat) / 1099511627776)⟩, ⟨((428667389235 : Rat) / 274877906944), ((857334778471 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS000G015082E0AtU_exact : edge q11EdgeS000G015082E0U q11EdgeS000G015082Y = q11EdgeS000G015082E0 := by
  refine q11Edge082_exact q11EdgeS000G015082E0U q11EdgeS000G015082Y q11EdgeS000G015082E0LogArgument q11EdgeS000G015082E0AtanArgument q11EdgeS000G015082E0LogValue q11EdgeS000G015082E0AtanValue q11EdgeS000G015082E0
    q11EdgeS000G015082E0LogArgument_exact q11EdgeS000G015082E0AtanArgument_exact q11EdgeS000G015082E0LogValue_exact q11EdgeS000G015082E0AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G015082E0U = N3.frac (12031893849000220793329) (5000706731023829605000) := rfl
  have hBridge5 : q11EdgeS000G015082Y = N3.frac (27225606190000000) (1000141346204765921) := rfl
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
  have hInt17 : 0 < (5000706731023829605000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5000706731023829604999 rfl
  have hInt18 : (0 : Int) * 5000706731023829605000 ≤ (12031893849000220793329 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 12031893849000220793329 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS000G015082E0U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1000141346204765921 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1000141346204765920 rfl
  have hInt22 : (0 : Int) * 1000141346204765921 ≤ (27225606190000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 27225606190000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS000G015082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS000G015082E0LogValue.lo = N3.frac (482710725421) (274877906944) := rfl
  have hBridge25 : q11EdgeS000G015082E0LogValue.hi = N3.frac (965421450947) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (482710725421 : Int) * (549755813888 : Int) = (482710725421 : Int) * 2 * 274877906944 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G015082E0LogValue.lo) = N3.frac (482710725421) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (965421450947 : Int) * (1099511627776 : Int) = (965421450947 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G015082E0LogValue.hi) = N3.frac (965421450947) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS000G015082E0AtanValue.lo = N3.frac (428667389235) (274877906944) := rfl
  have hBridge37 : q11EdgeS000G015082E0AtanValue.hi = N3.frac (857334778471) (549755813888) := rfl
  have hInt38 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((482710725421 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-67045088467 : Int) * 549755813888 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G015082E0LogValue.lo) - (1 : Rat)) = N3.frac (-67045088467) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5000706731023829605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (2749167598929205344019404554240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (12031893849000220793329 : Int) * (-67045088467 : Int) * (2749167598929205344019404554240000 : Int) = (-806679387531772942591275728436643 : Int) * 5000706731023829605000 * 549755813888 := rfl
  have hBridge47 : (q11EdgeS000G015082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G015082E0LogValue.lo) - (1 : Rat))) = N3.frac (-806679387531772942591275728436643) (2749167598929205344019404554240000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1000141346204765921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (2147787186663441675015159808 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (27225606190000000 : Int) * (428667389235 : Int) * (2147787186663441675015159808 : Int) = (91177574420371526286328125 : Int) * 1000141346204765921 * 274877906944 := rfl
  have hBridge52 : (q11EdgeS000G015082Y * q11EdgeS000G015082E0AtanValue.lo) = N3.frac (91177574420371526286328125) (2147787186663441675015159808) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (2749167598929205344019404554240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2147787186663441675015159808 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (211474430686861949539954196480000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-806679387531772942591275728436643 : Int) * 2147787186663441675015159808 + (91177574420371526286328125 : Int) * 2749167598929205344019404554240000) * (211474430686861949539954196480000 : Int) = (-53074776328745952995751979110511 : Int) * 2749167598929205344019404554240000 * 2147787186663441675015159808 := rfl
  have hBridge57 : ((q11EdgeS000G015082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G015082E0LogValue.lo) - (1 : Rat))) + (q11EdgeS000G015082Y * q11EdgeS000G015082E0AtanValue.lo)) = N3.frac (-53074776328745952995751979110511) (211474430686861949539954196480000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((965421450947 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-134090176829 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G015082E0LogValue.hi) - (1 : Rat)) = N3.frac (-134090176829) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5000706731023829605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (189597765443393472001338245120000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (12031893849000220793329 : Int) * (-134090176829 : Int) * (189597765443393472001338245120000 : Int) = (-55633061165524035553018216330129 : Int) * 5000706731023829605000 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS000G015082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G015082E0LogValue.hi) - (1 : Rat))) = N3.frac (-55633061165524035553018216330129) (189597765443393472001338245120000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1000141346204765921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (4295574373326883350030319616 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (27225606190000000 : Int) * (857334778471 : Int) * (4295574373326883350030319616 : Int) = (182355148840955752621015625 : Int) * 1000141346204765921 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS000G015082Y * q11EdgeS000G015082E0AtanValue.hi) = N3.frac (182355148840955752621015625) (4295574373326883350030319616) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (189597765443393472001338245120000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (4295574373326883350030319616 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (422948861373723899079908392960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-55633061165524035553018216330129 : Int) * 4295574373326883350030319616 + (182355148840955752621015625 : Int) * 189597765443393472001338245120000) * (422948861373723899079908392960000 : Int) = (-106149552560290282129432944121057 : Int) * 189597765443393472001338245120000 * 4295574373326883350030319616 := rfl
  have hBridge77 : ((q11EdgeS000G015082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G015082E0LogValue.hi) - (1 : Rat))) + (q11EdgeS000G015082Y * q11EdgeS000G015082E0AtanValue.hi)) = N3.frac (-106149552560290282129432944121057) (422948861373723899079908392960000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (211474430686861949539954196480000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-275949832448 : Int) * 211474430686861949539954196480000 ≤ (-53074776328745952995751979110511 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9168451325349035278973181886464 rfl
  have hInt80 : (-53074776328745952995751979110511 : Int) * 1099511627776 < ((-275949832448 : Int)+1) * 211474430686861949539954196480000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 202305979361512914260981014593535 rfl
  have hBridge81 : (rdn ((q11EdgeS000G015082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G015082E0LogValue.lo) - (1 : Rat))) + (q11EdgeS000G015082Y * q11EdgeS000G015082E0AtanValue.lo))) = N3.frac (-275949832448) 1099511627776 := root129_rdn_cert (-275949832448 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (422948861373723899079908392960000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-275949832195 : Int)-1) * 422948861373723899079908392960000 < (-106149552560290282129432944121057 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 309539511528459921980596072480767 rfl
  have hInt84 : (-106149552560290282129432944121057 : Int) * 1099511627776 ≤ (-275949832195 : Int) * 422948861373723899079908392960000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 113409349845263977099312320479232 rfl
  have hBridge85 : (rup ((q11EdgeS000G015082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G015082E0LogValue.hi) - (1 : Rat))) + (q11EdgeS000G015082Y * q11EdgeS000G015082E0AtanValue.hi))) = N3.frac (-275949832195) 1099511627776 := root129_rup_cert (-275949832195 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS000G015082E0.g.lo = N3.frac (-1077929033) (4294967296) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (4294967296 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-275949832448 : Int) * 4294967296 = (-1077929033 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS000G015082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G015082E0LogValue.lo) - (1 : Rat))) + (q11EdgeS000G015082Y * q11EdgeS000G015082E0AtanValue.lo))) = q11EdgeS000G015082E0.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS000G015082E0.g.hi = N3.frac (-275949832195) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-275949832195 : Int) * 1099511627776 = (-275949832195 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS000G015082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G015082E0LogValue.hi) - (1 : Rat))) + (q11EdgeS000G015082Y * q11EdgeS000G015082E0AtanValue.hi))) = q11EdgeS000G015082E0.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS000G015082E0.l.lo = N3.frac (482710725421) (549755813888) := rfl
  have hInt97 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (482710725421 : Int) * 549755813888 = (482710725421 : Int) * 549755813888 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G015082E0LogValue.lo) = q11EdgeS000G015082E0.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS000G015082E0.l.hi = N3.frac (965421450947) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (965421450947 : Int) * 1099511627776 = (965421450947 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G015082E0LogValue.hi) = q11EdgeS000G015082E0.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS000G015082E0.a.lo = N3.frac (428667389235) (274877906944) := rfl
  have hInt107 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (428667389235 : Int) * 274877906944 = (428667389235 : Int) * 274877906944 := rfl
  have hBridge110 : q11EdgeS000G015082E0AtanValue.lo = q11EdgeS000G015082E0.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS000G015082E0.a.hi = N3.frac (857334778471) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (857334778471 : Int) * 549755813888 = (857334778471 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS000G015082E0AtanValue.hi = q11EdgeS000G015082E0.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS000G015082E0_exact : edge (q11EdgeS000G015082X) q11EdgeS000G015082Y = q11EdgeS000G015082E0 := by
  rw [q11EdgeS000G015082E0U_exact]
  exact q11EdgeS000G015082E0AtU_exact

end Li2Lean.P0.Q11Data
end
