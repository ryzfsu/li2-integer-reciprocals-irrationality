/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S001G013.Coordinates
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
def q11EdgeS001G013082E0U : Rat := ((187980219600197446609 : Rat) / 78256693740363205000)
def q11EdgeS001G013082E0LogArgument : Rat := ((35390517269050853409814792157963405598881 : Rat) / 6124110115173001632499805317872025000000)
def q11EdgeS001G013082E0AtanArgument : Rat := ((187980219600197446609 : Rat) / 7345359631250000000)
theorem q11EdgeS001G013082E0U_exact : q11EdgeS001G013082X = q11EdgeS001G013082E0U := by
  have hBridge1 : q11EdgeS001G013082X = N3.frac (187980219600197446609) (78256693740363205000) := rfl
  have hBridge2 : q11EdgeS001G013082E0U = N3.frac (187980219600197446609) (78256693740363205000) := rfl
  have hInt3 : (78256693740363205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (78256693740363205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (187980219600197446609 : Int) * 78256693740363205000 = (187980219600197446609 : Int) * 78256693740363205000 := rfl
  have hBridge6 : q11EdgeS001G013082X = q11EdgeS001G013082E0U := by simpa only [hBridge1, hBridge2] using N3.eq hInt3 hInt4 hInt5
  exact hBridge6
theorem q11EdgeS001G013082E0LogArgument_exact : q11EdgeS001G013082E0U ^ 2 + q11EdgeS001G013082Y ^ 2 = q11EdgeS001G013082E0LogArgument := by
  have hBridge1 : q11EdgeS001G013082E0U = N3.frac (187980219600197446609) (78256693740363205000) := rfl
  have hInt2 : (78256693740363205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (78256693740363205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6124110115173001632499805317872025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (187980219600197446609 : Int) * (187980219600197446609 : Int) * (6124110115173001632499805317872025000000 : Int) = (35336562960938456273838229657963405598881 : Int) * 78256693740363205000 * 78256693740363205000 := rfl
  have hBridge6 : (q11EdgeS001G013082E0U * q11EdgeS001G013082E0U) = N3.frac (35336562960938456273838229657963405598881) (6124110115173001632499805317872025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G013082E0U ^ 2) = (q11EdgeS001G013082E0U * q11EdgeS001G013082E0U) := pow_two q11EdgeS001G013082E0U
  have hBridge8 : (q11EdgeS001G013082E0U ^ 2) = N3.frac (35336562960938456273838229657963405598881) (6124110115173001632499805317872025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G013082Y = N3.frac (1469071926250000) (15651338748072641) := rfl
  have hInt10 : (15651338748072641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (15651338748072641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (244964404606920065299992212714881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1469071926250000 : Int) * (1469071926250000 : Int) * (244964404606920065299992212714881 : Int) = (2158172324495885439062500000000 : Int) * 15651338748072641 * 15651338748072641 := rfl
  have hBridge14 : (q11EdgeS001G013082Y * q11EdgeS001G013082Y) = N3.frac (2158172324495885439062500000000) (244964404606920065299992212714881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS001G013082Y ^ 2) = (q11EdgeS001G013082Y * q11EdgeS001G013082Y) := pow_two q11EdgeS001G013082Y
  have hBridge16 : (q11EdgeS001G013082Y ^ 2) = N3.frac (2158172324495885439062500000000) (244964404606920065299992212714881) := hBridge15.trans hBridge14
  have hInt17 : (6124110115173001632499805317872025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (244964404606920065299992212714881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (6124110115173001632499805317872025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((35336562960938456273838229657963405598881 : Int) * 244964404606920065299992212714881 + (2158172324495885439062500000000 : Int) * 6124110115173001632499805317872025000000) * (6124110115173001632499805317872025000000 : Int) = (35390517269050853409814792157963405598881 : Int) * 6124110115173001632499805317872025000000 * 244964404606920065299992212714881 := rfl
  have hBridge21 : ((q11EdgeS001G013082E0U ^ 2) + (q11EdgeS001G013082Y ^ 2)) = N3.frac (35390517269050853409814792157963405598881) (6124110115173001632499805317872025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS001G013082E0LogArgument = N3.frac (35390517269050853409814792157963405598881) (6124110115173001632499805317872025000000) := rfl
  have hInt23 : (6124110115173001632499805317872025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (6124110115173001632499805317872025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (35390517269050853409814792157963405598881 : Int) * 6124110115173001632499805317872025000000 = (35390517269050853409814792157963405598881 : Int) * 6124110115173001632499805317872025000000 := rfl
  have hBridge26 : ((q11EdgeS001G013082E0U ^ 2) + (q11EdgeS001G013082Y ^ 2)) = q11EdgeS001G013082E0LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS001G013082E0AtanArgument_exact : q11EdgeS001G013082E0U / q11EdgeS001G013082Y = q11EdgeS001G013082E0AtanArgument := by
  have hBridge1 : q11EdgeS001G013082E0U = N3.frac (187980219600197446609) (78256693740363205000) := rfl
  have hBridge2 : q11EdgeS001G013082Y = N3.frac (1469071926250000) (15651338748072641) := rfl
  have hInt3 : (78256693740363205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (15651338748072641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (7345359631250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1469071926250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (187980219600197446609 : Int) * 15651338748072641 * (7345359631250000000 : Int) = (187980219600197446609 : Int) * 78256693740363205000 * (1469071926250000 : Int) := rfl
  have hBridge8 : (q11EdgeS001G013082E0U / q11EdgeS001G013082Y) = N3.frac (187980219600197446609) (7345359631250000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS001G013082E0AtanArgument = N3.frac (187980219600197446609) (7345359631250000000) := rfl
  have hInt10 : (7345359631250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (7345359631250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (187980219600197446609 : Int) * 7345359631250000000 = (187980219600197446609 : Int) * 7345359631250000000 := rfl
  have hBridge13 : (q11EdgeS001G013082E0U / q11EdgeS001G013082Y) = q11EdgeS001G013082E0AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS001G013082E0LogK : Int := 3
def q11EdgeS001G013082E0LogDown : Rat := ((794243663947 : Rat) / 1099511627776)
def q11EdgeS001G013082E0LogUp : Rat := ((198560915987 : Rat) / 274877906944)
def q11EdgeS001G013082E0LogY : Rat := ((-305267963829 : Rat) / 1893755291723)
theorem q11EdgeS001G013082E0LogK_exact : logRed q11EdgeS001G013082E0LogArgument = q11EdgeS001G013082E0LogK := by
  have hBridge1 : q11EdgeS001G013082E0LogArgument = N3.frac (35390517269050853409814792157963405598881) (6124110115173001632499805317872025000000) := rfl
  have hInt2 : (6124110115173001632499805317872025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-1967499205277990826331883480514971856479 : Int) * 35390517269050853409814792157963405598881 + (11369948170709459023720945981605629362055 : Int) * 6124110115173001632499805317872025000000 = 1 := rfl
  have hBridge4 : q11EdgeS001G013082E0LogArgument.num = (35390517269050853409814792157963405598881 : Int) ∧ q11EdgeS001G013082E0LogArgument.den = (6124110115173001632499805317872025000000 : Nat) := N3.canonical hInt2 (-1967499205277990826331883480514971856479) (11369948170709459023720945981605629362055) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 134 ≤ 35390517269050853409814792157963405598881 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (35390517269050853409814792157963405598881 : Nat) < 2 ^ (134 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 35390517269050853409814792157963405598881 = 134 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 132 ≤ 6124110115173001632499805317872025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (6124110115173001632499805317872025000000 : Nat) < 2 ^ (132 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 6124110115173001632499805317872025000000 = 132 := N3.log2 hInt8 hInt9
  have hBridge11 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt12 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt13 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge14 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := hBridge14
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge11
  have hInt17 : (6124110115173001632499805317872025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (24496440460692006529999221271488100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (35390517269050853409814792157963405598881 : Int) * 1 * (24496440460692006529999221271488100000000 : Int) = (35390517269050853409814792157963405598881 : Int) * 6124110115173001632499805317872025000000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS001G013082E0LogArgument / pow2z (2 : Int)) = N3.frac (35390517269050853409814792157963405598881) (24496440460692006529999221271488100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (24496440460692006529999221271488100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 24496440460692006529999221271488099999999 rfl
  have hInt41 : (4 : Int) * 24496440460692006529999221271488100000000 < (35390517269050853409814792157963405598881 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8185789964384534109447491387937816796642 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS001G013082E0LogArgument / pow2z (2 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (134 : Int) - 132 = 2 := rfl
  have he : (Nat.log2 q11EdgeS001G013082E0LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS001G013082E0LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 35390517269050853409814792157963405598881 : Int) - (Nat.log2 6124110115173001632499805317872025000000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS001G013082E0LogArgument (2) he hBridge42
theorem q11EdgeS001G013082E0LogDown_exact : rdn (q11EdgeS001G013082E0LogArgument / pow2z q11EdgeS001G013082E0LogK) = q11EdgeS001G013082E0LogDown := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G013082E0LogK = pow2z (3 : Int) := by simp only [q11EdgeS001G013082E0LogK]
  have hBridge8 : pow2z q11EdgeS001G013082E0LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G013082E0LogArgument = N3.frac (35390517269050853409814792157963405598881) (6124110115173001632499805317872025000000) := rfl
  have hInt10 : (6124110115173001632499805317872025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (48992880921384013059998442542976200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (35390517269050853409814792157963405598881 : Int) * 1 * (48992880921384013059998442542976200000000 : Int) = (35390517269050853409814792157963405598881 : Int) * 6124110115173001632499805317872025000000 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS001G013082E0LogArgument / pow2z q11EdgeS001G013082E0LogK) = N3.frac (35390517269050853409814792157963405598881) (48992880921384013059998442542976200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (48992880921384013059998442542976200000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (794243663947 : Int) * 48992880921384013059998442542976200000000 ≤ (35390517269050853409814792157963405598881 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9630184183759992838486713047099034118656 rfl
  have hInt18 : (35390517269050853409814792157963405598881 : Int) * 1099511627776 < ((794243663947 : Int)+1) * 48992880921384013059998442542976200000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 39362696737624020221511729495877165881343 rfl
  have hBridge19 : (rdn (q11EdgeS001G013082E0LogArgument / pow2z q11EdgeS001G013082E0LogK)) = N3.frac (794243663947) 1099511627776 := root129_rdn_cert (794243663947 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G013082E0LogDown = N3.frac (794243663947) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (794243663947 : Int) * 1099511627776 = (794243663947 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS001G013082E0LogArgument / pow2z q11EdgeS001G013082E0LogK)) = q11EdgeS001G013082E0LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G013082E0LogUp_exact : rup (q11EdgeS001G013082E0LogArgument / pow2z q11EdgeS001G013082E0LogK) = q11EdgeS001G013082E0LogUp := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G013082E0LogK = pow2z (3 : Int) := by simp only [q11EdgeS001G013082E0LogK]
  have hBridge8 : pow2z q11EdgeS001G013082E0LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G013082E0LogArgument = N3.frac (35390517269050853409814792157963405598881) (6124110115173001632499805317872025000000) := rfl
  have hInt10 : (6124110115173001632499805317872025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (48992880921384013059998442542976200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (35390517269050853409814792157963405598881 : Int) * 1 * (48992880921384013059998442542976200000000 : Int) = (35390517269050853409814792157963405598881 : Int) * 6124110115173001632499805317872025000000 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS001G013082E0LogArgument / pow2z q11EdgeS001G013082E0LogK) = N3.frac (35390517269050853409814792157963405598881) (48992880921384013059998442542976200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (48992880921384013059998442542976200000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((794243663948 : Int)-1) * 48992880921384013059998442542976200000000 < (35390517269050853409814792157963405598881 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9630184183759992838486713047099034118655 rfl
  have hInt18 : (35390517269050853409814792157963405598881 : Int) * 1099511627776 ≤ (794243663948 : Int) * 48992880921384013059998442542976200000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 39362696737624020221511729495877165881344 rfl
  have hBridge19 : (rup (q11EdgeS001G013082E0LogArgument / pow2z q11EdgeS001G013082E0LogK)) = N3.frac (794243663948) 1099511627776 := root129_rup_cert (794243663948 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G013082E0LogUp = N3.frac (198560915987) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (794243663948 : Int) * 274877906944 = (198560915987 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS001G013082E0LogArgument / pow2z q11EdgeS001G013082E0LogK)) = q11EdgeS001G013082E0LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G013082E0LogY_exact : logCoordinate q11EdgeS001G013082E0LogDown = q11EdgeS001G013082E0LogY := by
  have hBridge1 : q11EdgeS001G013082E0LogDown = N3.frac (794243663947) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((794243663947 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-305267963829 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS001G013082E0LogDown - (1 : Rat)) = N3.frac (-305267963829) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((794243663947 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1893755291723 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS001G013082E0LogDown + (1 : Rat)) = N3.frac (1893755291723) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1893755291723 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1893755291723 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-305267963829 : Int) * 1099511627776 * (1893755291723 : Int) = (-305267963829 : Int) * 1099511627776 * (1893755291723 : Int) := rfl
  have hBridge19 : ((q11EdgeS001G013082E0LogDown - (1 : Rat)) / (q11EdgeS001G013082E0LogDown + (1 : Rat))) = N3.frac (-305267963829) (1893755291723) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS001G013082E0LogDown = ((q11EdgeS001G013082E0LogDown - (1 : Rat)) / (q11EdgeS001G013082E0LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS001G013082E0LogDown = N3.frac (-305267963829) (1893755291723) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS001G013082E0LogY = N3.frac (-305267963829) (1893755291723) := rfl
  have hInt23 : (1893755291723 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1893755291723 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-305267963829 : Int) * 1893755291723 = (-305267963829 : Int) * 1893755291723 := rfl
  have hBridge26 : logCoordinate q11EdgeS001G013082E0LogDown = q11EdgeS001G013082E0LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS001G013082E0LogH0 : Rat := ((230411425927528577221978740956862719049829838926056307120509635409399851043216565802457420968617381364480399569154581697379628 : Rat) / 228401695495304238804521687934305590617027709890716574538111658767225508231966852299216678998969198628591851061627144641339865)
def q11EdgeS001G013082E0LogH1 : Rat := ((64698856323574070084613942782753821518858227384644823990925510071953964248447639067844505434106211329 : Rat) / 191061357634844444934771350158332375604281858366909402010589644475924722072005671024887216179222075555)
def q11EdgeS001G013082E0LogH2 : Rat := ((3618961528057685424802291388521203586566151403675223506562293073222604735328 : Rat) / 17758402119908195111080869476578624235676665932531831537890872515041018228265)
def q11EdgeS001G013082E0LogH3 : Rat := ((144397822915640666703205151692458169787769161094535 : Rat) / 990344200699367023190545955816691753905992458848957)
def q11EdgeS001G013082E0LogH4 : Rat := ((40288096921880246026467188 : Rat) / 355044601387957618398564171)
def q11EdgeS001G013082E0LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G013082E0LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G013082E0LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G013082E0LogP1 : Rat := ((93188529740303652341241 : Rat) / 3586309104928864832308729)
def q11EdgeS001G013082E0LogP2 : Rat := ((8684102075159458298064807318759021140709420081 : Rat) / 12861612996095675625851246179437555245532369595441)
def q11EdgeS001G013082E0LogP3 : Rat := ((809258704498829842778200077332157385426177246464487538843259029860521 : Rat) / 46125719791969337950859401237866556456303028396186575423093175363742904489)
def q11EdgeS001G013082E0LogP4 : Rat := ((75413628851788809899226550391442528759505797749969354800812033633613734793742301531326046561 : Rat) / 165421088861337181761706796673880844679031912005982166242934757122012746382688892662240014007984481)
def q11EdgeS001G013082E0LogP5 : Rat := ((7027685195079143088455605292867335952107440930194565714864975596937162565719940479113598743682380157681572226522201 : Rat) / 593251157130660360531225163465728806797474571144718375423666646148637683719394421556406958438881035398939872887343232834649)
def q11EdgeS001G013082E0LogP6 : Rat := ((654899650807124400415251120115166734353604432838601467392509829228527005343007678810747727819274131957015273873781556815903047528714391441 : Rat) / 2127582026327271905090185354334718946476051478079906875642373958494160669745367764510263322556042733170814517170181443472976170254425716093776351121)
theorem q11EdgeS001G013082E0LogH6_exact : hsum (q11EdgeS001G013082E0LogY ^ 2) 6 0 = q11EdgeS001G013082E0LogH6 := by
  have hBridge1 : q11EdgeS001G013082E0LogY = N3.frac (-305267963829) (1893755291723) := rfl
  have hInt2 : (1893755291723 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1893755291723 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3586309104928864832308729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-305267963829 : Int) * (-305267963829 : Int) * (3586309104928864832308729 : Int) = (93188529740303652341241 : Int) * 1893755291723 * 1893755291723 := rfl
  have hBridge6 : (q11EdgeS001G013082E0LogY * q11EdgeS001G013082E0LogY) = N3.frac (93188529740303652341241) (3586309104928864832308729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G013082E0LogY ^ 2) = (q11EdgeS001G013082E0LogY * q11EdgeS001G013082E0LogY) := pow_two q11EdgeS001G013082E0LogY
  have hBridge8 : (q11EdgeS001G013082E0LogY ^ 2) = N3.frac (93188529740303652341241) (3586309104928864832308729) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G013082E0LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS001G013082E0LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS001G013082E0LogH5_exact : hsum (q11EdgeS001G013082E0LogY ^ 2) 5 1 = q11EdgeS001G013082E0LogH5 := by
  have hBridge1 : q11EdgeS001G013082E0LogY = N3.frac (-305267963829) (1893755291723) := rfl
  have hInt2 : (1893755291723 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1893755291723 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3586309104928864832308729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-305267963829 : Int) * (-305267963829 : Int) * (3586309104928864832308729 : Int) = (93188529740303652341241 : Int) * 1893755291723 * 1893755291723 := rfl
  have hBridge6 : (q11EdgeS001G013082E0LogY * q11EdgeS001G013082E0LogY) = N3.frac (93188529740303652341241) (3586309104928864832308729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G013082E0LogY ^ 2) = (q11EdgeS001G013082E0LogY * q11EdgeS001G013082E0LogY) := pow_two q11EdgeS001G013082E0LogY
  have hBridge8 : (q11EdgeS001G013082E0LogY ^ 2) = N3.frac (93188529740303652341241) (3586309104928864832308729) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G013082E0LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G013082E0LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (3586309104928864832308729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (93188529740303652341241 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3586309104928864832308729 * 1 := rfl
  have hBridge23 : ((q11EdgeS001G013082E0LogY ^ 2) * q11EdgeS001G013082E0LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G013082E0LogY ^ 2) * q11EdgeS001G013082E0LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G013082E0LogY ^ 2) * q11EdgeS001G013082E0LogH6)) = q11EdgeS001G013082E0LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G013082E0LogY ^ 2) 5 0 q11EdgeS001G013082E0LogH6 q11EdgeS001G013082E0LogH5 q11EdgeS001G013082E0LogH6_exact hBridge32
theorem q11EdgeS001G013082E0LogH4_exact : hsum (q11EdgeS001G013082E0LogY ^ 2) 4 2 = q11EdgeS001G013082E0LogH4 := by
  have hBridge1 : q11EdgeS001G013082E0LogY = N3.frac (-305267963829) (1893755291723) := rfl
  have hInt2 : (1893755291723 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1893755291723 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3586309104928864832308729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-305267963829 : Int) * (-305267963829 : Int) * (3586309104928864832308729 : Int) = (93188529740303652341241 : Int) * 1893755291723 * 1893755291723 := rfl
  have hBridge6 : (q11EdgeS001G013082E0LogY * q11EdgeS001G013082E0LogY) = N3.frac (93188529740303652341241) (3586309104928864832308729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G013082E0LogY ^ 2) = (q11EdgeS001G013082E0LogY * q11EdgeS001G013082E0LogY) := pow_two q11EdgeS001G013082E0LogY
  have hBridge8 : (q11EdgeS001G013082E0LogY ^ 2) = N3.frac (93188529740303652341241) (3586309104928864832308729) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G013082E0LogH4 = N3.frac (40288096921880246026467188) (355044601387957618398564171) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G013082E0LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (3586309104928864832308729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (39449400154217513155396019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (93188529740303652341241 : Int) * (1 : Int) * (39449400154217513155396019 : Int) = (93188529740303652341241 : Int) * 3586309104928864832308729 * 11 := rfl
  have hBridge23 : ((q11EdgeS001G013082E0LogY ^ 2) * q11EdgeS001G013082E0LogH5) = N3.frac (93188529740303652341241) (39449400154217513155396019) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (39449400154217513155396019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (355044601387957618398564171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 39449400154217513155396019 + (93188529740303652341241 : Int) * 9) * (355044601387957618398564171 : Int) = (40288096921880246026467188 : Int) * 9 * 39449400154217513155396019 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G013082E0LogY ^ 2) * q11EdgeS001G013082E0LogH5)) = N3.frac (40288096921880246026467188) (355044601387957618398564171) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (355044601387957618398564171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (355044601387957618398564171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (40288096921880246026467188 : Int) * 355044601387957618398564171 = (40288096921880246026467188 : Int) * 355044601387957618398564171 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G013082E0LogY ^ 2) * q11EdgeS001G013082E0LogH5)) = q11EdgeS001G013082E0LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G013082E0LogY ^ 2) 4 1 q11EdgeS001G013082E0LogH5 q11EdgeS001G013082E0LogH4 q11EdgeS001G013082E0LogH5_exact hBridge32
theorem q11EdgeS001G013082E0LogH3_exact : hsum (q11EdgeS001G013082E0LogY ^ 2) 3 3 = q11EdgeS001G013082E0LogH3 := by
  have hBridge1 : q11EdgeS001G013082E0LogY = N3.frac (-305267963829) (1893755291723) := rfl
  have hInt2 : (1893755291723 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1893755291723 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3586309104928864832308729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-305267963829 : Int) * (-305267963829 : Int) * (3586309104928864832308729 : Int) = (93188529740303652341241 : Int) * 1893755291723 * 1893755291723 := rfl
  have hBridge6 : (q11EdgeS001G013082E0LogY * q11EdgeS001G013082E0LogY) = N3.frac (93188529740303652341241) (3586309104928864832308729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G013082E0LogY ^ 2) = (q11EdgeS001G013082E0LogY * q11EdgeS001G013082E0LogY) := pow_two q11EdgeS001G013082E0LogY
  have hBridge8 : (q11EdgeS001G013082E0LogY ^ 2) = N3.frac (93188529740303652341241) (3586309104928864832308729) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G013082E0LogH3 = N3.frac (144397822915640666703205151692458169787769161094535) (990344200699367023190545955816691753905992458848957) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G013082E0LogH4 = N3.frac (40288096921880246026467188) (355044601387957618398564171) := rfl
  have hInt19 : (3586309104928864832308729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (355044601387957618398564171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (141477742957052431884363707973813107700856065549851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (93188529740303652341241 : Int) * (40288096921880246026467188 : Int) * (141477742957052431884363707973813107700856065549851 : Int) = (417154279798319259834491959806437440987585077812 : Int) * 3586309104928864832308729 * 355044601387957618398564171 := rfl
  have hBridge23 : ((q11EdgeS001G013082E0LogY ^ 2) * q11EdgeS001G013082E0LogH4) = N3.frac (417154279798319259834491959806437440987585077812) (141477742957052431884363707973813107700856065549851) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (141477742957052431884363707973813107700856065549851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (990344200699367023190545955816691753905992458848957 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 141477742957052431884363707973813107700856065549851 + (417154279798319259834491959806437440987585077812 : Int) * 7) * (990344200699367023190545955816691753905992458848957 : Int) = (144397822915640666703205151692458169787769161094535 : Int) * 7 * 141477742957052431884363707973813107700856065549851 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G013082E0LogY ^ 2) * q11EdgeS001G013082E0LogH4)) = N3.frac (144397822915640666703205151692458169787769161094535) (990344200699367023190545955816691753905992458848957) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (990344200699367023190545955816691753905992458848957 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (990344200699367023190545955816691753905992458848957 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (144397822915640666703205151692458169787769161094535 : Int) * 990344200699367023190545955816691753905992458848957 = (144397822915640666703205151692458169787769161094535 : Int) * 990344200699367023190545955816691753905992458848957 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G013082E0LogY ^ 2) * q11EdgeS001G013082E0LogH4)) = q11EdgeS001G013082E0LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G013082E0LogY ^ 2) 3 2 q11EdgeS001G013082E0LogH4 q11EdgeS001G013082E0LogH3 q11EdgeS001G013082E0LogH4_exact hBridge32
theorem q11EdgeS001G013082E0LogH2_exact : hsum (q11EdgeS001G013082E0LogY ^ 2) 2 4 = q11EdgeS001G013082E0LogH2 := by
  have hBridge1 : q11EdgeS001G013082E0LogY = N3.frac (-305267963829) (1893755291723) := rfl
  have hInt2 : (1893755291723 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1893755291723 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3586309104928864832308729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-305267963829 : Int) * (-305267963829 : Int) * (3586309104928864832308729 : Int) = (93188529740303652341241 : Int) * 1893755291723 * 1893755291723 := rfl
  have hBridge6 : (q11EdgeS001G013082E0LogY * q11EdgeS001G013082E0LogY) = N3.frac (93188529740303652341241) (3586309104928864832308729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G013082E0LogY ^ 2) = (q11EdgeS001G013082E0LogY * q11EdgeS001G013082E0LogY) := pow_two q11EdgeS001G013082E0LogY
  have hBridge8 : (q11EdgeS001G013082E0LogY ^ 2) = N3.frac (93188529740303652341241) (3586309104928864832308729) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G013082E0LogH2 = N3.frac (3618961528057685424802291388521203586566151403675223506562293073222604735328) (17758402119908195111080869476578624235676665932531831537890872515041018228265) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G013082E0LogH3 = N3.frac (144397822915640666703205151692458169787769161094535) (990344200699367023190545955816691753905992458848957) := rfl
  have hInt19 : (3586309104928864832308729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (990344200699367023190545955816691753905992458848957 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3551680423981639022216173895315724847135333186506366307578174503008203645653 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (93188529740303652341241 : Int) * (144397822915640666703205151692458169787769161094535 : Int) * (3551680423981639022216173895315724847135333186506366307578174503008203645653 : Int) = (13456220815209280517223498641095747886163643433771439796823714042880217935 : Int) * 3586309104928864832308729 * 990344200699367023190545955816691753905992458848957 := rfl
  have hBridge23 : ((q11EdgeS001G013082E0LogY ^ 2) * q11EdgeS001G013082E0LogH3) = N3.frac (13456220815209280517223498641095747886163643433771439796823714042880217935) (3551680423981639022216173895315724847135333186506366307578174503008203645653) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3551680423981639022216173895315724847135333186506366307578174503008203645653 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (17758402119908195111080869476578624235676665932531831537890872515041018228265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3551680423981639022216173895315724847135333186506366307578174503008203645653 + (13456220815209280517223498641095747886163643433771439796823714042880217935 : Int) * 5) * (17758402119908195111080869476578624235676665932531831537890872515041018228265 : Int) = (3618961528057685424802291388521203586566151403675223506562293073222604735328 : Int) * 5 * 3551680423981639022216173895315724847135333186506366307578174503008203645653 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G013082E0LogY ^ 2) * q11EdgeS001G013082E0LogH3)) = N3.frac (3618961528057685424802291388521203586566151403675223506562293073222604735328) (17758402119908195111080869476578624235676665932531831537890872515041018228265) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (17758402119908195111080869476578624235676665932531831537890872515041018228265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (17758402119908195111080869476578624235676665932531831537890872515041018228265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3618961528057685424802291388521203586566151403675223506562293073222604735328 : Int) * 17758402119908195111080869476578624235676665932531831537890872515041018228265 = (3618961528057685424802291388521203586566151403675223506562293073222604735328 : Int) * 17758402119908195111080869476578624235676665932531831537890872515041018228265 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G013082E0LogY ^ 2) * q11EdgeS001G013082E0LogH3)) = q11EdgeS001G013082E0LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G013082E0LogY ^ 2) 2 3 q11EdgeS001G013082E0LogH3 q11EdgeS001G013082E0LogH2 q11EdgeS001G013082E0LogH3_exact hBridge32
theorem q11EdgeS001G013082E0LogH1_exact : hsum (q11EdgeS001G013082E0LogY ^ 2) 1 5 = q11EdgeS001G013082E0LogH1 := by
  have hBridge1 : q11EdgeS001G013082E0LogY = N3.frac (-305267963829) (1893755291723) := rfl
  have hInt2 : (1893755291723 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1893755291723 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3586309104928864832308729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-305267963829 : Int) * (-305267963829 : Int) * (3586309104928864832308729 : Int) = (93188529740303652341241 : Int) * 1893755291723 * 1893755291723 := rfl
  have hBridge6 : (q11EdgeS001G013082E0LogY * q11EdgeS001G013082E0LogY) = N3.frac (93188529740303652341241) (3586309104928864832308729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G013082E0LogY ^ 2) = (q11EdgeS001G013082E0LogY * q11EdgeS001G013082E0LogY) := pow_two q11EdgeS001G013082E0LogY
  have hBridge8 : (q11EdgeS001G013082E0LogY ^ 2) = N3.frac (93188529740303652341241) (3586309104928864832308729) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G013082E0LogH1 = N3.frac (64698856323574070084613942782753821518858227384644823990925510071953964248447639067844505434106211329) (191061357634844444934771350158332375604281858366909402010589644475924722072005671024887216179222075555) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G013082E0LogH2 = N3.frac (3618961528057685424802291388521203586566151403675223506562293073222604735328) (17758402119908195111080869476578624235676665932531831537890872515041018228265) := rfl
  have hInt19 : (3586309104928864832308729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (17758402119908195111080869476578624235676665932531831537890872515041018228265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (63687119211614814978257116719444125201427286122303134003529881491974907357335223674962405393074025185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (93188529740303652341241 : Int) * (3618961528057685424802291388521203586566151403675223506562293073222604735328 : Int) * (63687119211614814978257116719444125201427286122303134003529881491974907357335223674962405393074025185 : Int) = (337245703986418368785608687769898772476980420780563329131876193326352297037471797627366680344062048 : Int) * 3586309104928864832308729 * 17758402119908195111080869476578624235676665932531831537890872515041018228265 := rfl
  have hBridge23 : ((q11EdgeS001G013082E0LogY ^ 2) * q11EdgeS001G013082E0LogH2) = N3.frac (337245703986418368785608687769898772476980420780563329131876193326352297037471797627366680344062048) (63687119211614814978257116719444125201427286122303134003529881491974907357335223674962405393074025185) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (63687119211614814978257116719444125201427286122303134003529881491974907357335223674962405393074025185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (191061357634844444934771350158332375604281858366909402010589644475924722072005671024887216179222075555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 63687119211614814978257116719444125201427286122303134003529881491974907357335223674962405393074025185 + (337245703986418368785608687769898772476980420780563329131876193326352297037471797627366680344062048 : Int) * 3) * (191061357634844444934771350158332375604281858366909402010589644475924722072005671024887216179222075555 : Int) = (64698856323574070084613942782753821518858227384644823990925510071953964248447639067844505434106211329 : Int) * 3 * 63687119211614814978257116719444125201427286122303134003529881491974907357335223674962405393074025185 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G013082E0LogY ^ 2) * q11EdgeS001G013082E0LogH2)) = N3.frac (64698856323574070084613942782753821518858227384644823990925510071953964248447639067844505434106211329) (191061357634844444934771350158332375604281858366909402010589644475924722072005671024887216179222075555) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (191061357634844444934771350158332375604281858366909402010589644475924722072005671024887216179222075555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (191061357634844444934771350158332375604281858366909402010589644475924722072005671024887216179222075555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (64698856323574070084613942782753821518858227384644823990925510071953964248447639067844505434106211329 : Int) * 191061357634844444934771350158332375604281858366909402010589644475924722072005671024887216179222075555 = (64698856323574070084613942782753821518858227384644823990925510071953964248447639067844505434106211329 : Int) * 191061357634844444934771350158332375604281858366909402010589644475924722072005671024887216179222075555 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G013082E0LogY ^ 2) * q11EdgeS001G013082E0LogH2)) = q11EdgeS001G013082E0LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G013082E0LogY ^ 2) 1 4 q11EdgeS001G013082E0LogH2 q11EdgeS001G013082E0LogH1 q11EdgeS001G013082E0LogH2_exact hBridge32
theorem q11EdgeS001G013082E0LogH0_exact : hsum (q11EdgeS001G013082E0LogY ^ 2) 0 6 = q11EdgeS001G013082E0LogH0 := by
  have hBridge1 : q11EdgeS001G013082E0LogY = N3.frac (-305267963829) (1893755291723) := rfl
  have hInt2 : (1893755291723 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1893755291723 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3586309104928864832308729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-305267963829 : Int) * (-305267963829 : Int) * (3586309104928864832308729 : Int) = (93188529740303652341241 : Int) * 1893755291723 * 1893755291723 := rfl
  have hBridge6 : (q11EdgeS001G013082E0LogY * q11EdgeS001G013082E0LogY) = N3.frac (93188529740303652341241) (3586309104928864832308729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G013082E0LogY ^ 2) = (q11EdgeS001G013082E0LogY * q11EdgeS001G013082E0LogY) := pow_two q11EdgeS001G013082E0LogY
  have hBridge8 : (q11EdgeS001G013082E0LogY ^ 2) = N3.frac (93188529740303652341241) (3586309104928864832308729) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G013082E0LogH0 = N3.frac (230411425927528577221978740956862719049829838926056307120509635409399851043216565802457420968617381364480399569154581697379628) (228401695495304238804521687934305590617027709890716574538111658767225508231966852299216678998969198628591851061627144641339865) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G013082E0LogH1 = N3.frac (64698856323574070084613942782753821518858227384644823990925510071953964248447639067844505434106211329) (191061357634844444934771350158332375604281858366909402010589644475924722072005671024887216179222075555) := rfl
  have hInt19 : (3586309104928864832308729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (191061357634844444934771350158332375604281858366909402010589644475924722072005671024887216179222075555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (228401695495304238804521687934305590617027709890716574538111658767225508231966852299216678998969198628591851061627144641339865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (93188529740303652341241 : Int) * (64698856323574070084613942782753821518858227384644823990925510071953964248447639067844505434106211329 : Int) * (228401695495304238804521687934305590617027709890716574538111658767225508231966852299216678998969198628591851061627144641339865 : Int) = (2009730432224338417457053022557128432802129035339732582397976642174342811249713503240741969648182735888548507527437056039763 : Int) * 3586309104928864832308729 * 191061357634844444934771350158332375604281858366909402010589644475924722072005671024887216179222075555 := rfl
  have hBridge23 : ((q11EdgeS001G013082E0LogY ^ 2) * q11EdgeS001G013082E0LogH1) = N3.frac (2009730432224338417457053022557128432802129035339732582397976642174342811249713503240741969648182735888548507527437056039763) (228401695495304238804521687934305590617027709890716574538111658767225508231966852299216678998969198628591851061627144641339865) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (228401695495304238804521687934305590617027709890716574538111658767225508231966852299216678998969198628591851061627144641339865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (228401695495304238804521687934305590617027709890716574538111658767225508231966852299216678998969198628591851061627144641339865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 228401695495304238804521687934305590617027709890716574538111658767225508231966852299216678998969198628591851061627144641339865 + (2009730432224338417457053022557128432802129035339732582397976642174342811249713503240741969648182735888548507527437056039763 : Int) * 1) * (228401695495304238804521687934305590617027709890716574538111658767225508231966852299216678998969198628591851061627144641339865 : Int) = (230411425927528577221978740956862719049829838926056307120509635409399851043216565802457420968617381364480399569154581697379628 : Int) * 1 * 228401695495304238804521687934305590617027709890716574538111658767225508231966852299216678998969198628591851061627144641339865 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G013082E0LogY ^ 2) * q11EdgeS001G013082E0LogH1)) = N3.frac (230411425927528577221978740956862719049829838926056307120509635409399851043216565802457420968617381364480399569154581697379628) (228401695495304238804521687934305590617027709890716574538111658767225508231966852299216678998969198628591851061627144641339865) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (228401695495304238804521687934305590617027709890716574538111658767225508231966852299216678998969198628591851061627144641339865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (228401695495304238804521687934305590617027709890716574538111658767225508231966852299216678998969198628591851061627144641339865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (230411425927528577221978740956862719049829838926056307120509635409399851043216565802457420968617381364480399569154581697379628 : Int) * 228401695495304238804521687934305590617027709890716574538111658767225508231966852299216678998969198628591851061627144641339865 = (230411425927528577221978740956862719049829838926056307120509635409399851043216565802457420968617381364480399569154581697379628 : Int) * 228401695495304238804521687934305590617027709890716574538111658767225508231966852299216678998969198628591851061627144641339865 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G013082E0LogY ^ 2) * q11EdgeS001G013082E0LogH1)) = q11EdgeS001G013082E0LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G013082E0LogY ^ 2) 0 5 q11EdgeS001G013082E0LogH1 q11EdgeS001G013082E0LogH0 q11EdgeS001G013082E0LogH1_exact hBridge32
theorem q11EdgeS001G013082E0LogP0_exact : (q11EdgeS001G013082E0LogY ^ 2) ^ (0 : Nat) = q11EdgeS001G013082E0LogP0 := by
  have hBridge1 : q11EdgeS001G013082E0LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G013082E0LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS001G013082E0LogP1_exact : (q11EdgeS001G013082E0LogY ^ 2) ^ (1 : Nat) = q11EdgeS001G013082E0LogP1 := by
  have hBridge1 : q11EdgeS001G013082E0LogP1 = N3.frac (93188529740303652341241) (3586309104928864832308729) := rfl
  have hBridge2 : q11EdgeS001G013082E0LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G013082E0LogY = N3.frac (-305267963829) (1893755291723) := rfl
  have hInt4 : (1893755291723 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1893755291723 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3586309104928864832308729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-305267963829 : Int) * (-305267963829 : Int) * (3586309104928864832308729 : Int) = (93188529740303652341241 : Int) * 1893755291723 * 1893755291723 := rfl
  have hBridge8 : (q11EdgeS001G013082E0LogY * q11EdgeS001G013082E0LogY) = N3.frac (93188529740303652341241) (3586309104928864832308729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G013082E0LogY ^ 2) = (q11EdgeS001G013082E0LogY * q11EdgeS001G013082E0LogY) := pow_two q11EdgeS001G013082E0LogY
  have hBridge10 : (q11EdgeS001G013082E0LogY ^ 2) = N3.frac (93188529740303652341241) (3586309104928864832308729) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3586309104928864832308729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3586309104928864832308729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (93188529740303652341241 : Int) * (3586309104928864832308729 : Int) = (93188529740303652341241 : Int) * 1 * 3586309104928864832308729 := rfl
  have hBridge15 : (q11EdgeS001G013082E0LogP0 * (q11EdgeS001G013082E0LogY ^ 2)) = N3.frac (93188529740303652341241) (3586309104928864832308729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3586309104928864832308729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3586309104928864832308729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (93188529740303652341241 : Int) * 3586309104928864832308729 = (93188529740303652341241 : Int) * 3586309104928864832308729 := rfl
  have hBridge19 : (q11EdgeS001G013082E0LogP0 * (q11EdgeS001G013082E0LogY ^ 2)) = q11EdgeS001G013082E0LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G013082E0LogY ^ 2) 0 q11EdgeS001G013082E0LogP0 q11EdgeS001G013082E0LogP1 q11EdgeS001G013082E0LogP0_exact hBridge19
theorem q11EdgeS001G013082E0LogP2_exact : (q11EdgeS001G013082E0LogY ^ 2) ^ (2 : Nat) = q11EdgeS001G013082E0LogP2 := by
  have hBridge1 : q11EdgeS001G013082E0LogP2 = N3.frac (8684102075159458298064807318759021140709420081) (12861612996095675625851246179437555245532369595441) := rfl
  have hBridge2 : q11EdgeS001G013082E0LogP1 = N3.frac (93188529740303652341241) (3586309104928864832308729) := rfl
  have hBridge3 : q11EdgeS001G013082E0LogY = N3.frac (-305267963829) (1893755291723) := rfl
  have hInt4 : (1893755291723 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1893755291723 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3586309104928864832308729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-305267963829 : Int) * (-305267963829 : Int) * (3586309104928864832308729 : Int) = (93188529740303652341241 : Int) * 1893755291723 * 1893755291723 := rfl
  have hBridge8 : (q11EdgeS001G013082E0LogY * q11EdgeS001G013082E0LogY) = N3.frac (93188529740303652341241) (3586309104928864832308729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G013082E0LogY ^ 2) = (q11EdgeS001G013082E0LogY * q11EdgeS001G013082E0LogY) := pow_two q11EdgeS001G013082E0LogY
  have hBridge10 : (q11EdgeS001G013082E0LogY ^ 2) = N3.frac (93188529740303652341241) (3586309104928864832308729) := hBridge9.trans hBridge8
  have hInt11 : (3586309104928864832308729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3586309104928864832308729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (12861612996095675625851246179437555245532369595441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (93188529740303652341241 : Int) * (93188529740303652341241 : Int) * (12861612996095675625851246179437555245532369595441 : Int) = (8684102075159458298064807318759021140709420081 : Int) * 3586309104928864832308729 * 3586309104928864832308729 := rfl
  have hBridge15 : (q11EdgeS001G013082E0LogP1 * (q11EdgeS001G013082E0LogY ^ 2)) = N3.frac (8684102075159458298064807318759021140709420081) (12861612996095675625851246179437555245532369595441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (12861612996095675625851246179437555245532369595441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (12861612996095675625851246179437555245532369595441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8684102075159458298064807318759021140709420081 : Int) * 12861612996095675625851246179437555245532369595441 = (8684102075159458298064807318759021140709420081 : Int) * 12861612996095675625851246179437555245532369595441 := rfl
  have hBridge19 : (q11EdgeS001G013082E0LogP1 * (q11EdgeS001G013082E0LogY ^ 2)) = q11EdgeS001G013082E0LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G013082E0LogY ^ 2) 1 q11EdgeS001G013082E0LogP1 q11EdgeS001G013082E0LogP2 q11EdgeS001G013082E0LogP1_exact hBridge19
theorem q11EdgeS001G013082E0LogP3_exact : (q11EdgeS001G013082E0LogY ^ 2) ^ (3 : Nat) = q11EdgeS001G013082E0LogP3 := by
  have hBridge1 : q11EdgeS001G013082E0LogP3 = N3.frac (809258704498829842778200077332157385426177246464487538843259029860521) (46125719791969337950859401237866556456303028396186575423093175363742904489) := rfl
  have hBridge2 : q11EdgeS001G013082E0LogP2 = N3.frac (8684102075159458298064807318759021140709420081) (12861612996095675625851246179437555245532369595441) := rfl
  have hBridge3 : q11EdgeS001G013082E0LogY = N3.frac (-305267963829) (1893755291723) := rfl
  have hInt4 : (1893755291723 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1893755291723 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3586309104928864832308729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-305267963829 : Int) * (-305267963829 : Int) * (3586309104928864832308729 : Int) = (93188529740303652341241 : Int) * 1893755291723 * 1893755291723 := rfl
  have hBridge8 : (q11EdgeS001G013082E0LogY * q11EdgeS001G013082E0LogY) = N3.frac (93188529740303652341241) (3586309104928864832308729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G013082E0LogY ^ 2) = (q11EdgeS001G013082E0LogY * q11EdgeS001G013082E0LogY) := pow_two q11EdgeS001G013082E0LogY
  have hBridge10 : (q11EdgeS001G013082E0LogY ^ 2) = N3.frac (93188529740303652341241) (3586309104928864832308729) := hBridge9.trans hBridge8
  have hInt11 : (12861612996095675625851246179437555245532369595441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3586309104928864832308729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (46125719791969337950859401237866556456303028396186575423093175363742904489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (8684102075159458298064807318759021140709420081 : Int) * (93188529740303652341241 : Int) * (46125719791969337950859401237866556456303028396186575423093175363742904489 : Int) = (809258704498829842778200077332157385426177246464487538843259029860521 : Int) * 12861612996095675625851246179437555245532369595441 * 3586309104928864832308729 := rfl
  have hBridge15 : (q11EdgeS001G013082E0LogP2 * (q11EdgeS001G013082E0LogY ^ 2)) = N3.frac (809258704498829842778200077332157385426177246464487538843259029860521) (46125719791969337950859401237866556456303028396186575423093175363742904489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (46125719791969337950859401237866556456303028396186575423093175363742904489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (46125719791969337950859401237866556456303028396186575423093175363742904489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (809258704498829842778200077332157385426177246464487538843259029860521 : Int) * 46125719791969337950859401237866556456303028396186575423093175363742904489 = (809258704498829842778200077332157385426177246464487538843259029860521 : Int) * 46125719791969337950859401237866556456303028396186575423093175363742904489 := rfl
  have hBridge19 : (q11EdgeS001G013082E0LogP2 * (q11EdgeS001G013082E0LogY ^ 2)) = q11EdgeS001G013082E0LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G013082E0LogY ^ 2) 2 q11EdgeS001G013082E0LogP2 q11EdgeS001G013082E0LogP3 q11EdgeS001G013082E0LogP2_exact hBridge19
theorem q11EdgeS001G013082E0LogP4_exact : (q11EdgeS001G013082E0LogY ^ 2) ^ (4 : Nat) = q11EdgeS001G013082E0LogP4 := by
  have hBridge1 : q11EdgeS001G013082E0LogP4 = N3.frac (75413628851788809899226550391442528759505797749969354800812033633613734793742301531326046561) (165421088861337181761706796673880844679031912005982166242934757122012746382688892662240014007984481) := rfl
  have hBridge2 : q11EdgeS001G013082E0LogP3 = N3.frac (809258704498829842778200077332157385426177246464487538843259029860521) (46125719791969337950859401237866556456303028396186575423093175363742904489) := rfl
  have hBridge3 : q11EdgeS001G013082E0LogY = N3.frac (-305267963829) (1893755291723) := rfl
  have hInt4 : (1893755291723 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1893755291723 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3586309104928864832308729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-305267963829 : Int) * (-305267963829 : Int) * (3586309104928864832308729 : Int) = (93188529740303652341241 : Int) * 1893755291723 * 1893755291723 := rfl
  have hBridge8 : (q11EdgeS001G013082E0LogY * q11EdgeS001G013082E0LogY) = N3.frac (93188529740303652341241) (3586309104928864832308729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G013082E0LogY ^ 2) = (q11EdgeS001G013082E0LogY * q11EdgeS001G013082E0LogY) := pow_two q11EdgeS001G013082E0LogY
  have hBridge10 : (q11EdgeS001G013082E0LogY ^ 2) = N3.frac (93188529740303652341241) (3586309104928864832308729) := hBridge9.trans hBridge8
  have hInt11 : (46125719791969337950859401237866556456303028396186575423093175363742904489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3586309104928864832308729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (165421088861337181761706796673880844679031912005982166242934757122012746382688892662240014007984481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (809258704498829842778200077332157385426177246464487538843259029860521 : Int) * (93188529740303652341241 : Int) * (165421088861337181761706796673880844679031912005982166242934757122012746382688892662240014007984481 : Int) = (75413628851788809899226550391442528759505797749969354800812033633613734793742301531326046561 : Int) * 46125719791969337950859401237866556456303028396186575423093175363742904489 * 3586309104928864832308729 := rfl
  have hBridge15 : (q11EdgeS001G013082E0LogP3 * (q11EdgeS001G013082E0LogY ^ 2)) = N3.frac (75413628851788809899226550391442528759505797749969354800812033633613734793742301531326046561) (165421088861337181761706796673880844679031912005982166242934757122012746382688892662240014007984481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (165421088861337181761706796673880844679031912005982166242934757122012746382688892662240014007984481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (165421088861337181761706796673880844679031912005982166242934757122012746382688892662240014007984481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (75413628851788809899226550391442528759505797749969354800812033633613734793742301531326046561 : Int) * 165421088861337181761706796673880844679031912005982166242934757122012746382688892662240014007984481 = (75413628851788809899226550391442528759505797749969354800812033633613734793742301531326046561 : Int) * 165421088861337181761706796673880844679031912005982166242934757122012746382688892662240014007984481 := rfl
  have hBridge19 : (q11EdgeS001G013082E0LogP3 * (q11EdgeS001G013082E0LogY ^ 2)) = q11EdgeS001G013082E0LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G013082E0LogY ^ 2) 3 q11EdgeS001G013082E0LogP3 q11EdgeS001G013082E0LogP4 q11EdgeS001G013082E0LogP3_exact hBridge19
theorem q11EdgeS001G013082E0LogP5_exact : (q11EdgeS001G013082E0LogY ^ 2) ^ (5 : Nat) = q11EdgeS001G013082E0LogP5 := by
  have hBridge1 : q11EdgeS001G013082E0LogP5 = N3.frac (7027685195079143088455605292867335952107440930194565714864975596937162565719940479113598743682380157681572226522201) (593251157130660360531225163465728806797474571144718375423666646148637683719394421556406958438881035398939872887343232834649) := rfl
  have hBridge2 : q11EdgeS001G013082E0LogP4 = N3.frac (75413628851788809899226550391442528759505797749969354800812033633613734793742301531326046561) (165421088861337181761706796673880844679031912005982166242934757122012746382688892662240014007984481) := rfl
  have hBridge3 : q11EdgeS001G013082E0LogY = N3.frac (-305267963829) (1893755291723) := rfl
  have hInt4 : (1893755291723 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1893755291723 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3586309104928864832308729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-305267963829 : Int) * (-305267963829 : Int) * (3586309104928864832308729 : Int) = (93188529740303652341241 : Int) * 1893755291723 * 1893755291723 := rfl
  have hBridge8 : (q11EdgeS001G013082E0LogY * q11EdgeS001G013082E0LogY) = N3.frac (93188529740303652341241) (3586309104928864832308729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G013082E0LogY ^ 2) = (q11EdgeS001G013082E0LogY * q11EdgeS001G013082E0LogY) := pow_two q11EdgeS001G013082E0LogY
  have hBridge10 : (q11EdgeS001G013082E0LogY ^ 2) = N3.frac (93188529740303652341241) (3586309104928864832308729) := hBridge9.trans hBridge8
  have hInt11 : (165421088861337181761706796673880844679031912005982166242934757122012746382688892662240014007984481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3586309104928864832308729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (593251157130660360531225163465728806797474571144718375423666646148637683719394421556406958438881035398939872887343232834649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (75413628851788809899226550391442528759505797749969354800812033633613734793742301531326046561 : Int) * (93188529740303652341241 : Int) * (593251157130660360531225163465728806797474571144718375423666646148637683719394421556406958438881035398939872887343232834649 : Int) = (7027685195079143088455605292867335952107440930194565714864975596937162565719940479113598743682380157681572226522201 : Int) * 165421088861337181761706796673880844679031912005982166242934757122012746382688892662240014007984481 * 3586309104928864832308729 := rfl
  have hBridge15 : (q11EdgeS001G013082E0LogP4 * (q11EdgeS001G013082E0LogY ^ 2)) = N3.frac (7027685195079143088455605292867335952107440930194565714864975596937162565719940479113598743682380157681572226522201) (593251157130660360531225163465728806797474571144718375423666646148637683719394421556406958438881035398939872887343232834649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (593251157130660360531225163465728806797474571144718375423666646148637683719394421556406958438881035398939872887343232834649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (593251157130660360531225163465728806797474571144718375423666646148637683719394421556406958438881035398939872887343232834649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (7027685195079143088455605292867335952107440930194565714864975596937162565719940479113598743682380157681572226522201 : Int) * 593251157130660360531225163465728806797474571144718375423666646148637683719394421556406958438881035398939872887343232834649 = (7027685195079143088455605292867335952107440930194565714864975596937162565719940479113598743682380157681572226522201 : Int) * 593251157130660360531225163465728806797474571144718375423666646148637683719394421556406958438881035398939872887343232834649 := rfl
  have hBridge19 : (q11EdgeS001G013082E0LogP4 * (q11EdgeS001G013082E0LogY ^ 2)) = q11EdgeS001G013082E0LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G013082E0LogY ^ 2) 4 q11EdgeS001G013082E0LogP4 q11EdgeS001G013082E0LogP5 q11EdgeS001G013082E0LogP4_exact hBridge19
theorem q11EdgeS001G013082E0LogP6_exact : (q11EdgeS001G013082E0LogY ^ 2) ^ (6 : Nat) = q11EdgeS001G013082E0LogP6 := by
  have hBridge1 : q11EdgeS001G013082E0LogP6 = N3.frac (654899650807124400415251120115166734353604432838601467392509829228527005343007678810747727819274131957015273873781556815903047528714391441) (2127582026327271905090185354334718946476051478079906875642373958494160669745367764510263322556042733170814517170181443472976170254425716093776351121) := rfl
  have hBridge2 : q11EdgeS001G013082E0LogP5 = N3.frac (7027685195079143088455605292867335952107440930194565714864975596937162565719940479113598743682380157681572226522201) (593251157130660360531225163465728806797474571144718375423666646148637683719394421556406958438881035398939872887343232834649) := rfl
  have hBridge3 : q11EdgeS001G013082E0LogY = N3.frac (-305267963829) (1893755291723) := rfl
  have hInt4 : (1893755291723 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1893755291723 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3586309104928864832308729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-305267963829 : Int) * (-305267963829 : Int) * (3586309104928864832308729 : Int) = (93188529740303652341241 : Int) * 1893755291723 * 1893755291723 := rfl
  have hBridge8 : (q11EdgeS001G013082E0LogY * q11EdgeS001G013082E0LogY) = N3.frac (93188529740303652341241) (3586309104928864832308729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G013082E0LogY ^ 2) = (q11EdgeS001G013082E0LogY * q11EdgeS001G013082E0LogY) := pow_two q11EdgeS001G013082E0LogY
  have hBridge10 : (q11EdgeS001G013082E0LogY ^ 2) = N3.frac (93188529740303652341241) (3586309104928864832308729) := hBridge9.trans hBridge8
  have hInt11 : (593251157130660360531225163465728806797474571144718375423666646148637683719394421556406958438881035398939872887343232834649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3586309104928864832308729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2127582026327271905090185354334718946476051478079906875642373958494160669745367764510263322556042733170814517170181443472976170254425716093776351121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7027685195079143088455605292867335952107440930194565714864975596937162565719940479113598743682380157681572226522201 : Int) * (93188529740303652341241 : Int) * (2127582026327271905090185354334718946476051478079906875642373958494160669745367764510263322556042733170814517170181443472976170254425716093776351121 : Int) = (654899650807124400415251120115166734353604432838601467392509829228527005343007678810747727819274131957015273873781556815903047528714391441 : Int) * 593251157130660360531225163465728806797474571144718375423666646148637683719394421556406958438881035398939872887343232834649 * 3586309104928864832308729 := rfl
  have hBridge15 : (q11EdgeS001G013082E0LogP5 * (q11EdgeS001G013082E0LogY ^ 2)) = N3.frac (654899650807124400415251120115166734353604432838601467392509829228527005343007678810747727819274131957015273873781556815903047528714391441) (2127582026327271905090185354334718946476051478079906875642373958494160669745367764510263322556042733170814517170181443472976170254425716093776351121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2127582026327271905090185354334718946476051478079906875642373958494160669745367764510263322556042733170814517170181443472976170254425716093776351121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2127582026327271905090185354334718946476051478079906875642373958494160669745367764510263322556042733170814517170181443472976170254425716093776351121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (654899650807124400415251120115166734353604432838601467392509829228527005343007678810747727819274131957015273873781556815903047528714391441 : Int) * 2127582026327271905090185354334718946476051478079906875642373958494160669745367764510263322556042733170814517170181443472976170254425716093776351121 = (654899650807124400415251120115166734353604432838601467392509829228527005343007678810747727819274131957015273873781556815903047528714391441 : Int) * 2127582026327271905090185354334718946476051478079906875642373958494160669745367764510263322556042733170814517170181443472976170254425716093776351121 := rfl
  have hBridge19 : (q11EdgeS001G013082E0LogP5 * (q11EdgeS001G013082E0LogY ^ 2)) = q11EdgeS001G013082E0LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G013082E0LogY ^ 2) 5 q11EdgeS001G013082E0LogP5 q11EdgeS001G013082E0LogP6 q11EdgeS001G013082E0LogP5_exact hBridge19
def q11EdgeS001G013082E0LogPositive : QI := ⟨((1928774789373 : Rat) / 1099511627776), ((1928774789599 : Rat) / 1099511627776)⟩
theorem q11EdgeS001G013082E0LogPositive_exact : logPos q11EdgeS001G013082E0LogArgument q11EdgeS001G013082E0LogK = q11EdgeS001G013082E0LogPositive := by
  refine q11LogPos082_exact q11EdgeS001G013082E0LogArgument q11EdgeS001G013082E0LogK q11EdgeS001G013082E0LogDown q11EdgeS001G013082E0LogUp q11EdgeS001G013082E0LogY q11EdgeS001G013082E0LogH0 q11EdgeS001G013082E0LogP6 q11EdgeS001G013082E0LogPositive
    q11EdgeS001G013082E0LogDown_exact q11EdgeS001G013082E0LogUp_exact q11EdgeS001G013082E0LogY_exact q11EdgeS001G013082E0LogH0_exact q11EdgeS001G013082E0LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G013082E0LogDown = N3.frac (794243663947) (1099511627776) := rfl
  have hBridge5 : q11EdgeS001G013082E0LogUp = N3.frac (198560915987) (274877906944) := rfl
  have hBridge6 : q11EdgeS001G013082E0LogY = N3.frac (-305267963829) (1893755291723) := rfl
  have hBridge7 : q11EdgeS001G013082E0LogH0 = N3.frac (230411425927528577221978740956862719049829838926056307120509635409399851043216565802457420968617381364480399569154581697379628) (228401695495304238804521687934305590617027709890716574538111658767225508231966852299216678998969198628591851061627144641339865) := rfl
  have hBridge8 : q11EdgeS001G013082E0LogP6 = N3.frac (654899650807124400415251120115166734353604432838601467392509829228527005343007678810747727819274131957015273873781556815903047528714391441) (2127582026327271905090185354334718946476051478079906875642373958494160669745367764510263322556042733170814517170181443472976170254425716093776351121) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (794243663947 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 794243663946 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS001G013082E0LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1893755291723 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1893755291722 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-305267963829 : Int) * 1 < (0 : Int) * 1893755291723 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 305267963828 rfl
  have hBridge16 : q11EdgeS001G013082E0LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS001G013082E0LogY) = N3.frac (305267963829) (1893755291723) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-305267963829) (1893755291723))
  have hInt18 : (1893755291723 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (228401695495304238804521687934305590617027709890716574538111658767225508231966852299216678998969198628591851061627144641339865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (432536919482737693733895425905511253018379122315268579063932918330274572893155324329969135222080162365180492435912280551316092248664437395 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-305267963829 : Int) * (230411425927528577221978740956862719049829838926056307120509635409399851043216565802457420968617381364480399569154581697379628 : Int) * (432536919482737693733895425905511253018379122315268579063932918330274572893155324329969135222080162365180492435912280551316092248664437395 : Int) = (-70337226835833106486762839598226529368222044517884252967681050526202651334858622525198170343560516918512901281056148029705309704385475612 : Int) * 1893755291723 * 228401695495304238804521687934305590617027709890716574538111658767225508231966852299216678998969198628591851061627144641339865 := rfl
  have hBridge22 : (q11EdgeS001G013082E0LogY * q11EdgeS001G013082E0LogH0) = N3.frac (-70337226835833106486762839598226529368222044517884252967681050526202651334858622525198170343560516918512901281056148029705309704385475612) (432536919482737693733895425905511253018379122315268579063932918330274572893155324329969135222080162365180492435912280551316092248664437395) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (432536919482737693733895425905511253018379122315268579063932918330274572893155324329969135222080162365180492435912280551316092248664437395 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (432536919482737693733895425905511253018379122315268579063932918330274572893155324329969135222080162365180492435912280551316092248664437395 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-70337226835833106486762839598226529368222044517884252967681050526202651334858622525198170343560516918512901281056148029705309704385475612 : Int) * (432536919482737693733895425905511253018379122315268579063932918330274572893155324329969135222080162365180492435912280551316092248664437395 : Int) = (-140674453671666212973525679196453058736444089035768505935362101052405302669717245050396340687121033837025802562112296059410619408770951224 : Int) * 1 * 432536919482737693733895425905511253018379122315268579063932918330274572893155324329969135222080162365180492435912280551316092248664437395 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS001G013082E0LogY * q11EdgeS001G013082E0LogH0)) = N3.frac (-140674453671666212973525679196453058736444089035768505935362101052405302669717245050396340687121033837025802562112296059410619408770951224) (432536919482737693733895425905511253018379122315268579063932918330274572893155324329969135222080162365180492435912280551316092248664437395) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1893755291723 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (2127582026327271905090185354334718946476051478079906875642373958494160669745367764510263322556042733170814517170181443472976170254425716093776351121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4029119720932014272894805934322287801070970089704379385186797378788367532925671991008054084634665952172350094753140351921007221567197287113002609841867833071483 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (305267963829 : Int) * (654899650807124400415251120115166734353604432838601467392509829228527005343007678810747727819274131957015273873781556815903047528714391441 : Int) * (4029119720932014272894805934322287801070970089704379385186797378788367532925671991008054084634665952172350094753140351921007221567197287113002609841867833071483 : Int) = (199919882914213982121466191515268452976960169699548252542923013494460948841998957833268587112378112763289511607702076997524399924966452685282935187589 : Int) * 1893755291723 * 2127582026327271905090185354334718946476051478079906875642373958494160669745367764510263322556042733170814517170181443472976170254425716093776351121 := rfl
  have hBridge32 : ((-q11EdgeS001G013082E0LogY) * q11EdgeS001G013082E0LogP6) = N3.frac (199919882914213982121466191515268452976960169699548252542923013494460948841998957833268587112378112763289511607702076997524399924966452685282935187589) (4029119720932014272894805934322287801070970089704379385186797378788367532925671991008054084634665952172350094753140351921007221567197287113002609841867833071483) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1893755291723 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1893755291723 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (3586309104928864832308729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-305267963829 : Int) * (-305267963829 : Int) * (3586309104928864832308729 : Int) = (93188529740303652341241 : Int) * 1893755291723 * 1893755291723 := rfl
  have hBridge37 : (q11EdgeS001G013082E0LogY * q11EdgeS001G013082E0LogY) = N3.frac (93188529740303652341241) (3586309104928864832308729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS001G013082E0LogY ^ 2) = (q11EdgeS001G013082E0LogY * q11EdgeS001G013082E0LogY) := pow_two q11EdgeS001G013082E0LogY
  have hBridge39 : (q11EdgeS001G013082E0LogY ^ 2) = N3.frac (93188529740303652341241) (3586309104928864832308729) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (3586309104928864832308729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (3586309104928864832308729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 3586309104928864832308729 - (93188529740303652341241 : Int) * 1) * (3586309104928864832308729 : Int) = (3493120575188561179967488 : Int) * 1 * 3586309104928864832308729 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS001G013082E0LogY ^ 2)) = N3.frac (3493120575188561179967488) (3586309104928864832308729) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (4029119720932014272894805934322287801070970089704379385186797378788367532925671991008054084634665952172350094753140351921007221567197287113002609841867833071483 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3586309104928864832308729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (3924424968763192382408015729775710450439481370377377811200613378440990208963874691521529273569467098840497877045056650433388392180723624356848137852074669899776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3493120575188561179967488 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (199919882914213982121466191515268452976960169699548252542923013494460948841998957833268587112378112763289511607702076997524399924966452685282935187589 : Int) * 3586309104928864832308729 * (3924424968763192382408015729775710450439481370377377811200613378440990208963874691521529273569467098840497877045056650433388392180723624356848137852074669899776 : Int) = (199919882914213982121466191515268452976960169699548252542923013494460948841998957833268587112378112763289511607702076997524399924966452685282935187589 : Int) * 4029119720932014272894805934322287801070970089704379385186797378788367532925671991008054084634665952172350094753140351921007221567197287113002609841867833071483 * (3493120575188561179967488 : Int) := rfl
  have hBridge50 : (((-q11EdgeS001G013082E0LogY) * q11EdgeS001G013082E0LogP6) / ((1 : Rat) - (q11EdgeS001G013082E0LogY ^ 2))) = N3.frac (199919882914213982121466191515268452976960169699548252542923013494460948841998957833268587112378112763289511607702076997524399924966452685282935187589) (3924424968763192382408015729775710450439481370377377811200613378440990208963874691521529273569467098840497877045056650433388392180723624356848137852074669899776) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (3924424968763192382408015729775710450439481370377377811200613378440990208963874691521529273569467098840497877045056650433388392180723624356848137852074669899776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (1962212484381596191204007864887855225219740685188688905600306689220495104481937345760764636784733549420248938522528325216694196090361812178424068926037334949888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (199919882914213982121466191515268452976960169699548252542923013494460948841998957833268587112378112763289511607702076997524399924966452685282935187589 : Int) * (1962212484381596191204007864887855225219740685188688905600306689220495104481937345760764636784733549420248938522528325216694196090361812178424068926037334949888 : Int) = (199919882914213982121466191515268452976960169699548252542923013494460948841998957833268587112378112763289511607702076997524399924966452685282935187589 : Int) * 1 * 3924424968763192382408015729775710450439481370377377811200613378440990208963874691521529273569467098840497877045056650433388392180723624356848137852074669899776 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS001G013082E0LogY) * q11EdgeS001G013082E0LogP6) / ((1 : Rat) - (q11EdgeS001G013082E0LogY ^ 2)))) = N3.frac (199919882914213982121466191515268452976960169699548252542923013494460948841998957833268587112378112763289511607702076997524399924966452685282935187589) (1962212484381596191204007864887855225219740685188688905600306689220495104481937345760764636784733549420248938522528325216694196090361812178424068926037334949888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge61 : (q11EdgeS001G013082E0LogK : Rat) = (3 : Rat) := by simp only [q11EdgeS001G013082E0LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS001G013082E0LogK : Rat) = N3.frac (3) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (3 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS001G013082E0LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((198560915987 : Int) * 1099511627776 - (794243663947 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS001G013082E0LogUp - q11EdgeS001G013082E0LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (794243663947 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (794243663947 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (794243663947 : Int) = (1 : Int) * 1099511627776 * (794243663947 : Int) := rfl
  have hBridge77 : ((q11EdgeS001G013082E0LogUp - q11EdgeS001G013082E0LogDown) / q11EdgeS001G013082E0LogDown) = N3.frac (1) (794243663947) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (432536919482737693733895425905511253018379122315268579063932918330274572893155324329969135222080162365180492435912280551316092248664437395 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (1962212484381596191204007864887855225219740685188688905600306689220495104481937345760764636784733549420248938522528325216694196090361812178424068926037334949888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (755451806486914533613543027981824261709600163797645228656118075349890615225545878117894385162122416526795841331173405208427265494789297688693266536524373955706880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-140674453671666212973525679196453058736444089035768505935362101052405302669717245050396340687121033837025802562112296059410619408770951224 : Int) * 1962212484381596191204007864887855225219740685188688905600306689220495104481937345760764636784733549420248938522528325216694196090361812178424068926037334949888 - (199919882914213982121466191515268452976960169699548252542923013494460948841998957833268587112378112763289511607702076997524399924966452685282935187589 : Int) * 432536919482737693733895425905511253018379122315268579063932918330274572893155324329969135222080162365180492435912280551316092248664437395) * (755451806486914533613543027981824261709600163797645228656118075349890615225545878117894385162122416526795841331173405208427265494789297688693266536524373955706880 : Int) = (-245696414338922796944855176186077356437051216114076167137722715591357406111088480903219399941581489642242120839022467366499395631469177327932598610984891624124421 : Int) * 432536919482737693733895425905511253018379122315268579063932918330274572893155324329969135222080162365180492435912280551316092248664437395 * 1962212484381596191204007864887855225219740685188688905600306689220495104481937345760764636784733549420248938522528325216694196090361812178424068926037334949888 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS001G013082E0LogY * q11EdgeS001G013082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS001G013082E0LogY) * q11EdgeS001G013082E0LogP6) / ((1 : Rat) - (q11EdgeS001G013082E0LogY ^ 2))))) = N3.frac (-245696414338922796944855176186077356437051216114076167137722715591357406111088480903219399941581489642242120839022467366499395631469177327932598610984891624124421) (755451806486914533613543027981824261709600163797645228656118075349890615225545878117894385162122416526795841331173405208427265494789297688693266536524373955706880) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (3 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (2079441541679835928251 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS001G013082E0LogK : Rat) * L2.lo) = N3.frac (2079441541679835928251) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (755451806486914533613543027981824261709600163797645228656118075349890615225545878117894385162122416526795841331173405208427265494789297688693266536524373955706880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (72045498512927487717966368482763696833572403316273234239208037886609136126093471347608030811512223866157135136716213723032690572241716164464308408405721088000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-245696414338922796944855176186077356437051216114076167137722715591357406111088480903219399941581489642242120839022467366499395631469177327932598610984891624124421 : Int) * 1000000000000000000000 + (2079441541679835928251 : Int) * 755451806486914533613543027981824261709600163797645228656118075349890615225545878117894385162122416526795841331173405208427265494789297688693266536524373955706880) * (72045498512927487717966368482763696833572403316273234239208037886609136126093471347608030811512223866157135136716213723032690572241716164464308408405721088000000000000000000000 : Int) = (126382966500000365951510753787452618795061093054089586531037006706579821207114329382860711650243332019916010419450165167281609244189006375657956202497696020265804563042327453963 : Int) * 755451806486914533613543027981824261709600163797645228656118075349890615225545878117894385162122416526795841331173405208427265494789297688693266536524373955706880 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS001G013082E0LogY * q11EdgeS001G013082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS001G013082E0LogY) * q11EdgeS001G013082E0LogP6) / ((1 : Rat) - (q11EdgeS001G013082E0LogY ^ 2))))) + ((q11EdgeS001G013082E0LogK : Rat) * L2.lo)) = N3.frac (126382966500000365951510753787452618795061093054089586531037006706579821207114329382860711650243332019916010419450165167281609244189006375657956202497696020265804563042327453963) (72045498512927487717966368482763696833572403316273234239208037886609136126093471347608030811512223866157135136716213723032690572241716164464308408405721088000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (432536919482737693733895425905511253018379122315268579063932918330274572893155324329969135222080162365180492435912280551316092248664437395 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1962212484381596191204007864887855225219740685188688905600306689220495104481937345760764636784733549420248938522528325216694196090361812178424068926037334949888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (755451806486914533613543027981824261709600163797645228656118075349890615225545878117894385162122416526795841331173405208427265494789297688693266536524373955706880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-140674453671666212973525679196453058736444089035768505935362101052405302669717245050396340687121033837025802562112296059410619408770951224 : Int) * 1962212484381596191204007864887855225219740685188688905600306689220495104481937345760764636784733549420248938522528325216694196090361812178424068926037334949888 + (199919882914213982121466191515268452976960169699548252542923013494460948841998957833268587112378112763289511607702076997524399924966452685282935187589 : Int) * 432536919482737693733895425905511253018379122315268579063932918330274572893155324329969135222080162365180492435912280551316092248664437395) * (755451806486914533613543027981824261709600163797645228656118075349890615225545878117894385162122416526795841331173405208427265494789297688693266536524373955706880 : Int) = (-245696414184984487100910409952548388970294507321816836469070561133306685720353550294880202409964677565710974011289543428568796343375389385708430043317031529680891 : Int) * 432536919482737693733895425905511253018379122315268579063932918330274572893155324329969135222080162365180492435912280551316092248664437395 * 1962212484381596191204007864887855225219740685188688905600306689220495104481937345760764636784733549420248938522528325216694196090361812178424068926037334949888 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS001G013082E0LogY * q11EdgeS001G013082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS001G013082E0LogY) * q11EdgeS001G013082E0LogP6) / ((1 : Rat) - (q11EdgeS001G013082E0LogY ^ 2))))) = N3.frac (-245696414184984487100910409952548388970294507321816836469070561133306685720353550294880202409964677565710974011289543428568796343375389385708430043317031529680891) (755451806486914533613543027981824261709600163797645228656118075349890615225545878117894385162122416526795841331173405208427265494789297688693266536524373955706880) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (755451806486914533613543027981824261709600163797645228656118075349890615225545878117894385162122416526795841331173405208427265494789297688693266536524373955706880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (794243663947 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (755451806486914533613543027981824261709600163797645228656118075349890615225545878117894385162122416526795841331173405208427265494789297688693266536524373955706880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-245696414184984487100910409952548388970294507321816836469070561133306685720353550294880202409964677565710974011289543428568796343375389385708430043317031529680891 : Int) * 794243663947 + (1 : Int) * 755451806486914533613543027981824261709600163797645228656118075349890615225545878117894385162122416526795841331173405208427265494789297688693266536524373955706880) * (755451806486914533613543027981824261709600163797645228656118075349890615225545878117894385162122416526795841331173405208427265494789297688693266536524373955706880 : Int) = (-245696414184033328356083046813408013940049048368665389625026650810856262845541969767634649657198986404895237182131747473804294009478337499133565219872672139513851 : Int) * 755451806486914533613543027981824261709600163797645228656118075349890615225545878117894385162122416526795841331173405208427265494789297688693266536524373955706880 * 794243663947 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS001G013082E0LogY * q11EdgeS001G013082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS001G013082E0LogY) * q11EdgeS001G013082E0LogP6) / ((1 : Rat) - (q11EdgeS001G013082E0LogY ^ 2))))) + ((q11EdgeS001G013082E0LogUp - q11EdgeS001G013082E0LogDown) / q11EdgeS001G013082E0LogDown)) = N3.frac (-245696414184033328356083046813408013940049048368665389625026650810856262845541969767634649657198986404895237182131747473804294009478337499133565219872672139513851) (755451806486914533613543027981824261709600163797645228656118075349890615225545878117894385162122416526795841331173405208427265494789297688693266536524373955706880) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (3 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (1039720770839917964127 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS001G013082E0LogK : Rat) * L2.hi) = N3.frac (1039720770839917964127) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (755451806486914533613543027981824261709600163797645228656118075349890615225545878117894385162122416526795841331173405208427265494789297688693266536524373955706880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (72045498512927487717966368482763696833572403316273234239208037886609136126093471347608030811512223866157135136716213723032690572241716164464308408405721088000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-245696414184033328356083046813408013940049048368665389625026650810856262845541969767634649657198986404895237182131747473804294009478337499133565219872672139513851 : Int) * 500000000000000000000 + (1039720770839917964127 : Int) * 755451806486914533613543027981824261709600163797645228656118075349890615225545878117894385162122416526795841331173405208427265494789297688693266536524373955706880) * (72045498512927487717966368482763696833572403316273234239208037886609136126093471347608030811512223866157135136716213723032690572241716164464308408405721088000000000000000000000 : Int) = (126382966514771776759219349520344663443979511635990779224539896842525530335638619979024883072253671839986331198523602585482625588830153993419979669332392539895917191941861023477 : Int) * 755451806486914533613543027981824261709600163797645228656118075349890615225545878117894385162122416526795841331173405208427265494789297688693266536524373955706880 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS001G013082E0LogY * q11EdgeS001G013082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS001G013082E0LogY) * q11EdgeS001G013082E0LogP6) / ((1 : Rat) - (q11EdgeS001G013082E0LogY ^ 2))))) + ((q11EdgeS001G013082E0LogUp - q11EdgeS001G013082E0LogDown) / q11EdgeS001G013082E0LogDown)) + ((q11EdgeS001G013082E0LogK : Rat) * L2.hi)) = N3.frac (126382966514771776759219349520344663443979511635990779224539896842525530335638619979024883072253671839986331198523602585482625588830153993419979669332392539895917191941861023477) (72045498512927487717966368482763696833572403316273234239208037886609136126093471347608030811512223866157135136716213723032690572241716164464308408405721088000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (72045498512927487717966368482763696833572403316273234239208037886609136126093471347608030811512223866157135136716213723032690572241716164464308408405721088000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1928774789373 : Int) * 72045498512927487717966368482763696833572403316273234239208037886609136126093471347608030811512223866157135136716213723032690572241716164464308408405721088000000000000000000000 ≤ (126382966500000365951510753787452618795061093054089586531037006706579821207114329382860711650243332019916010419450165167281609244189006375657956202497696020265804563042327453963 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 30580031098649184970531074727194931777534427425329216173067436325901163690716486199029324645822600852514951473427599798024533545025689414699673896707461476957869694471832076288 rfl
  have hInt115 : (126382966500000365951510753787452618795061093054089586531037006706579821207114329382860711650243332019916010419450165167281609244189006375657956202497696020265804563042327453963 : Int) * 1099511627776 < ((1928774789373 : Int)+1) * 72045498512927487717966368482763696833572403316273234239208037886609136126093471347608030811512223866157135136716213723032690572241716164464308408405721088000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 41465467414278302747435293755568765056037975890944018066140601560707972435376985148578706165689623013642183663288613925008157027216026749764634511698259611042130305528167923711 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS001G013082E0LogY * q11EdgeS001G013082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS001G013082E0LogY) * q11EdgeS001G013082E0LogP6) / ((1 : Rat) - (q11EdgeS001G013082E0LogY ^ 2))))) + ((q11EdgeS001G013082E0LogK : Rat) * L2.lo))) = N3.frac (1928774789373) 1099511627776 := root129_rdn_cert (1928774789373 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (72045498512927487717966368482763696833572403316273234239208037886609136126093471347608030811512223866157135136716213723032690572241716164464308408405721088000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1928774789599 : Int)-1) * 72045498512927487717966368482763696833572403316273234239208037886609136126093471347608030811512223866157135136716213723032690572241716164464308408405721088000000000000000000000 < (126382966514771776759219349520344663443979511635990779224539896842525530335638619979024883072253671839986331198523602585482625588830153993419979669332392539895917191941861023477 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 61680807421641471367357882118523997037649632493052105085419484905210681463803014932111761924001585552671198442145842789638786584866624625158202618887290704498644277965621297151 rfl
  have hInt119 : (126382966514771776759219349520344663443979511635990779224539896842525530335638619979024883072253671839986331198523602585482625588830153993419979669332392539895917191941861023477 : Int) * 1099511627776 ≤ (1928774789599 : Int) * 72045498512927487717966368482763696833572403316273234239208037886609136126093471347608030811512223866157135136716213723032690572241716164464308408405721088000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10364691091286016350608486364239699795922770823221129153788552981398454662290456415496268887510638313485936694570370933393903987375091539306105789518430383501355722034378702848 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS001G013082E0LogY * q11EdgeS001G013082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS001G013082E0LogY) * q11EdgeS001G013082E0LogP6) / ((1 : Rat) - (q11EdgeS001G013082E0LogY ^ 2))))) + ((q11EdgeS001G013082E0LogUp - q11EdgeS001G013082E0LogDown) / q11EdgeS001G013082E0LogDown)) + ((q11EdgeS001G013082E0LogK : Rat) * L2.hi))) = N3.frac (1928774789599) 1099511627776 := root129_rup_cert (1928774789599 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS001G013082E0LogPositive.lo = N3.frac (1928774789373) (1099511627776) := rfl
  have hBridge122 : q11EdgeS001G013082E0LogPositive.hi = N3.frac (1928774789599) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1928774789373 : Int) * 1099511627776 = (1928774789373 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS001G013082E0LogY * q11EdgeS001G013082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS001G013082E0LogY) * q11EdgeS001G013082E0LogP6) / ((1 : Rat) - (q11EdgeS001G013082E0LogY ^ 2))))) + ((q11EdgeS001G013082E0LogK : Rat) * L2.lo))) = q11EdgeS001G013082E0LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1928774789599 : Int) * 1099511627776 = (1928774789599 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS001G013082E0LogY * q11EdgeS001G013082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS001G013082E0LogY) * q11EdgeS001G013082E0LogP6) / ((1 : Rat) - (q11EdgeS001G013082E0LogY ^ 2))))) + ((q11EdgeS001G013082E0LogUp - q11EdgeS001G013082E0LogDown) / q11EdgeS001G013082E0LogDown)) + ((q11EdgeS001G013082E0LogK : Rat) * L2.hi))) = q11EdgeS001G013082E0LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS001G013082E0LogValue : QI := ⟨((1928774789373 : Rat) / 1099511627776), ((1928774789599 : Rat) / 1099511627776)⟩
theorem q11EdgeS001G013082E0LogValue_exact : logI q11EdgeS001G013082E0LogArgument = q11EdgeS001G013082E0LogValue := by
  refine q11LogI082_exact q11EdgeS001G013082E0LogArgument q11EdgeS001G013082E0LogK q11EdgeS001G013082E0LogPositive q11EdgeS001G013082E0LogValue q11EdgeS001G013082E0LogK_exact q11EdgeS001G013082E0LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G013082E0LogArgument = N3.frac (35390517269050853409814792157963405598881) (6124110115173001632499805317872025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (6124110115173001632499805317872025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6124110115173001632499805317872024999999 rfl
  have hInt7 : (0 : Int) * 6124110115173001632499805317872025000000 < (35390517269050853409814792157963405598881 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 35390517269050853409814792157963405598880 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS001G013082E0LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G013082E0LogPositive.lo = N3.frac (1928774789373) (1099511627776) := rfl
  have hBridge10 : q11EdgeS001G013082E0LogPositive.hi = N3.frac (1928774789599) (1099511627776) := rfl
  have hBridge11 : q11EdgeS001G013082E0LogValue.lo = N3.frac (1928774789373) (1099511627776) := rfl
  have hBridge12 : q11EdgeS001G013082E0LogValue.hi = N3.frac (1928774789599) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1928774789373 : Int) * 1099511627776 = (1928774789373 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS001G013082E0LogPositive.lo = q11EdgeS001G013082E0LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1928774789599 : Int) * 1099511627776 = (1928774789599 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS001G013082E0LogPositive.hi = q11EdgeS001G013082E0LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS001G013082E0AtanMagnitude : Rat := ((187980219600197446609 : Rat) / 7345359631250000000)
def q11EdgeS001G013082E0AtanReduced : Rat := ((7345359631250000000 : Rat) / 187980219600197446609)
def q11EdgeS001G013082E0AtanRatio : Rat := ((7345359631250000000 : Rat) / 187980219600197446609)
def q11EdgeS001G013082E0AtanDown : Rat := ((42963607245 : Rat) / 1099511627776)
def q11EdgeS001G013082E0AtanUp : Rat := ((21481803623 : Rat) / 549755813888)
def q11EdgeS001G013082E0AtanIndex : Nat := 0
theorem q11EdgeS001G013082E0AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS001G013082E0AtanArgument = q11EdgeS001G013082E0AtanMagnitude := by
  have hBridge1 : q11EdgeS001G013082E0AtanArgument = N3.frac (187980219600197446609) (7345359631250000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (7345359631250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7345359631249999999 rfl
  have hInt5 : (0 : Int) * 7345359631250000000 ≤ (187980219600197446609 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 187980219600197446609 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS001G013082E0AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS001G013082E0AtanMagnitude = N3.frac (187980219600197446609) (7345359631250000000) := rfl
  have hInt8 : (7345359631250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (7345359631250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (187980219600197446609 : Int) * 7345359631250000000 = (187980219600197446609 : Int) * 7345359631250000000 := rfl
  have hBridge11 : q11EdgeS001G013082E0AtanArgument = q11EdgeS001G013082E0AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS001G013082E0AtanReduced_exact : q11AtanPArg082 q11EdgeS001G013082E0AtanMagnitude = q11EdgeS001G013082E0AtanReduced := by
  have hBridge1 : q11EdgeS001G013082E0AtanMagnitude = N3.frac (187980219600197446609) (7345359631250000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (7345359631250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7345359631249999999 rfl
  have hInt5 : (1 : Int) * 7345359631250000000 < (187980219600197446609 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 180634859968947446608 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS001G013082E0AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (7345359631250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (187980219600197446609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (187980219600197446609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 7345359631250000000 * (187980219600197446609 : Int) = (7345359631250000000 : Int) * 1 * (187980219600197446609 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS001G013082E0AtanMagnitude) = N3.frac (7345359631250000000) (187980219600197446609) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS001G013082E0AtanReduced = N3.frac (7345359631250000000) (187980219600197446609) := rfl
  have hInt14 : (187980219600197446609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (187980219600197446609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7345359631250000000 : Int) * 187980219600197446609 = (7345359631250000000 : Int) * 187980219600197446609 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS001G013082E0AtanMagnitude) = q11EdgeS001G013082E0AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS001G013082E0AtanIndex_exact : atIdx q11EdgeS001G013082E0AtanReduced = q11EdgeS001G013082E0AtanIndex := by
  have hBridge1 : q11EdgeS001G013082E0AtanReduced = N3.frac (7345359631250000000) (187980219600197446609) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (187980219600197446609 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 187980219600197446608 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (7345359631250000000 : Int) * 8 < (1 : Int) * 187980219600197446609 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 129217342550197446608 rfl
  have hBridge13 : q11EdgeS001G013082E0AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS001G013082E0AtanIndex]
theorem q11EdgeS001G013082E0AtanRatio_exact : (q11EdgeS001G013082E0AtanReduced - (q11EdgeS001G013082E0AtanIndex : Rat) / 4) / (1 + q11EdgeS001G013082E0AtanReduced * ((q11EdgeS001G013082E0AtanIndex : Rat) / 4)) = q11EdgeS001G013082E0AtanRatio := by
  have hBridge1 : q11EdgeS001G013082E0AtanReduced = N3.frac (7345359631250000000) (187980219600197446609) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS001G013082E0AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS001G013082E0AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS001G013082E0AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS001G013082E0AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (187980219600197446609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (187980219600197446609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((7345359631250000000 : Int) * 1 - (0 : Int) * 187980219600197446609) * (187980219600197446609 : Int) = (7345359631250000000 : Int) * 187980219600197446609 * 1 := rfl
  have hBridge16 : (q11EdgeS001G013082E0AtanReduced - ((q11EdgeS001G013082E0AtanIndex : Rat) / (4 : Rat))) = N3.frac (7345359631250000000) (187980219600197446609) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (187980219600197446609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (7345359631250000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 187980219600197446609 * 1 := rfl
  have hBridge22 : (q11EdgeS001G013082E0AtanReduced * ((q11EdgeS001G013082E0AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS001G013082E0AtanReduced * ((q11EdgeS001G013082E0AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (187980219600197446609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (187980219600197446609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (7345359631250000000 : Int) * 1 * (187980219600197446609 : Int) = (7345359631250000000 : Int) * 187980219600197446609 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS001G013082E0AtanReduced - ((q11EdgeS001G013082E0AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G013082E0AtanReduced * ((q11EdgeS001G013082E0AtanIndex : Rat) / (4 : Rat))))) = N3.frac (7345359631250000000) (187980219600197446609) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS001G013082E0AtanRatio = N3.frac (7345359631250000000) (187980219600197446609) := rfl
  have hInt35 : (187980219600197446609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (187980219600197446609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (7345359631250000000 : Int) * 187980219600197446609 = (7345359631250000000 : Int) * 187980219600197446609 := rfl
  have hBridge38 : ((q11EdgeS001G013082E0AtanReduced - ((q11EdgeS001G013082E0AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G013082E0AtanReduced * ((q11EdgeS001G013082E0AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS001G013082E0AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS001G013082E0AtanDown_exact : rdn q11EdgeS001G013082E0AtanRatio = q11EdgeS001G013082E0AtanDown := by
  have hBridge1 : q11EdgeS001G013082E0AtanRatio = N3.frac (7345359631250000000) (187980219600197446609) := rfl
  have hInt2 : 0 < (187980219600197446609 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (42963607245 : Int) * 187980219600197446609 ≤ (7345359631250000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 24072597039066917795 rfl
  have hInt4 : (7345359631250000000 : Int) * 1099511627776 < ((42963607245 : Int)+1) * 187980219600197446609 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 163907622561130528813 rfl
  have hBridge5 : (rdn q11EdgeS001G013082E0AtanRatio) = N3.frac (42963607245) 1099511627776 := root129_rdn_cert (42963607245 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G013082E0AtanDown = N3.frac (42963607245) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (42963607245 : Int) * 1099511627776 = (42963607245 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS001G013082E0AtanRatio) = q11EdgeS001G013082E0AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS001G013082E0AtanUp_exact : rup q11EdgeS001G013082E0AtanRatio = q11EdgeS001G013082E0AtanUp := by
  have hBridge1 : q11EdgeS001G013082E0AtanRatio = N3.frac (7345359631250000000) (187980219600197446609) := rfl
  have hInt2 : 0 < (187980219600197446609 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((42963607246 : Int)-1) * 187980219600197446609 < (7345359631250000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 24072597039066917794 rfl
  have hInt4 : (7345359631250000000 : Int) * 1099511627776 ≤ (42963607246 : Int) * 187980219600197446609 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 163907622561130528814 rfl
  have hBridge5 : (rup q11EdgeS001G013082E0AtanRatio) = N3.frac (42963607246) 1099511627776 := root129_rup_cert (42963607246 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G013082E0AtanUp = N3.frac (21481803623) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (42963607246 : Int) * 549755813888 = (21481803623 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS001G013082E0AtanRatio) = q11EdgeS001G013082E0AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS001G013082E0AtanH0 : Rat := ((198732135773341883680092109062613724032525719791800318843755007640953348081775231967998605645804911011486818093321956894977 : Rat) / (77 * 2 ^ 400))
def q11EdgeS001G013082E0AtanH1 : Rat := ((164320490480827039952386152401422817717586773492053879527808553881515082930373515715012287562070197 : Rat) / (231 * 2 ^ 320))
def q11EdgeS001G013082E0AtanH2 : Rat := ((135899024037968749796440377134488049206203818804141275380954025052855533877 : Rat) / (385 * 2 ^ 240))
def q11EdgeS001G013082E0AtanH3 : Rat := ((16057449952825984570347021199830366641875133713911 : Rat) / (77 * 2 ^ 160))
def q11EdgeS001G013082E0AtanH4 : Rat := ((13281571171833397373357711 : Rat) / (99 * 2 ^ 80))
def q11EdgeS001G013082E0AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G013082E0AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G013082E0AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G013082E0AtanP1 : Rat := ((1845871547502616490025 : Rat) / (1 * 2 ^ 80))
def q11EdgeS001G013082E0AtanP2 : Rat := ((3407241769879704165232936973395050924500625 : Rat) / (1 * 2 ^ 160))
def q11EdgeS001G013082E0AtanP3 : Rat := ((6289330638483403430424370660448971910241616174595510413418765625 : Rat) / (1 * 2 ^ 240))
def q11EdgeS001G013082E0AtanP4 : Rat := ((11609296478412978914063760358920296972091690544126297377430369481165048513905625390625 : Rat) / (1 * 2 ^ 320))
def q11EdgeS001G013082E0AtanP5 : Rat := ((21429270056024841340620778034548547162227558513375041187216680967123130425155084783563535884813457041015625 : Rat) / (1 * 2 ^ 400))
def q11EdgeS001G013082E0AtanP6 : Rat := ((39555679880166055055198270349806077107252852359258597187754241738947685984189434300634318836686620972720626649763270898681640625 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS001G013082E0AtanH6_exact : hsum (-q11EdgeS001G013082E0AtanDown ^ 2) 6 0 = q11EdgeS001G013082E0AtanH6 := by
  have hBridge1 : q11EdgeS001G013082E0AtanDown = N3.frac (42963607245) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (42963607245 : Int) * (42963607245 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1845871547502616490025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G013082E0AtanDown * q11EdgeS001G013082E0AtanDown) = N3.frac (1845871547502616490025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G013082E0AtanDown ^ 2) = (q11EdgeS001G013082E0AtanDown * q11EdgeS001G013082E0AtanDown) := pow_two q11EdgeS001G013082E0AtanDown
  have hBridge8 : (q11EdgeS001G013082E0AtanDown ^ 2) = N3.frac (1845871547502616490025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G013082E0AtanDown ^ 2)) = N3.frac (-1845871547502616490025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1845871547502616490025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G013082E0AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS001G013082E0AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS001G013082E0AtanH5_exact : hsum (-q11EdgeS001G013082E0AtanDown ^ 2) 5 1 = q11EdgeS001G013082E0AtanH5 := by
  have hBridge1 : q11EdgeS001G013082E0AtanDown = N3.frac (42963607245) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (42963607245 : Int) * (42963607245 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1845871547502616490025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G013082E0AtanDown * q11EdgeS001G013082E0AtanDown) = N3.frac (1845871547502616490025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G013082E0AtanDown ^ 2) = (q11EdgeS001G013082E0AtanDown * q11EdgeS001G013082E0AtanDown) := pow_two q11EdgeS001G013082E0AtanDown
  have hBridge8 : (q11EdgeS001G013082E0AtanDown ^ 2) = N3.frac (1845871547502616490025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G013082E0AtanDown ^ 2)) = N3.frac (-1845871547502616490025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1845871547502616490025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G013082E0AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G013082E0AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-1845871547502616490025 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS001G013082E0AtanDown ^ 2)) * q11EdgeS001G013082E0AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G013082E0AtanDown ^ 2)) * q11EdgeS001G013082E0AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G013082E0AtanDown ^ 2)) * q11EdgeS001G013082E0AtanH6)) = q11EdgeS001G013082E0AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G013082E0AtanDown ^ 2) 5 0 q11EdgeS001G013082E0AtanH6 q11EdgeS001G013082E0AtanH5 q11EdgeS001G013082E0AtanH6_exact hBridge33
private theorem root158SharedFracBridge_39d33ced29b2e514 : q11EdgeS001G013082E0AtanH4 = N3.frac (13281571171833397373357711) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS001G013082E0AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G013082E0AtanH4_exact : hsum (-q11EdgeS001G013082E0AtanDown ^ 2) 4 2 = q11EdgeS001G013082E0AtanH4 := by
  have hBridge1 : q11EdgeS001G013082E0AtanDown = N3.frac (42963607245) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (42963607245 : Int) * (42963607245 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1845871547502616490025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G013082E0AtanDown * q11EdgeS001G013082E0AtanDown) = N3.frac (1845871547502616490025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G013082E0AtanDown ^ 2) = (q11EdgeS001G013082E0AtanDown * q11EdgeS001G013082E0AtanDown) := pow_two q11EdgeS001G013082E0AtanDown
  have hBridge8 : (q11EdgeS001G013082E0AtanDown ^ 2) = N3.frac (1845871547502616490025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G013082E0AtanDown ^ 2)) = N3.frac (-1845871547502616490025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1845871547502616490025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G013082E0AtanH4 = N3.frac (13281571171833397373357711) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_39d33ced29b2e514
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G013082E0AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-1845871547502616490025 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-1845871547502616490025 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS001G013082E0AtanDown ^ 2)) * q11EdgeS001G013082E0AtanH5) = N3.frac (-1845871547502616490025) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-1845871547502616490025 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13281571171833397373357711 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G013082E0AtanDown ^ 2)) * q11EdgeS001G013082E0AtanH5)) = N3.frac (13281571171833397373357711) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13281571171833397373357711 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13281571171833397373357711 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G013082E0AtanDown ^ 2)) * q11EdgeS001G013082E0AtanH5)) = q11EdgeS001G013082E0AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G013082E0AtanDown ^ 2) 4 1 q11EdgeS001G013082E0AtanH5 q11EdgeS001G013082E0AtanH4 q11EdgeS001G013082E0AtanH5_exact hBridge33
private theorem root158SharedFracBridge_d3ce6b355066e307 : q11EdgeS001G013082E0AtanH3 = N3.frac (16057449952825984570347021199830366641875133713911) (((77 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS001G013082E0AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G013082E0AtanH3_exact : hsum (-q11EdgeS001G013082E0AtanDown ^ 2) 3 3 = q11EdgeS001G013082E0AtanH3 := by
  have hBridge1 : q11EdgeS001G013082E0AtanDown = N3.frac (42963607245) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (42963607245 : Int) * (42963607245 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1845871547502616490025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G013082E0AtanDown * q11EdgeS001G013082E0AtanDown) = N3.frac (1845871547502616490025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G013082E0AtanDown ^ 2) = (q11EdgeS001G013082E0AtanDown * q11EdgeS001G013082E0AtanDown) := pow_two q11EdgeS001G013082E0AtanDown
  have hBridge8 : (q11EdgeS001G013082E0AtanDown ^ 2) = N3.frac (1845871547502616490025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G013082E0AtanDown ^ 2)) = N3.frac (-1845871547502616490025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1845871547502616490025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G013082E0AtanH3 = N3.frac (16057449952825984570347021199830366641875133713911) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_d3ce6b355066e307
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G013082E0AtanH4 = N3.frac (13281571171833397373357711) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_39d33ced29b2e514
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-1845871547502616490025 : Int) * (13281571171833397373357711 : Int) * (((11 * 2 ^ 160 : Nat) : Int) : Int) = (-2724008259135361413358851435535224905732036975 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G013082E0AtanDown ^ 2)) * q11EdgeS001G013082E0AtanH4) = N3.frac (-2724008259135361413358851435535224905732036975) (((11 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 160 : Nat) : Int) + (-2724008259135361413358851435535224905732036975 : Int) * 7) * (((77 * 2 ^ 160 : Nat) : Int) : Int) = (16057449952825984570347021199830366641875133713911 : Int) * 7 * ((11 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G013082E0AtanDown ^ 2)) * q11EdgeS001G013082E0AtanH4)) = N3.frac (16057449952825984570347021199830366641875133713911) (((77 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (16057449952825984570347021199830366641875133713911 : Int) * ((77 * 2 ^ 160 : Nat) : Int) = (16057449952825984570347021199830366641875133713911 : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G013082E0AtanDown ^ 2)) * q11EdgeS001G013082E0AtanH4)) = q11EdgeS001G013082E0AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G013082E0AtanDown ^ 2) 3 2 q11EdgeS001G013082E0AtanH4 q11EdgeS001G013082E0AtanH3 q11EdgeS001G013082E0AtanH4_exact hBridge33
private theorem root158SharedFracBridge_ec19512bd2b150f2 : q11EdgeS001G013082E0AtanH2 = N3.frac (135899024037968749796440377134488049206203818804141275380954025052855533877) (((385 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS001G013082E0AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G013082E0AtanH2_exact : hsum (-q11EdgeS001G013082E0AtanDown ^ 2) 2 4 = q11EdgeS001G013082E0AtanH2 := by
  have hBridge1 : q11EdgeS001G013082E0AtanDown = N3.frac (42963607245) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (42963607245 : Int) * (42963607245 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1845871547502616490025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G013082E0AtanDown * q11EdgeS001G013082E0AtanDown) = N3.frac (1845871547502616490025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G013082E0AtanDown ^ 2) = (q11EdgeS001G013082E0AtanDown * q11EdgeS001G013082E0AtanDown) := pow_two q11EdgeS001G013082E0AtanDown
  have hBridge8 : (q11EdgeS001G013082E0AtanDown ^ 2) = N3.frac (1845871547502616490025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G013082E0AtanDown ^ 2)) = N3.frac (-1845871547502616490025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1845871547502616490025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G013082E0AtanH2 = N3.frac (135899024037968749796440377134488049206203818804141275380954025052855533877) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_ec19512bd2b150f2
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G013082E0AtanH3 = N3.frac (16057449952825984570347021199830366641875133713911) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_d3ce6b355066e307
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-1845871547502616490025 : Int) * (16057449952825984570347021199830366641875133713911 : Int) * (((77 * 2 ^ 240 : Nat) : Int) : Int) = (-29639989993368716294706084543335302502488251056276878881930489335237775 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G013082E0AtanDown ^ 2)) * q11EdgeS001G013082E0AtanH3) = N3.frac (-29639989993368716294706084543335302502488251056276878881930489335237775) (((77 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 240 : Nat) : Int) + (-29639989993368716294706084543335302502488251056276878881930489335237775 : Int) * 5) * (((385 * 2 ^ 240 : Nat) : Int) : Int) = (135899024037968749796440377134488049206203818804141275380954025052855533877 : Int) * 5 * ((77 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G013082E0AtanDown ^ 2)) * q11EdgeS001G013082E0AtanH3)) = N3.frac (135899024037968749796440377134488049206203818804141275380954025052855533877) (((385 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (135899024037968749796440377134488049206203818804141275380954025052855533877 : Int) * ((385 * 2 ^ 240 : Nat) : Int) = (135899024037968749796440377134488049206203818804141275380954025052855533877 : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G013082E0AtanDown ^ 2)) * q11EdgeS001G013082E0AtanH3)) = q11EdgeS001G013082E0AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G013082E0AtanDown ^ 2) 2 3 q11EdgeS001G013082E0AtanH3 q11EdgeS001G013082E0AtanH2 q11EdgeS001G013082E0AtanH3_exact hBridge33
private theorem root158SharedFracBridge_86abd4bea9b0a858 : q11EdgeS001G013082E0AtanH1 = N3.frac (164320490480827039952386152401422817717586773492053879527808553881515082930373515715012287562070197) (((231 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS001G013082E0AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G013082E0AtanH1_exact : hsum (-q11EdgeS001G013082E0AtanDown ^ 2) 1 5 = q11EdgeS001G013082E0AtanH1 := by
  have hBridge1 : q11EdgeS001G013082E0AtanDown = N3.frac (42963607245) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (42963607245 : Int) * (42963607245 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1845871547502616490025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G013082E0AtanDown * q11EdgeS001G013082E0AtanDown) = N3.frac (1845871547502616490025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G013082E0AtanDown ^ 2) = (q11EdgeS001G013082E0AtanDown * q11EdgeS001G013082E0AtanDown) := pow_two q11EdgeS001G013082E0AtanDown
  have hBridge8 : (q11EdgeS001G013082E0AtanDown ^ 2) = N3.frac (1845871547502616490025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G013082E0AtanDown ^ 2)) = N3.frac (-1845871547502616490025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1845871547502616490025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G013082E0AtanH1 = N3.frac (164320490480827039952386152401422817717586773492053879527808553881515082930373515715012287562070197) (((231 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_86abd4bea9b0a858
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G013082E0AtanH2 = N3.frac (135899024037968749796440377134488049206203818804141275380954025052855533877) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_ec19512bd2b150f2
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((77 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-1845871547502616490025 : Int) * (135899024037968749796440377134488049206203818804141275380954025052855533877 : Int) * (((77 * 2 ^ 320 : Nat) : Int) : Int) = (-50170428361012130676839657877565035607158243136127919371216640265278651578602212251931044015385 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G013082E0AtanDown ^ 2)) * q11EdgeS001G013082E0AtanH2) = N3.frac (-50170428361012130676839657877565035607158243136127919371216640265278651578602212251931044015385) (((77 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((231 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 320 : Nat) : Int) + (-50170428361012130676839657877565035607158243136127919371216640265278651578602212251931044015385 : Int) * 3) * (((231 * 2 ^ 320 : Nat) : Int) : Int) = (164320490480827039952386152401422817717586773492053879527808553881515082930373515715012287562070197 : Int) * 3 * ((77 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G013082E0AtanDown ^ 2)) * q11EdgeS001G013082E0AtanH2)) = N3.frac (164320490480827039952386152401422817717586773492053879527808553881515082930373515715012287562070197) (((231 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((231 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt31 : (((231 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt32 : (164320490480827039952386152401422817717586773492053879527808553881515082930373515715012287562070197 : Int) * ((231 * 2 ^ 320 : Nat) : Int) = (164320490480827039952386152401422817717586773492053879527808553881515082930373515715012287562070197 : Int) * ((231 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G013082E0AtanDown ^ 2)) * q11EdgeS001G013082E0AtanH2)) = q11EdgeS001G013082E0AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G013082E0AtanDown ^ 2) 1 4 q11EdgeS001G013082E0AtanH2 q11EdgeS001G013082E0AtanH1 q11EdgeS001G013082E0AtanH2_exact hBridge33
private theorem root158SharedFracBridge_320d6da75cba8c5d : q11EdgeS001G013082E0AtanH0 = N3.frac (198732135773341883680092109062613724032525719791800318843755007640953348081775231967998605645804911011486818093321956894977) (((77 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS001G013082E0AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G013082E0AtanH0_exact : hsum (-q11EdgeS001G013082E0AtanDown ^ 2) 0 6 = q11EdgeS001G013082E0AtanH0 := by
  have hBridge1 : q11EdgeS001G013082E0AtanDown = N3.frac (42963607245) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (42963607245 : Int) * (42963607245 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1845871547502616490025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G013082E0AtanDown * q11EdgeS001G013082E0AtanDown) = N3.frac (1845871547502616490025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G013082E0AtanDown ^ 2) = (q11EdgeS001G013082E0AtanDown * q11EdgeS001G013082E0AtanDown) := pow_two q11EdgeS001G013082E0AtanDown
  have hBridge8 : (q11EdgeS001G013082E0AtanDown ^ 2) = N3.frac (1845871547502616490025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G013082E0AtanDown ^ 2)) = N3.frac (-1845871547502616490025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1845871547502616490025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G013082E0AtanH0 = N3.frac (198732135773341883680092109062613724032525719791800318843755007640953348081775231967998605645804911011486818093321956894977) (((77 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_320d6da75cba8c5d
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G013082E0AtanH1 = N3.frac (164320490480827039952386152401422817717586773492053879527808553881515082930373515715012287562070197) (((231 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_86abd4bea9b0a858
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((231 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt22 : (((77 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-1845871547502616490025 : Int) * (164320490480827039952386152401422817717586773492053879527808553881515082930373515715012287562070197 : Int) * (((77 * 2 ^ 400 : Nat) : Int) : Int) = (-101104839350077723413667181618190290861626256049891644205762812676518813521540018484086556765702009077726148579600094975 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((231 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G013082E0AtanDown ^ 2)) * q11EdgeS001G013082E0AtanH1) = N3.frac (-101104839350077723413667181618190290861626256049891644205762812676518813521540018484086556765702009077726148579600094975) (((77 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((77 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 400 : Nat) : Int) + (-101104839350077723413667181618190290861626256049891644205762812676518813521540018484086556765702009077726148579600094975 : Int) * 1) * (((77 * 2 ^ 400 : Nat) : Int) : Int) = (198732135773341883680092109062613724032525719791800318843755007640953348081775231967998605645804911011486818093321956894977 : Int) * 1 * ((77 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G013082E0AtanDown ^ 2)) * q11EdgeS001G013082E0AtanH1)) = N3.frac (198732135773341883680092109062613724032525719791800318843755007640953348081775231967998605645804911011486818093321956894977) (((77 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (198732135773341883680092109062613724032525719791800318843755007640953348081775231967998605645804911011486818093321956894977 : Int) * ((77 * 2 ^ 400 : Nat) : Int) = (198732135773341883680092109062613724032525719791800318843755007640953348081775231967998605645804911011486818093321956894977 : Int) * ((77 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G013082E0AtanDown ^ 2)) * q11EdgeS001G013082E0AtanH1)) = q11EdgeS001G013082E0AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G013082E0AtanDown ^ 2) 0 5 q11EdgeS001G013082E0AtanH1 q11EdgeS001G013082E0AtanH0 q11EdgeS001G013082E0AtanH1_exact hBridge33
theorem q11EdgeS001G013082E0AtanP0_exact : (q11EdgeS001G013082E0AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS001G013082E0AtanP0 := by
  have hBridge1 : q11EdgeS001G013082E0AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G013082E0AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_d25060fd4a9f015a : q11EdgeS001G013082E0AtanP1 = N3.frac (1845871547502616490025) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS001G013082E0AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G013082E0AtanP1_exact : (q11EdgeS001G013082E0AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS001G013082E0AtanP1 := by
  have hBridge1 : q11EdgeS001G013082E0AtanP1 = N3.frac (1845871547502616490025) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_d25060fd4a9f015a
  have hBridge2 : q11EdgeS001G013082E0AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G013082E0AtanDown = N3.frac (42963607245) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (42963607245 : Int) * (42963607245 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1845871547502616490025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G013082E0AtanDown * q11EdgeS001G013082E0AtanDown) = N3.frac (1845871547502616490025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G013082E0AtanDown ^ 2) = (q11EdgeS001G013082E0AtanDown * q11EdgeS001G013082E0AtanDown) := pow_two q11EdgeS001G013082E0AtanDown
  have hBridge10 : (q11EdgeS001G013082E0AtanDown ^ 2) = N3.frac (1845871547502616490025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (1845871547502616490025 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1845871547502616490025 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G013082E0AtanP0 * (q11EdgeS001G013082E0AtanDown ^ 2)) = N3.frac (1845871547502616490025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1845871547502616490025 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (1845871547502616490025 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G013082E0AtanP0 * (q11EdgeS001G013082E0AtanDown ^ 2)) = q11EdgeS001G013082E0AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G013082E0AtanDown ^ 2) 0 q11EdgeS001G013082E0AtanP0 q11EdgeS001G013082E0AtanP1 q11EdgeS001G013082E0AtanP0_exact hBridge19
private theorem root158SharedFracBridge_3c8dabd10e049012 : q11EdgeS001G013082E0AtanP2 = N3.frac (3407241769879704165232936973395050924500625) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS001G013082E0AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G013082E0AtanP2_exact : (q11EdgeS001G013082E0AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS001G013082E0AtanP2 := by
  have hBridge1 : q11EdgeS001G013082E0AtanP2 = N3.frac (3407241769879704165232936973395050924500625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_3c8dabd10e049012
  have hBridge2 : q11EdgeS001G013082E0AtanP1 = N3.frac (1845871547502616490025) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_d25060fd4a9f015a
  have hBridge3 : q11EdgeS001G013082E0AtanDown = N3.frac (42963607245) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (42963607245 : Int) * (42963607245 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1845871547502616490025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G013082E0AtanDown * q11EdgeS001G013082E0AtanDown) = N3.frac (1845871547502616490025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G013082E0AtanDown ^ 2) = (q11EdgeS001G013082E0AtanDown * q11EdgeS001G013082E0AtanDown) := pow_two q11EdgeS001G013082E0AtanDown
  have hBridge10 : (q11EdgeS001G013082E0AtanDown ^ 2) = N3.frac (1845871547502616490025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1845871547502616490025 : Int) * (1845871547502616490025 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (3407241769879704165232936973395050924500625 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G013082E0AtanP1 * (q11EdgeS001G013082E0AtanDown ^ 2)) = N3.frac (3407241769879704165232936973395050924500625) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3407241769879704165232936973395050924500625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (3407241769879704165232936973395050924500625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G013082E0AtanP1 * (q11EdgeS001G013082E0AtanDown ^ 2)) = q11EdgeS001G013082E0AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G013082E0AtanDown ^ 2) 1 q11EdgeS001G013082E0AtanP1 q11EdgeS001G013082E0AtanP2 q11EdgeS001G013082E0AtanP1_exact hBridge19
private theorem root158SharedFracBridge_cde900e6b741c955 : q11EdgeS001G013082E0AtanP3 = N3.frac (6289330638483403430424370660448971910241616174595510413418765625) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS001G013082E0AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G013082E0AtanP3_exact : (q11EdgeS001G013082E0AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS001G013082E0AtanP3 := by
  have hBridge1 : q11EdgeS001G013082E0AtanP3 = N3.frac (6289330638483403430424370660448971910241616174595510413418765625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_cde900e6b741c955
  have hBridge2 : q11EdgeS001G013082E0AtanP2 = N3.frac (3407241769879704165232936973395050924500625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_3c8dabd10e049012
  have hBridge3 : q11EdgeS001G013082E0AtanDown = N3.frac (42963607245) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (42963607245 : Int) * (42963607245 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1845871547502616490025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G013082E0AtanDown * q11EdgeS001G013082E0AtanDown) = N3.frac (1845871547502616490025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G013082E0AtanDown ^ 2) = (q11EdgeS001G013082E0AtanDown * q11EdgeS001G013082E0AtanDown) := pow_two q11EdgeS001G013082E0AtanDown
  have hBridge10 : (q11EdgeS001G013082E0AtanDown ^ 2) = N3.frac (1845871547502616490025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3407241769879704165232936973395050924500625 : Int) * (1845871547502616490025 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (6289330638483403430424370660448971910241616174595510413418765625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G013082E0AtanP2 * (q11EdgeS001G013082E0AtanDown ^ 2)) = N3.frac (6289330638483403430424370660448971910241616174595510413418765625) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (6289330638483403430424370660448971910241616174595510413418765625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (6289330638483403430424370660448971910241616174595510413418765625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G013082E0AtanP2 * (q11EdgeS001G013082E0AtanDown ^ 2)) = q11EdgeS001G013082E0AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G013082E0AtanDown ^ 2) 2 q11EdgeS001G013082E0AtanP2 q11EdgeS001G013082E0AtanP3 q11EdgeS001G013082E0AtanP2_exact hBridge19
private theorem root158SharedFracBridge_b23b49d90cb1cd55 : q11EdgeS001G013082E0AtanP4 = N3.frac (11609296478412978914063760358920296972091690544126297377430369481165048513905625390625) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS001G013082E0AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G013082E0AtanP4_exact : (q11EdgeS001G013082E0AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS001G013082E0AtanP4 := by
  have hBridge1 : q11EdgeS001G013082E0AtanP4 = N3.frac (11609296478412978914063760358920296972091690544126297377430369481165048513905625390625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_b23b49d90cb1cd55
  have hBridge2 : q11EdgeS001G013082E0AtanP3 = N3.frac (6289330638483403430424370660448971910241616174595510413418765625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_cde900e6b741c955
  have hBridge3 : q11EdgeS001G013082E0AtanDown = N3.frac (42963607245) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (42963607245 : Int) * (42963607245 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1845871547502616490025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G013082E0AtanDown * q11EdgeS001G013082E0AtanDown) = N3.frac (1845871547502616490025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G013082E0AtanDown ^ 2) = (q11EdgeS001G013082E0AtanDown * q11EdgeS001G013082E0AtanDown) := pow_two q11EdgeS001G013082E0AtanDown
  have hBridge10 : (q11EdgeS001G013082E0AtanDown ^ 2) = N3.frac (1845871547502616490025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (6289330638483403430424370660448971910241616174595510413418765625 : Int) * (1845871547502616490025 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (11609296478412978914063760358920296972091690544126297377430369481165048513905625390625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G013082E0AtanP3 * (q11EdgeS001G013082E0AtanDown ^ 2)) = N3.frac (11609296478412978914063760358920296972091690544126297377430369481165048513905625390625) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (11609296478412978914063760358920296972091690544126297377430369481165048513905625390625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (11609296478412978914063760358920296972091690544126297377430369481165048513905625390625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G013082E0AtanP3 * (q11EdgeS001G013082E0AtanDown ^ 2)) = q11EdgeS001G013082E0AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G013082E0AtanDown ^ 2) 3 q11EdgeS001G013082E0AtanP3 q11EdgeS001G013082E0AtanP4 q11EdgeS001G013082E0AtanP3_exact hBridge19
private theorem root158SharedFracBridge_2758f78b210b8ecf : q11EdgeS001G013082E0AtanP5 = N3.frac (21429270056024841340620778034548547162227558513375041187216680967123130425155084783563535884813457041015625) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS001G013082E0AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G013082E0AtanP5_exact : (q11EdgeS001G013082E0AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS001G013082E0AtanP5 := by
  have hBridge1 : q11EdgeS001G013082E0AtanP5 = N3.frac (21429270056024841340620778034548547162227558513375041187216680967123130425155084783563535884813457041015625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_2758f78b210b8ecf
  have hBridge2 : q11EdgeS001G013082E0AtanP4 = N3.frac (11609296478412978914063760358920296972091690544126297377430369481165048513905625390625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_b23b49d90cb1cd55
  have hBridge3 : q11EdgeS001G013082E0AtanDown = N3.frac (42963607245) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (42963607245 : Int) * (42963607245 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1845871547502616490025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G013082E0AtanDown * q11EdgeS001G013082E0AtanDown) = N3.frac (1845871547502616490025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G013082E0AtanDown ^ 2) = (q11EdgeS001G013082E0AtanDown * q11EdgeS001G013082E0AtanDown) := pow_two q11EdgeS001G013082E0AtanDown
  have hBridge10 : (q11EdgeS001G013082E0AtanDown ^ 2) = N3.frac (1845871547502616490025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (11609296478412978914063760358920296972091690544126297377430369481165048513905625390625 : Int) * (1845871547502616490025 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (21429270056024841340620778034548547162227558513375041187216680967123130425155084783563535884813457041015625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G013082E0AtanP4 * (q11EdgeS001G013082E0AtanDown ^ 2)) = N3.frac (21429270056024841340620778034548547162227558513375041187216680967123130425155084783563535884813457041015625) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (21429270056024841340620778034548547162227558513375041187216680967123130425155084783563535884813457041015625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (21429270056024841340620778034548547162227558513375041187216680967123130425155084783563535884813457041015625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G013082E0AtanP4 * (q11EdgeS001G013082E0AtanDown ^ 2)) = q11EdgeS001G013082E0AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G013082E0AtanDown ^ 2) 4 q11EdgeS001G013082E0AtanP4 q11EdgeS001G013082E0AtanP5 q11EdgeS001G013082E0AtanP4_exact hBridge19
private theorem root158SharedFracBridge_baf1687f1d114023 : q11EdgeS001G013082E0AtanP6 = N3.frac (39555679880166055055198270349806077107252852359258597187754241738947685984189434300634318836686620972720626649763270898681640625) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS001G013082E0AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G013082E0AtanP6_exact : (q11EdgeS001G013082E0AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS001G013082E0AtanP6 := by
  have hBridge1 : q11EdgeS001G013082E0AtanP6 = N3.frac (39555679880166055055198270349806077107252852359258597187754241738947685984189434300634318836686620972720626649763270898681640625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_baf1687f1d114023
  have hBridge2 : q11EdgeS001G013082E0AtanP5 = N3.frac (21429270056024841340620778034548547162227558513375041187216680967123130425155084783563535884813457041015625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_2758f78b210b8ecf
  have hBridge3 : q11EdgeS001G013082E0AtanDown = N3.frac (42963607245) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (42963607245 : Int) * (42963607245 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1845871547502616490025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G013082E0AtanDown * q11EdgeS001G013082E0AtanDown) = N3.frac (1845871547502616490025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G013082E0AtanDown ^ 2) = (q11EdgeS001G013082E0AtanDown * q11EdgeS001G013082E0AtanDown) := pow_two q11EdgeS001G013082E0AtanDown
  have hBridge10 : (q11EdgeS001G013082E0AtanDown ^ 2) = N3.frac (1845871547502616490025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (21429270056024841340620778034548547162227558513375041187216680967123130425155084783563535884813457041015625 : Int) * (1845871547502616490025 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (39555679880166055055198270349806077107252852359258597187754241738947685984189434300634318836686620972720626649763270898681640625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G013082E0AtanP5 * (q11EdgeS001G013082E0AtanDown ^ 2)) = N3.frac (39555679880166055055198270349806077107252852359258597187754241738947685984189434300634318836686620972720626649763270898681640625) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (39555679880166055055198270349806077107252852359258597187754241738947685984189434300634318836686620972720626649763270898681640625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (39555679880166055055198270349806077107252852359258597187754241738947685984189434300634318836686620972720626649763270898681640625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G013082E0AtanP5 * (q11EdgeS001G013082E0AtanDown ^ 2)) = q11EdgeS001G013082E0AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G013082E0AtanDown ^ 2) 5 q11EdgeS001G013082E0AtanP5 q11EdgeS001G013082E0AtanP6 q11EdgeS001G013082E0AtanP5_exact hBridge19
def q11EdgeS001G013082E0AtanSeries : QI := ⟨((10322110188212997460897498745080602113785666243439741958787341763550542775753775650949695067873870001935443763273975626099728345319973430151105150415124634115 : Rat) / (77 * 2 ^ 520)), ((10322110188453372119403831914649452057016519554252318404044112435170569660145510344904960623303990863068436940868392239426455487865172065824134517624431633917 : Rat) / (77 * 2 ^ 520))⟩
def q11EdgeS001G013082E0AtanShifted : QI := ⟨((10322110188212997460897498745080602113785666243439741958787341763550542775753775650949695067873870001935443763273975626099728345319973430151105150415124634115 : Rat) / (77 * 2 ^ 520)), ((10322110188453372119403831914649452057016519554252318404044112435170569660145510344904960623303990863068436940868392239426455487865172065824134517624431633917 : Rat) / (77 * 2 ^ 520))⟩
def q11EdgeS001G013082E0AtanPositive : QI := ⟨((38607697423686609121238205387939705982432847224142161305300653349257881425299791784219303936024321228390864964765114841816328103790595349406197336841190196446564410597735571 : Rat) / (7343292236328125 * 2 ^ 520)), ((38607697423709533035177472233561195727893821842542329212975551207581704703316851960100545030445151921747053348670692178619750715264447383101911843934548470309014104320082797 : Rat) / (7343292236328125 * 2 ^ 520))⟩
def q11EdgeS001G013082E0AtanValue : QI := ⟨((421041766381 : Rat) / 274877906944), ((842083532763 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_622b00afa2e0eb7f : q11EdgeS001G013082E0AtanSeries.lo = N3.frac (10322110188212997460897498745080602113785666243439741958787341763550542775753775650949695067873870001935443763273975626099728345319973430151105150415124634115) (((77 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G013082E0AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_58c22f188eaadff7 : q11EdgeS001G013082E0AtanSeries.hi = N3.frac (10322110188453372119403831914649452057016519554252318404044112435170569660145510344904960623303990863068436940868392239426455487865172065824134517624431633917) (((77 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G013082E0AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G013082E0AtanSeries_exact : atser q11EdgeS001G013082E0AtanRatio = q11EdgeS001G013082E0AtanSeries := by
  refine q11Atser082_exact q11EdgeS001G013082E0AtanRatio q11EdgeS001G013082E0AtanDown q11EdgeS001G013082E0AtanUp q11EdgeS001G013082E0AtanH0 q11EdgeS001G013082E0AtanP6 q11EdgeS001G013082E0AtanSeries
    q11EdgeS001G013082E0AtanDown_exact q11EdgeS001G013082E0AtanUp_exact q11EdgeS001G013082E0AtanH0_exact q11EdgeS001G013082E0AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G013082E0AtanDown = N3.frac (42963607245) (1099511627776) := rfl
  have hBridge5 : q11EdgeS001G013082E0AtanUp = N3.frac (21481803623) (549755813888) := rfl
  have hBridge6 : q11EdgeS001G013082E0AtanH0 = N3.frac (198732135773341883680092109062613724032525719791800318843755007640953348081775231967998605645804911011486818093321956894977) (((77 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_320d6da75cba8c5d
  have hBridge7 : q11EdgeS001G013082E0AtanP6 = N3.frac (39555679880166055055198270349806077107252852359258597187754241738947685984189434300634318836686620972720626649763270898681640625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_baf1687f1d114023
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (42963607245 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 42963607245 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS001G013082E0AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((77 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt14 : (((77 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt15 : (42963607245 : Int) * (198732135773341883680092109062613724032525719791800318843755007640953348081775231967998605645804911011486818093321956894977 : Int) * (((77 * 2 ^ 440 : Nat) : Int) : Int) = (8538249428325875031539952599189841152480252630495832070268862669287893624353165208641860501674001778589695336056244313370611541308365 : Int) * 1099511627776 * ((77 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS001G013082E0AtanDown * q11EdgeS001G013082E0AtanH0) = N3.frac (8538249428325875031539952599189841152480252630495832070268862669287893624353165208641860501674001778589695336056244313370611541308365) (((77 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (42963607245 : Int) * (39555679880166055055198270349806077107252852359258597187754241738947685984189434300634318836686620972720626649763270898681640625 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (1699454694680403054772585282912397058750197289669158008964334765654934200226306134971184128867509280618148862490709343117496196104736328125 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS001G013082E0AtanDown * q11EdgeS001G013082E0AtanP6) = N3.frac (1699454694680403054772585282912397058750197289669158008964334765654934200226306134971184128867509280618148862490709343117496196104736328125) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1699454694680403054772585282912397058750197289669158008964334765654934200226306134971184128867509280618148862490709343117496196104736328125 : Int) * 1 * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (130727284206184850367121944839415158365399791513012154535718058896533400017408164228552625297500713893703758653131487932115092008056640625 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS001G013082E0AtanDown * q11EdgeS001G013082E0AtanP6) / (13 : Rat)) = N3.frac (130727284206184850367121944839415158365399791513012154535718058896533400017408164228552625297500713893703758653131487932115092008056640625) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((77 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt30 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt31 : (((77 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : ((8538249428325875031539952599189841152480252630495832070268862669287893624353165208641860501674001778589695336056244313370611541308365 : Int) * ((1 * 2 ^ 520 : Nat) : Int) - (130727284206184850367121944839415158365399791513012154535718058896533400017408164228552625297500713893703758653131487932115092008056640625 : Int) * ((77 * 2 ^ 440 : Nat) : Int)) * (((77 * 2 ^ 520 : Nat) : Int) : Int) = (10322110188212997460897498745080602113785666243439741958787341763550542775753775650949695067873870001935443763273975626099728345319973430151105150415124634115 : Int) * ((77 * 2 ^ 440 : Nat) : Int) * ((1 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS001G013082E0AtanDown * q11EdgeS001G013082E0AtanH0) - ((q11EdgeS001G013082E0AtanDown * q11EdgeS001G013082E0AtanP6) / (13 : Rat))) = N3.frac (10322110188212997460897498745080602113785666243439741958787341763550542775753775650949695067873870001935443763273975626099728345319973430151105150415124634115) (((77 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((77 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt35 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt36 : (((77 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt37 : ((8538249428325875031539952599189841152480252630495832070268862669287893624353165208641860501674001778589695336056244313370611541308365 : Int) * ((1 * 2 ^ 520 : Nat) : Int) + (130727284206184850367121944839415158365399791513012154535718058896533400017408164228552625297500713893703758653131487932115092008056640625 : Int) * ((77 * 2 ^ 440 : Nat) : Int)) * (((77 * 2 ^ 520 : Nat) : Int) : Int) = (10322110188212997481029500512833069070322445748709676347058909656554414574254356721015838670554727293132548059089085565730107177902222571696829319655847290365 : Int) * ((77 * 2 ^ 440 : Nat) : Int) * ((1 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS001G013082E0AtanDown * q11EdgeS001G013082E0AtanH0) + ((q11EdgeS001G013082E0AtanDown * q11EdgeS001G013082E0AtanP6) / (13 : Rat))) = N3.frac (10322110188212997481029500512833069070322445748709676347058909656554414574254356721015838670554727293132548059089085565730107177902222571696829319655847290365) (((77 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((21481803623 : Int) * 1099511627776 - (42963607245 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS001G013082E0AtanUp - q11EdgeS001G013082E0AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((77 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((77 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt47 : ((10322110188212997481029500512833069070322445748709676347058909656554414574254356721015838670554727293132548059089085565730107177902222571696829319655847290365 : Int) * 1099511627776 + (1 : Int) * ((77 * 2 ^ 520 : Nat) : Int)) * (((77 * 2 ^ 520 : Nat) : Int) : Int) = (10322110188453372119403831914649452057016519554252318404044112435170569660145510344904960623303990863068436940868392239426455487865172065824134517624431633917 : Int) * ((77 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS001G013082E0AtanDown * q11EdgeS001G013082E0AtanH0) + ((q11EdgeS001G013082E0AtanDown * q11EdgeS001G013082E0AtanP6) / (13 : Rat))) + (q11EdgeS001G013082E0AtanUp - q11EdgeS001G013082E0AtanDown)) = N3.frac (10322110188453372119403831914649452057016519554252318404044112435170569660145510344904960623303990863068436940868392239426455487865172065824134517624431633917) (((77 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS001G013082E0AtanSeries.lo = N3.frac (10322110188212997460897498745080602113785666243439741958787341763550542775753775650949695067873870001935443763273975626099728345319973430151105150415124634115) (((77 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_622b00afa2e0eb7f
  have hBridge52 : q11EdgeS001G013082E0AtanSeries.hi = N3.frac (10322110188453372119403831914649452057016519554252318404044112435170569660145510344904960623303990863068436940868392239426455487865172065824134517624431633917) (((77 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_58c22f188eaadff7
  have hInt53 : (((77 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt54 : (((77 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt55 : (10322110188212997460897498745080602113785666243439741958787341763550542775753775650949695067873870001935443763273975626099728345319973430151105150415124634115 : Int) * ((77 * 2 ^ 520 : Nat) : Int) = (10322110188212997460897498745080602113785666243439741958787341763550542775753775650949695067873870001935443763273975626099728345319973430151105150415124634115 : Int) * ((77 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS001G013082E0AtanDown * q11EdgeS001G013082E0AtanH0) - ((q11EdgeS001G013082E0AtanDown * q11EdgeS001G013082E0AtanP6) / (13 : Rat))) = q11EdgeS001G013082E0AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((77 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt58 : (((77 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt59 : (10322110188453372119403831914649452057016519554252318404044112435170569660145510344904960623303990863068436940868392239426455487865172065824134517624431633917 : Int) * ((77 * 2 ^ 520 : Nat) : Int) = (10322110188453372119403831914649452057016519554252318404044112435170569660145510344904960623303990863068436940868392239426455487865172065824134517624431633917 : Int) * ((77 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS001G013082E0AtanDown * q11EdgeS001G013082E0AtanH0) + ((q11EdgeS001G013082E0AtanDown * q11EdgeS001G013082E0AtanP6) / (13 : Rat))) + (q11EdgeS001G013082E0AtanUp - q11EdgeS001G013082E0AtanDown)) = q11EdgeS001G013082E0AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_b864ff5f7daa1bd7 : q11EdgeS001G013082E0AtanShifted.lo = N3.frac (10322110188212997460897498745080602113785666243439741958787341763550542775753775650949695067873870001935443763273975626099728345319973430151105150415124634115) (((77 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G013082E0AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_73277b8f69ce9397 : q11EdgeS001G013082E0AtanShifted.hi = N3.frac (10322110188453372119403831914649452057016519554252318404044112435170569660145510344904960623303990863068436940868392239426455487865172065824134517624431633917) (((77 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G013082E0AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G013082E0AtanShifted_exact : atanS q11EdgeS001G013082E0AtanReduced = q11EdgeS001G013082E0AtanShifted := by
  refine q11AtanS082_exact q11EdgeS001G013082E0AtanReduced q11EdgeS001G013082E0AtanRatio q11EdgeS001G013082E0AtanIndex q11EdgeS001G013082E0AtanSeries q11EdgeS001G013082E0AtanShifted
    q11EdgeS001G013082E0AtanIndex_exact q11EdgeS001G013082E0AtanRatio_exact q11EdgeS001G013082E0AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G013082E0AtanSeries.lo = N3.frac (10322110188212997460897498745080602113785666243439741958787341763550542775753775650949695067873870001935443763273975626099728345319973430151105150415124634115) (((77 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_622b00afa2e0eb7f
  have hBridge5 : q11EdgeS001G013082E0AtanSeries.hi = N3.frac (10322110188453372119403831914649452057016519554252318404044112435170569660145510344904960623303990863068436940868392239426455487865172065824134517624431633917) (((77 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_58c22f188eaadff7
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((77 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt8 : (((77 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt9 : ((0 : Int) * ((77 * 2 ^ 520 : Nat) : Int) + (10322110188212997460897498745080602113785666243439741958787341763550542775753775650949695067873870001935443763273975626099728345319973430151105150415124634115 : Int) * 1) * (((77 * 2 ^ 520 : Nat) : Int) : Int) = (10322110188212997460897498745080602113785666243439741958787341763550542775753775650949695067873870001935443763273975626099728345319973430151105150415124634115 : Int) * 1 * ((77 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS001G013082E0AtanSeries.lo) = N3.frac (10322110188212997460897498745080602113785666243439741958787341763550542775753775650949695067873870001935443763273975626099728345319973430151105150415124634115) (((77 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((77 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt13 : (((77 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt14 : ((0 : Int) * ((77 * 2 ^ 520 : Nat) : Int) + (10322110188453372119403831914649452057016519554252318404044112435170569660145510344904960623303990863068436940868392239426455487865172065824134517624431633917 : Int) * 1) * (((77 * 2 ^ 520 : Nat) : Int) : Int) = (10322110188453372119403831914649452057016519554252318404044112435170569660145510344904960623303990863068436940868392239426455487865172065824134517624431633917 : Int) * 1 * ((77 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS001G013082E0AtanSeries.hi) = N3.frac (10322110188453372119403831914649452057016519554252318404044112435170569660145510344904960623303990863068436940868392239426455487865172065824134517624431633917) (((77 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS001G013082E0AtanShifted.lo = N3.frac (10322110188212997460897498745080602113785666243439741958787341763550542775753775650949695067873870001935443763273975626099728345319973430151105150415124634115) (((77 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b864ff5f7daa1bd7
  have hBridge17 : q11EdgeS001G013082E0AtanShifted.hi = N3.frac (10322110188453372119403831914649452057016519554252318404044112435170569660145510344904960623303990863068436940868392239426455487865172065824134517624431633917) (((77 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_73277b8f69ce9397
  have hInt18 : (((77 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt19 : (((77 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt20 : (10322110188212997460897498745080602113785666243439741958787341763550542775753775650949695067873870001935443763273975626099728345319973430151105150415124634115 : Int) * ((77 * 2 ^ 520 : Nat) : Int) = (10322110188212997460897498745080602113785666243439741958787341763550542775753775650949695067873870001935443763273975626099728345319973430151105150415124634115 : Int) * ((77 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS001G013082E0AtanSeries.lo) = q11EdgeS001G013082E0AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((77 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (((77 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt24 : (10322110188453372119403831914649452057016519554252318404044112435170569660145510344904960623303990863068436940868392239426455487865172065824134517624431633917 : Int) * ((77 * 2 ^ 520 : Nat) : Int) = (10322110188453372119403831914649452057016519554252318404044112435170569660145510344904960623303990863068436940868392239426455487865172065824134517624431633917 : Int) * ((77 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS001G013082E0AtanSeries.hi) = q11EdgeS001G013082E0AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS001G013082E0AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_4516f0ead0c114c7 : q11EdgeS001G013082E0AtanPositive.lo = N3.frac (38607697423686609121238205387939705982432847224142161305300653349257881425299791784219303936024321228390864964765114841816328103790595349406197336841190196446564410597735571) (((7343292236328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G013082E0AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_f51a4e58933cf301 : q11EdgeS001G013082E0AtanPositive.hi = N3.frac (38607697423709533035177472233561195727893821842542329212975551207581704703316851960100545030445151921747053348670692178619750715264447383101911843934548470309014104320082797) (((7343292236328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G013082E0AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G013082E0AtanPositive_exact : atanP q11EdgeS001G013082E0AtanMagnitude = q11EdgeS001G013082E0AtanPositive := by
  refine q11AtanP082_exact q11EdgeS001G013082E0AtanMagnitude q11EdgeS001G013082E0AtanReduced q11EdgeS001G013082E0AtanShifted q11EdgeS001G013082E0AtanPositive
    q11EdgeS001G013082E0AtanReduced_exact q11EdgeS001G013082E0AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G013082E0AtanMagnitude = N3.frac (187980219600197446609) (7345359631250000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (7345359631250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7345359631249999999 rfl
  have hInt7 : (1 : Int) * 7345359631250000000 < (187980219600197446609 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 180634859968947446608 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS001G013082E0AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS001G013082E0AtanShifted.lo = N3.frac (10322110188212997460897498745080602113785666243439741958787341763550542775753775650949695067873870001935443763273975626099728345319973430151105150415124634115) (((77 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b864ff5f7daa1bd7
  have hBridge24 : q11EdgeS001G013082E0AtanShifted.hi = N3.frac (10322110188453372119403831914649452057016519554252318404044112435170569660145510344904960623303990863068436940868392239426455487865172065824134517624431633917) (((77 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_73277b8f69ce9397
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((77 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (((7343292236328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7343292236328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 7343292236328124)
  have hInt33 : ((157079632679489661923 : Int) * ((77 * 2 ^ 520 : Nat) : Int) - (10322110188453372119403831914649452057016519554252318404044112435170569660145510344904960623303990863068436940868392239426455487865172065824134517624431633917 : Int) * 100000000000000000000) * (((7343292236328125 * 2 ^ 520 : Nat) : Int) : Int) = (38607697423686609121238205387939705982432847224142161305300653349257881425299791784219303936024321228390864964765114841816328103790595349406197336841190196446564410597735571 : Int) * 100000000000000000000 * ((77 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G013082E0AtanShifted.hi) = N3.frac (38607697423686609121238205387939705982432847224142161305300653349257881425299791784219303936024321228390864964765114841816328103790595349406197336841190196446564410597735571) (((7343292236328125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((77 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt42 : (((7343292236328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7343292236328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 7343292236328124)
  have hInt43 : ((314159265358979323847 : Int) * ((77 * 2 ^ 520 : Nat) : Int) - (10322110188212997460897498745080602113785666243439741958787341763550542775753775650949695067873870001935443763273975626099728345319973430151105150415124634115 : Int) * 200000000000000000000) * (((7343292236328125 * 2 ^ 520 : Nat) : Int) : Int) = (38607697423709533035177472233561195727893821842542329212975551207581704703316851960100545030445151921747053348670692178619750715264447383101911843934548470309014104320082797 : Int) * 200000000000000000000 * ((77 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G013082E0AtanShifted.lo) = N3.frac (38607697423709533035177472233561195727893821842542329212975551207581704703316851960100545030445151921747053348670692178619750715264447383101911843934548470309014104320082797) (((7343292236328125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS001G013082E0AtanPositive.lo = N3.frac (38607697423686609121238205387939705982432847224142161305300653349257881425299791784219303936024321228390864964765114841816328103790595349406197336841190196446564410597735571) (((7343292236328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_4516f0ead0c114c7
  have hBridge46 : q11EdgeS001G013082E0AtanPositive.hi = N3.frac (38607697423709533035177472233561195727893821842542329212975551207581704703316851960100545030445151921747053348670692178619750715264447383101911843934548470309014104320082797) (((7343292236328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f51a4e58933cf301
  have hInt47 : (((7343292236328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7343292236328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 7343292236328124)
  have hInt48 : (((7343292236328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7343292236328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 7343292236328124)
  have hInt49 : (38607697423686609121238205387939705982432847224142161305300653349257881425299791784219303936024321228390864964765114841816328103790595349406197336841190196446564410597735571 : Int) * ((7343292236328125 * 2 ^ 520 : Nat) : Int) = (38607697423686609121238205387939705982432847224142161305300653349257881425299791784219303936024321228390864964765114841816328103790595349406197336841190196446564410597735571 : Int) * ((7343292236328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G013082E0AtanShifted.hi) = q11EdgeS001G013082E0AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((7343292236328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7343292236328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 7343292236328124)
  have hInt52 : (((7343292236328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7343292236328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 7343292236328124)
  have hInt53 : (38607697423709533035177472233561195727893821842542329212975551207581704703316851960100545030445151921747053348670692178619750715264447383101911843934548470309014104320082797 : Int) * ((7343292236328125 * 2 ^ 520 : Nat) : Int) = (38607697423709533035177472233561195727893821842542329212975551207581704703316851960100545030445151921747053348670692178619750715264447383101911843934548470309014104320082797 : Int) * ((7343292236328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G013082E0AtanShifted.lo) = q11EdgeS001G013082E0AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS001G013082E0AtanValue_exact : atanI q11EdgeS001G013082E0AtanArgument = q11EdgeS001G013082E0AtanValue := by
  refine q11AtanI082_exact q11EdgeS001G013082E0AtanArgument q11EdgeS001G013082E0AtanMagnitude q11EdgeS001G013082E0AtanPositive q11EdgeS001G013082E0AtanValue
    q11EdgeS001G013082E0AtanMagnitude_exact q11EdgeS001G013082E0AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G013082E0AtanArgument = N3.frac (187980219600197446609) (7345359631250000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (7345359631250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7345359631249999999 rfl
  have hInt7 : (0 : Int) * 7345359631250000000 ≤ (187980219600197446609 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 187980219600197446609 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS001G013082E0AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G013082E0AtanPositive.lo = N3.frac (38607697423686609121238205387939705982432847224142161305300653349257881425299791784219303936024321228390864964765114841816328103790595349406197336841190196446564410597735571) (((7343292236328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_4516f0ead0c114c7
  have hBridge10 : q11EdgeS001G013082E0AtanPositive.hi = N3.frac (38607697423709533035177472233561195727893821842542329212975551207581704703316851960100545030445151921747053348670692178619750715264447383101911843934548470309014104320082797) (((7343292236328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f51a4e58933cf301
  have hInt11 : 0 < ((7343292236328125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 7343292236328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 7343292236328124)
  have hInt12 : (1684167065524 : Int) * ((7343292236328125 * 2 ^ 520 : Nat) : Int) ≤ (38607697423686609121238205387939705982432847224142161305300653349257881425299791784219303936024321228390864964765114841816328103790595349406197336841190196446564410597735571 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 11083408110430858548675336001622905595600240808658235925143173750392481917131576756829917022165274353951748005723676543487211867938275070487309901472961299146262809826820096 rfl
  have hInt13 : (38607697423686609121238205387939705982432847224142161305300653349257881425299791784219303936024321228390864964765114841816328103790595349406197336841190196446564410597735571 : Int) * 1099511627776 < ((1684167065524 : Int)+1) * ((7343292236328125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 14121699570369433850426224663949607876467902945873362953878169783947748315184417315771262688744187656110079462058536003283761007465042456023319760965233900853737190173179903 rfl
  have hBridge14 : (rdn q11EdgeS001G013082E0AtanPositive.lo) = N3.frac (1684167065524) 1099511627776 := root129_rdn_cert (1684167065524 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((7343292236328125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 7343292236328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 7343292236328124)
  have hInt16 : ((1684167065526 : Int)-1) * ((7343292236328125 * 2 ^ 520 : Nat) : Int) < (38607697423709533035177472233561195727893821842542329212975551207581704703316851960100545030445151921747053348670692178619750715264447383101911843934548470309014104320082797 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 11083410359990791982886863733938502284121154173469664666284993548350283166143833673980004925421210894814058411727652066376103022278016313572534331894423566716909856564969471 rfl
  have hInt17 : (38607697423709533035177472233561195727893821842542329212975551207581704703316851960100545030445151921747053348670692178619750715264447383101911843934548470309014104320082797 : Int) * 1099511627776 ≤ (1684167065526 : Int) * ((7343292236328125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 14121697320809500416214696931634011187946989581061934212736349985989947066172160398621174785488251115247769056054560480394869853125301212938095330543771633283090143435030528 rfl
  have hBridge18 : (rup q11EdgeS001G013082E0AtanPositive.hi) = N3.frac (1684167065526) 1099511627776 := root129_rup_cert (1684167065526 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS001G013082E0AtanValue.lo = N3.frac (421041766381) (274877906944) := rfl
  have hBridge20 : q11EdgeS001G013082E0AtanValue.hi = N3.frac (842083532763) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1684167065524 : Int) * 274877906944 = (421041766381 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS001G013082E0AtanPositive.lo) = q11EdgeS001G013082E0AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1684167065526 : Int) * 549755813888 = (842083532763 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS001G013082E0AtanPositive.hi) = q11EdgeS001G013082E0AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS001G013082E0 : EV := ⟨⟨((-83250835241 : Rat) / 549755813888), ((-166501670209 : Rat) / 1099511627776)⟩, ⟨((1928774789373 : Rat) / 2199023255552), ((1928774789599 : Rat) / 2199023255552)⟩, ⟨((421041766381 : Rat) / 274877906944), ((842083532763 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS001G013082E0AtU_exact : edge q11EdgeS001G013082E0U q11EdgeS001G013082Y = q11EdgeS001G013082E0 := by
  refine q11Edge082_exact q11EdgeS001G013082E0U q11EdgeS001G013082Y q11EdgeS001G013082E0LogArgument q11EdgeS001G013082E0AtanArgument q11EdgeS001G013082E0LogValue q11EdgeS001G013082E0AtanValue q11EdgeS001G013082E0
    q11EdgeS001G013082E0LogArgument_exact q11EdgeS001G013082E0AtanArgument_exact q11EdgeS001G013082E0LogValue_exact q11EdgeS001G013082E0AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G013082E0U = N3.frac (187980219600197446609) (78256693740363205000) := rfl
  have hBridge5 : q11EdgeS001G013082Y = N3.frac (1469071926250000) (15651338748072641) := rfl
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
  have hInt17 : 0 < (78256693740363205000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 78256693740363204999 rfl
  have hInt18 : (0 : Int) * 78256693740363205000 ≤ (187980219600197446609 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 187980219600197446609 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS001G013082E0U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (15651338748072641 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 15651338748072640 rfl
  have hInt22 : (0 : Int) * 15651338748072641 ≤ (1469071926250000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1469071926250000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS001G013082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS001G013082E0LogValue.lo = N3.frac (1928774789373) (1099511627776) := rfl
  have hBridge25 : q11EdgeS001G013082E0LogValue.hi = N3.frac (1928774789599) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1928774789373 : Int) * (2199023255552 : Int) = (1928774789373 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G013082E0LogValue.lo) = N3.frac (1928774789373) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1928774789599 : Int) * (2199023255552 : Int) = (1928774789599 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G013082E0LogValue.hi) = N3.frac (1928774789599) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS001G013082E0AtanValue.lo = N3.frac (421041766381) (274877906944) := rfl
  have hBridge37 : q11EdgeS001G013082E0AtanValue.hi = N3.frac (842083532763) (549755813888) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1928774789373 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-270248466179 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G013082E0LogValue.lo) - (1 : Rat)) = N3.frac (-270248466179) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (78256693740363205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (172088289437669314886012764160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (187980219600197446609 : Int) * (-270248466179 : Int) * (172088289437669314886012764160000 : Int) = (-50801366018944952551634494737011 : Int) * 78256693740363205000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS001G013082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G013082E0LogValue.lo) - (1 : Rat))) = N3.frac (-50801366018944952551634494737011) (172088289437669314886012764160000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (15651338748072641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (268887952246358304509394944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (1469071926250000 : Int) * (421041766381 : Int) * (268887952246358304509394944 : Int) = (38658789923064885087578125 : Int) * 15651338748072641 * 274877906944 := rfl
  have hBridge52 : (q11EdgeS001G013082Y * q11EdgeS001G013082E0AtanValue.lo) = N3.frac (38658789923064885087578125) (268887952246358304509394944) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (172088289437669314886012764160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (268887952246358304509394944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (172088289437669314886012764160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-50801366018944952551634494737011 : Int) * 268887952246358304509394944 + (38658789923064885087578125 : Int) * 172088289437669314886012764160000) * (172088289437669314886012764160000 : Int) = (-26059740468183426095584494737011 : Int) * 172088289437669314886012764160000 * 268887952246358304509394944 := rfl
  have hBridge57 : ((q11EdgeS001G013082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G013082E0LogValue.lo) - (1 : Rat))) + (q11EdgeS001G013082Y * q11EdgeS001G013082E0AtanValue.lo)) = N3.frac (-26059740468183426095584494737011) (172088289437669314886012764160000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1928774789599 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-270248465953 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G013082E0LogValue.hi) - (1 : Rat)) = N3.frac (-270248465953) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (78256693740363205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (172088289437669314886012764160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (187980219600197446609 : Int) * (-270248465953 : Int) * (172088289437669314886012764160000 : Int) = (-50801365976461422921989871803377 : Int) * 78256693740363205000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS001G013082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G013082E0LogValue.hi) - (1 : Rat))) = N3.frac (-50801365976461422921989871803377) (172088289437669314886012764160000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (15651338748072641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (537775904492716609018789888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (1469071926250000 : Int) * (842083532763 : Int) * (537775904492716609018789888 : Int) = (77317579846221587170546875 : Int) * 15651338748072641 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS001G013082Y * q11EdgeS001G013082E0AtanValue.hi) = N3.frac (77317579846221587170546875) (537775904492716609018789888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (172088289437669314886012764160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (537775904492716609018789888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (172088289437669314886012764160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-50801365976461422921989871803377 : Int) * 537775904492716609018789888 + (77317579846221587170546875 : Int) * 172088289437669314886012764160000) * (172088289437669314886012764160000 : Int) = (-26059740425670515027414871803377 : Int) * 172088289437669314886012764160000 * 537775904492716609018789888 := rfl
  have hBridge77 : ((q11EdgeS001G013082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G013082E0LogValue.hi) - (1 : Rat))) + (q11EdgeS001G013082Y * q11EdgeS001G013082E0AtanValue.hi)) = N3.frac (-26059740425670515027414871803377) (172088289437669314886012764160000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (172088289437669314886012764160000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-166501670482 : Int) * 172088289437669314886012764160000 ≤ (-26059740468183426095584494737011 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 169398181132890674576829882302464 rfl
  have hInt80 : (-26059740468183426095584494737011 : Int) * 1099511627776 < ((-166501670482 : Int)+1) * 172088289437669314886012764160000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2690108304778640309182881857535 rfl
  have hBridge81 : (rdn ((q11EdgeS001G013082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G013082E0LogValue.lo) - (1 : Rat))) + (q11EdgeS001G013082Y * q11EdgeS001G013082E0AtanValue.lo))) = N3.frac (-166501670482) 1099511627776 := root129_rdn_cert (-166501670482 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (172088289437669314886012764160000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-166501670209 : Int)-1) * 172088289437669314886012764160000 < (-26059740425670515027414871803377 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 104823504146346038217417789800447 rfl
  have hInt84 : (-26059740425670515027414871803377 : Int) * 1099511627776 ≤ (-166501670209 : Int) * 172088289437669314886012764160000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 67264785291323276668594974359552 rfl
  have hBridge85 : (rup ((q11EdgeS001G013082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G013082E0LogValue.hi) - (1 : Rat))) + (q11EdgeS001G013082Y * q11EdgeS001G013082E0AtanValue.hi))) = N3.frac (-166501670209) 1099511627776 := root129_rup_cert (-166501670209 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS001G013082E0.g.lo = N3.frac (-83250835241) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-166501670482 : Int) * 549755813888 = (-83250835241 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS001G013082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G013082E0LogValue.lo) - (1 : Rat))) + (q11EdgeS001G013082Y * q11EdgeS001G013082E0AtanValue.lo))) = q11EdgeS001G013082E0.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS001G013082E0.g.hi = N3.frac (-166501670209) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-166501670209 : Int) * 1099511627776 = (-166501670209 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS001G013082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G013082E0LogValue.hi) - (1 : Rat))) + (q11EdgeS001G013082Y * q11EdgeS001G013082E0AtanValue.hi))) = q11EdgeS001G013082E0.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS001G013082E0.l.lo = N3.frac (1928774789373) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1928774789373 : Int) * 2199023255552 = (1928774789373 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G013082E0LogValue.lo) = q11EdgeS001G013082E0.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS001G013082E0.l.hi = N3.frac (1928774789599) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1928774789599 : Int) * 2199023255552 = (1928774789599 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G013082E0LogValue.hi) = q11EdgeS001G013082E0.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS001G013082E0.a.lo = N3.frac (421041766381) (274877906944) := rfl
  have hInt107 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (421041766381 : Int) * 274877906944 = (421041766381 : Int) * 274877906944 := rfl
  have hBridge110 : q11EdgeS001G013082E0AtanValue.lo = q11EdgeS001G013082E0.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS001G013082E0.a.hi = N3.frac (842083532763) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (842083532763 : Int) * 549755813888 = (842083532763 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS001G013082E0AtanValue.hi = q11EdgeS001G013082E0.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS001G013082E0_exact : edge (q11EdgeS001G013082X) q11EdgeS001G013082Y = q11EdgeS001G013082E0 := by
  rw [q11EdgeS001G013082E0U_exact]
  exact q11EdgeS001G013082E0AtU_exact

end Li2Lean.P0.Q11Data
end
