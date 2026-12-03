/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S004G016.Coordinates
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
def q11EdgeS004G016082P00U : Rat := ((20066904191834757 : Rat) / 10781442732152500)
def q11EdgeS004G016082P00LogArgument : Rat := ((464930104112494040466816907311549 : Rat) / 116239507386683963857283256250000)
def q11EdgeS004G016082P00AtanArgument : Rat := ((6688968063944919 : Rat) / 2629944238281250)
theorem q11EdgeS004G016082P00U_exact : q11EdgeS004G016082X - pinnedEdge 0 = q11EdgeS004G016082P00U := by
  have hBridge1 : q11EdgeS004G016082X = N3.frac (11381132437436441) (5390721366076250) := rfl
  have hBridge2 : pinnedEdge 0 = N3.frac (8) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5390721366076250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (10781442732152500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((11381132437436441 : Int) * 32 - (8 : Int) * 5390721366076250) * (10781442732152500 : Int) = (20066904191834757 : Int) * 5390721366076250 * 32 := rfl
  have hBridge7 : (q11EdgeS004G016082X - pinnedEdge 0) = N3.frac (20066904191834757) (10781442732152500) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS004G016082P00U = N3.frac (20066904191834757) (10781442732152500) := rfl
  have hInt9 : (10781442732152500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (10781442732152500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (20066904191834757 : Int) * 10781442732152500 = (20066904191834757 : Int) * 10781442732152500 := rfl
  have hBridge12 : (q11EdgeS004G016082X - pinnedEdge 0) = q11EdgeS004G016082P00U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS004G016082P00LogArgument_exact : q11EdgeS004G016082P00U ^ 2 + q11EdgeS004G016082Y ^ 2 = q11EdgeS004G016082P00LogArgument := by
  have hBridge1 : q11EdgeS004G016082P00U = N3.frac (20066904191834757) (10781442732152500) := rfl
  have hInt2 : (10781442732152500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (10781442732152500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (116239507386683963857283256250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (20066904191834757 : Int) * (20066904191834757 : Int) * (116239507386683963857283256250000 : Int) = (402680643844275341965229993249049 : Int) * 10781442732152500 * 10781442732152500 := rfl
  have hBridge6 : (q11EdgeS004G016082P00U * q11EdgeS004G016082P00U) = N3.frac (402680643844275341965229993249049) (116239507386683963857283256250000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G016082P00U ^ 2) = (q11EdgeS004G016082P00U * q11EdgeS004G016082P00U) := pow_two q11EdgeS004G016082P00U
  have hBridge8 : (q11EdgeS004G016082P00U ^ 2) = N3.frac (402680643844275341965229993249049) (116239507386683963857283256250000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G016082Y = N3.frac (6311866171875) (8625154185722) := rfl
  have hInt10 : (8625154185722 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (8625154185722 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (74393284727477736868661284 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (6311866171875 : Int) * (6311866171875 : Int) * (74393284727477736868661284 : Int) = (39839654571659967041015625 : Int) * 8625154185722 * 8625154185722 := rfl
  have hBridge14 : (q11EdgeS004G016082Y * q11EdgeS004G016082Y) = N3.frac (39839654571659967041015625) (74393284727477736868661284) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS004G016082Y ^ 2) = (q11EdgeS004G016082Y * q11EdgeS004G016082Y) := pow_two q11EdgeS004G016082Y
  have hBridge16 : (q11EdgeS004G016082Y ^ 2) = N3.frac (39839654571659967041015625) (74393284727477736868661284) := hBridge15.trans hBridge14
  have hInt17 : (116239507386683963857283256250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (74393284727477736868661284 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (116239507386683963857283256250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((402680643844275341965229993249049 : Int) * 74393284727477736868661284 + (39839654571659967041015625 : Int) * 116239507386683963857283256250000) * (116239507386683963857283256250000 : Int) = (464930104112494040466816907311549 : Int) * 116239507386683963857283256250000 * 74393284727477736868661284 := rfl
  have hBridge21 : ((q11EdgeS004G016082P00U ^ 2) + (q11EdgeS004G016082Y ^ 2)) = N3.frac (464930104112494040466816907311549) (116239507386683963857283256250000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS004G016082P00LogArgument = N3.frac (464930104112494040466816907311549) (116239507386683963857283256250000) := rfl
  have hInt23 : (116239507386683963857283256250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (116239507386683963857283256250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (464930104112494040466816907311549 : Int) * 116239507386683963857283256250000 = (464930104112494040466816907311549 : Int) * 116239507386683963857283256250000 := rfl
  have hBridge26 : ((q11EdgeS004G016082P00U ^ 2) + (q11EdgeS004G016082Y ^ 2)) = q11EdgeS004G016082P00LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS004G016082P00AtanArgument_exact : q11EdgeS004G016082P00U / q11EdgeS004G016082Y = q11EdgeS004G016082P00AtanArgument := by
  have hBridge1 : q11EdgeS004G016082P00U = N3.frac (20066904191834757) (10781442732152500) := rfl
  have hBridge2 : q11EdgeS004G016082Y = N3.frac (6311866171875) (8625154185722) := rfl
  have hInt3 : (10781442732152500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (8625154185722 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2629944238281250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (6311866171875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (20066904191834757 : Int) * 8625154185722 * (2629944238281250 : Int) = (6688968063944919 : Int) * 10781442732152500 * (6311866171875 : Int) := rfl
  have hBridge8 : (q11EdgeS004G016082P00U / q11EdgeS004G016082Y) = N3.frac (6688968063944919) (2629944238281250) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS004G016082P00AtanArgument = N3.frac (6688968063944919) (2629944238281250) := rfl
  have hInt10 : (2629944238281250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (2629944238281250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6688968063944919 : Int) * 2629944238281250 = (6688968063944919 : Int) * 2629944238281250 := rfl
  have hBridge13 : (q11EdgeS004G016082P00U / q11EdgeS004G016082Y) = q11EdgeS004G016082P00AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS004G016082P00LogK : Int := 2
def q11EdgeS004G016082P00LogDown : Rat := ((1099445590977 : Rat) / 1099511627776)
def q11EdgeS004G016082P00LogUp : Rat := ((549722795489 : Rat) / 549755813888)
def q11EdgeS004G016082P00LogY : Rat := ((-66036799 : Rat) / 2198957218753)
theorem q11EdgeS004G016082P00LogK_exact : logRed q11EdgeS004G016082P00LogArgument = q11EdgeS004G016082P00LogK := by
  have hBridge1 : q11EdgeS004G016082P00LogArgument = N3.frac (464930104112494040466816907311549) (116239507386683963857283256250000) := rfl
  have hInt2 : (116239507386683963857283256250000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (45047440098551592893272761660949 : Int) * 464930104112494040466816907311549 + (-180178938175887350117197598485352 : Int) * 116239507386683963857283256250000 = 1 := rfl
  have hBridge4 : q11EdgeS004G016082P00LogArgument.num = (464930104112494040466816907311549 : Int) ∧ q11EdgeS004G016082P00LogArgument.den = (116239507386683963857283256250000 : Nat) := N3.canonical hInt2 (45047440098551592893272761660949) (-180178938175887350117197598485352) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 108 ≤ 464930104112494040466816907311549 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (464930104112494040466816907311549 : Nat) < 2 ^ (108 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 464930104112494040466816907311549 = 108 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 106 ≤ 116239507386683963857283256250000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (116239507386683963857283256250000 : Nat) < 2 ^ (106 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 116239507386683963857283256250000 = 106 := N3.log2 hInt8 hInt9
  have hBridge11 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt12 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt13 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge14 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := hBridge14
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge11
  have hInt17 : (116239507386683963857283256250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (464958029546735855429133025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (464930104112494040466816907311549 : Int) * 1 * (464958029546735855429133025000000 : Int) = (464930104112494040466816907311549 : Int) * 116239507386683963857283256250000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS004G016082P00LogArgument / pow2z (2 : Int)) = N3.frac (464930104112494040466816907311549) (464958029546735855429133025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (464958029546735855429133025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 464958029546735855429133024999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (464930104112494040466816907311549 : Int) * 3 ≤ (4 : Int) * 464958029546735855429133025000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 465041805849461300316081378065353 rfl
  have hBridge42 : (q11EdgeS004G016082P00LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (464958029546735855429133025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 464958029546735855429133024999999 rfl
  have hInt45 : (2 : Int) * 464958029546735855429133025000000 ≤ (464930104112494040466816907311549 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 464874253244010410542184671934647 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS004G016082P00LogArgument / pow2z (2 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (108 : Int) - 106 = 2 := rfl
  have he : (Nat.log2 q11EdgeS004G016082P00LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS004G016082P00LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 464930104112494040466816907311549 : Int) - (Nat.log2 116239507386683963857283256250000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS004G016082P00LogArgument (2) he hBridge42 hBridge46
theorem q11EdgeS004G016082P00LogDown_exact : rdn (q11EdgeS004G016082P00LogArgument / pow2z q11EdgeS004G016082P00LogK) = q11EdgeS004G016082P00LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G016082P00LogK = pow2z (2 : Int) := by simp only [q11EdgeS004G016082P00LogK]
  have hBridge8 : pow2z q11EdgeS004G016082P00LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G016082P00LogArgument = N3.frac (464930104112494040466816907311549) (116239507386683963857283256250000) := rfl
  have hInt10 : (116239507386683963857283256250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (464958029546735855429133025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (464930104112494040466816907311549 : Int) * 1 * (464958029546735855429133025000000 : Int) = (464930104112494040466816907311549 : Int) * 116239507386683963857283256250000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS004G016082P00LogArgument / pow2z q11EdgeS004G016082P00LogK) = N3.frac (464930104112494040466816907311549) (464958029546735855429133025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (464958029546735855429133025000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1099445590977 : Int) * 464958029546735855429133025000000 ≤ (464930104112494040466816907311549 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 281044239170280057606641528985024 rfl
  have hInt18 : (464930104112494040466816907311549 : Int) * 1099511627776 < ((1099445590977 : Int)+1) * 464958029546735855429133025000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 183913790376455797822491496014975 rfl
  have hBridge19 : (rdn (q11EdgeS004G016082P00LogArgument / pow2z q11EdgeS004G016082P00LogK)) = N3.frac (1099445590977) 1099511627776 := root129_rdn_cert (1099445590977 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G016082P00LogDown = N3.frac (1099445590977) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1099445590977 : Int) * 1099511627776 = (1099445590977 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS004G016082P00LogArgument / pow2z q11EdgeS004G016082P00LogK)) = q11EdgeS004G016082P00LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G016082P00LogUp_exact : rup (q11EdgeS004G016082P00LogArgument / pow2z q11EdgeS004G016082P00LogK) = q11EdgeS004G016082P00LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G016082P00LogK = pow2z (2 : Int) := by simp only [q11EdgeS004G016082P00LogK]
  have hBridge8 : pow2z q11EdgeS004G016082P00LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G016082P00LogArgument = N3.frac (464930104112494040466816907311549) (116239507386683963857283256250000) := rfl
  have hInt10 : (116239507386683963857283256250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (464958029546735855429133025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (464930104112494040466816907311549 : Int) * 1 * (464958029546735855429133025000000 : Int) = (464930104112494040466816907311549 : Int) * 116239507386683963857283256250000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS004G016082P00LogArgument / pow2z q11EdgeS004G016082P00LogK) = N3.frac (464930104112494040466816907311549) (464958029546735855429133025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (464958029546735855429133025000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1099445590978 : Int)-1) * 464958029546735855429133025000000 < (464930104112494040466816907311549 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 281044239170280057606641528985023 rfl
  have hInt18 : (464930104112494040466816907311549 : Int) * 1099511627776 ≤ (1099445590978 : Int) * 464958029546735855429133025000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 183913790376455797822491496014976 rfl
  have hBridge19 : (rup (q11EdgeS004G016082P00LogArgument / pow2z q11EdgeS004G016082P00LogK)) = N3.frac (1099445590978) 1099511627776 := root129_rup_cert (1099445590978 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G016082P00LogUp = N3.frac (549722795489) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1099445590978 : Int) * 549755813888 = (549722795489 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS004G016082P00LogArgument / pow2z q11EdgeS004G016082P00LogK)) = q11EdgeS004G016082P00LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G016082P00LogY_exact : logCoordinate q11EdgeS004G016082P00LogDown = q11EdgeS004G016082P00LogY := by
  have hBridge1 : q11EdgeS004G016082P00LogDown = N3.frac (1099445590977) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1099445590977 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-66036799 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS004G016082P00LogDown - (1 : Rat)) = N3.frac (-66036799) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1099445590977 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2198957218753 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS004G016082P00LogDown + (1 : Rat)) = N3.frac (2198957218753) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2198957218753 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2198957218753 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-66036799 : Int) * 1099511627776 * (2198957218753 : Int) = (-66036799 : Int) * 1099511627776 * (2198957218753 : Int) := rfl
  have hBridge19 : ((q11EdgeS004G016082P00LogDown - (1 : Rat)) / (q11EdgeS004G016082P00LogDown + (1 : Rat))) = N3.frac (-66036799) (2198957218753) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS004G016082P00LogDown = ((q11EdgeS004G016082P00LogDown - (1 : Rat)) / (q11EdgeS004G016082P00LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS004G016082P00LogDown = N3.frac (-66036799) (2198957218753) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS004G016082P00LogY = N3.frac (-66036799) (2198957218753) := rfl
  have hInt23 : (2198957218753 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2198957218753 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-66036799 : Int) * 2198957218753 = (-66036799 : Int) * 2198957218753 := rfl
  have hBridge26 : logCoordinate q11EdgeS004G016082P00LogDown = q11EdgeS004G016082P00LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS004G016082P00LogH0 : Rat := ((9159484677139231728840387916644479537433235757741133372060278030667323347712697050781947590216915465719210553396905140597058412 : Rat) / 9159484674385711618612789586000032768571176717356096684441903586612057205292568775258282776633411290251479932601803708663979785)
def q11EdgeS004G016082P00LogH1 : Rat := ((631416934717390381341388513314378204005296010037558877591430156055172727195874358118668645678625465827 : Rat) / 1894250803127163279593944696558406681691327176091774370848030450967681904900700032656222331215080233865)
def q11EdgeS004G016082P00LogH2 : Rat := ((78349082618013168530450835322077620308679581436455732779052213453840464607072 : Rat) / 391745412837709426436700496282615487839953848517972093525985617970661153150985)
def q11EdgeS004G016082P00LogH3 : Rat := ((2314740527098167103805692163243662870615249206395375 : Rat) / 16203183678321517766960950489464778195186607595806133)
def q11EdgeS004G016082P00LogH4 : Rat := ((53189541388212949443122708 : Rat) / 478705872140686980392625891)
def q11EdgeS004G016082P00LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G016082P00LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G016082P00LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G016082P00LogP1 : Rat := ((4360858822166401 : Rat) / 4835412849905929094875009)
def q11EdgeS004G016082P00LogP2 : Rat := ((19017089666866530221706933292801 : Rat) / 23381217429035379173103824660122335057989332750081)
def q11EdgeS004G016082P00LogP3 : Rat := ((82930843245684412151516553443899005347277379201 : Rat) / 113057839202802143271775035002197831988442669124955871147470596816929625729)
def q11EdgeS004G016082P00LogP4 : Rat := ((361649699397641757405750094631285965555317971158512464398425601 : Rat) / 546681328463827786318598758025514193850310873330959414386155974305247303001645031069616834405506561)
def q11EdgeS004G016082P00LogP5 : Rat := ((1577103282152033015407916119774252461593437119496111106487582837619864440432001 : Rat) / 2643429920457636830768481843001452458462100062729032232162165537261776971224406572946113355449757948124525233074113624434049)
def q11EdgeS004G016082P00LogP6 : Rat := ((6877524761440279883730253385350450145841511823718493843539829435121019599264768114715147398401 : Rat) / 12782075005206665166879259618621262368749932018185169318124005341908520693912367962188973226683077910212109645533776184883824177999142361724018781441)
theorem q11EdgeS004G016082P00LogH6_exact : hsum (q11EdgeS004G016082P00LogY ^ 2) 6 0 = q11EdgeS004G016082P00LogH6 := by
  have hBridge1 : q11EdgeS004G016082P00LogY = N3.frac (-66036799) (2198957218753) := rfl
  have hInt2 : (2198957218753 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2198957218753 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4835412849905929094875009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-66036799 : Int) * (-66036799 : Int) * (4835412849905929094875009 : Int) = (4360858822166401 : Int) * 2198957218753 * 2198957218753 := rfl
  have hBridge6 : (q11EdgeS004G016082P00LogY * q11EdgeS004G016082P00LogY) = N3.frac (4360858822166401) (4835412849905929094875009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G016082P00LogY ^ 2) = (q11EdgeS004G016082P00LogY * q11EdgeS004G016082P00LogY) := pow_two q11EdgeS004G016082P00LogY
  have hBridge8 : (q11EdgeS004G016082P00LogY ^ 2) = N3.frac (4360858822166401) (4835412849905929094875009) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G016082P00LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS004G016082P00LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS004G016082P00LogH5_exact : hsum (q11EdgeS004G016082P00LogY ^ 2) 5 1 = q11EdgeS004G016082P00LogH5 := by
  have hBridge1 : q11EdgeS004G016082P00LogY = N3.frac (-66036799) (2198957218753) := rfl
  have hInt2 : (2198957218753 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2198957218753 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4835412849905929094875009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-66036799 : Int) * (-66036799 : Int) * (4835412849905929094875009 : Int) = (4360858822166401 : Int) * 2198957218753 * 2198957218753 := rfl
  have hBridge6 : (q11EdgeS004G016082P00LogY * q11EdgeS004G016082P00LogY) = N3.frac (4360858822166401) (4835412849905929094875009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G016082P00LogY ^ 2) = (q11EdgeS004G016082P00LogY * q11EdgeS004G016082P00LogY) := pow_two q11EdgeS004G016082P00LogY
  have hBridge8 : (q11EdgeS004G016082P00LogY ^ 2) = N3.frac (4360858822166401) (4835412849905929094875009) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G016082P00LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G016082P00LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (4835412849905929094875009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (4360858822166401 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 4835412849905929094875009 * 1 := rfl
  have hBridge23 : ((q11EdgeS004G016082P00LogY ^ 2) * q11EdgeS004G016082P00LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G016082P00LogY ^ 2) * q11EdgeS004G016082P00LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G016082P00LogY ^ 2) * q11EdgeS004G016082P00LogH6)) = q11EdgeS004G016082P00LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G016082P00LogY ^ 2) 5 0 q11EdgeS004G016082P00LogH6 q11EdgeS004G016082P00LogH5 q11EdgeS004G016082P00LogH6_exact hBridge32
theorem q11EdgeS004G016082P00LogH4_exact : hsum (q11EdgeS004G016082P00LogY ^ 2) 4 2 = q11EdgeS004G016082P00LogH4 := by
  have hBridge1 : q11EdgeS004G016082P00LogY = N3.frac (-66036799) (2198957218753) := rfl
  have hInt2 : (2198957218753 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2198957218753 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4835412849905929094875009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-66036799 : Int) * (-66036799 : Int) * (4835412849905929094875009 : Int) = (4360858822166401 : Int) * 2198957218753 * 2198957218753 := rfl
  have hBridge6 : (q11EdgeS004G016082P00LogY * q11EdgeS004G016082P00LogY) = N3.frac (4360858822166401) (4835412849905929094875009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G016082P00LogY ^ 2) = (q11EdgeS004G016082P00LogY * q11EdgeS004G016082P00LogY) := pow_two q11EdgeS004G016082P00LogY
  have hBridge8 : (q11EdgeS004G016082P00LogY ^ 2) = N3.frac (4360858822166401) (4835412849905929094875009) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G016082P00LogH4 = N3.frac (53189541388212949443122708) (478705872140686980392625891) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G016082P00LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (4835412849905929094875009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (53189541348965220043625099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (4360858822166401 : Int) * (1 : Int) * (53189541348965220043625099 : Int) = (4360858822166401 : Int) * 4835412849905929094875009 * 11 := rfl
  have hBridge23 : ((q11EdgeS004G016082P00LogY ^ 2) * q11EdgeS004G016082P00LogH5) = N3.frac (4360858822166401) (53189541348965220043625099) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (53189541348965220043625099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (478705872140686980392625891 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 53189541348965220043625099 + (4360858822166401 : Int) * 9) * (478705872140686980392625891 : Int) = (53189541388212949443122708 : Int) * 9 * 53189541348965220043625099 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G016082P00LogY ^ 2) * q11EdgeS004G016082P00LogH5)) = N3.frac (53189541388212949443122708) (478705872140686980392625891) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (478705872140686980392625891 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (478705872140686980392625891 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (53189541388212949443122708 : Int) * 478705872140686980392625891 = (53189541388212949443122708 : Int) * 478705872140686980392625891 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G016082P00LogY ^ 2) * q11EdgeS004G016082P00LogH5)) = q11EdgeS004G016082P00LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G016082P00LogY ^ 2) 4 1 q11EdgeS004G016082P00LogH5 q11EdgeS004G016082P00LogH4 q11EdgeS004G016082P00LogH5_exact hBridge32
theorem q11EdgeS004G016082P00LogH3_exact : hsum (q11EdgeS004G016082P00LogY ^ 2) 3 3 = q11EdgeS004G016082P00LogH3 := by
  have hBridge1 : q11EdgeS004G016082P00LogY = N3.frac (-66036799) (2198957218753) := rfl
  have hInt2 : (2198957218753 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2198957218753 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4835412849905929094875009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-66036799 : Int) * (-66036799 : Int) * (4835412849905929094875009 : Int) = (4360858822166401 : Int) * 2198957218753 * 2198957218753 := rfl
  have hBridge6 : (q11EdgeS004G016082P00LogY * q11EdgeS004G016082P00LogY) = N3.frac (4360858822166401) (4835412849905929094875009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G016082P00LogY ^ 2) = (q11EdgeS004G016082P00LogY * q11EdgeS004G016082P00LogY) := pow_two q11EdgeS004G016082P00LogY
  have hBridge8 : (q11EdgeS004G016082P00LogY ^ 2) = N3.frac (4360858822166401) (4835412849905929094875009) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G016082P00LogH3 = N3.frac (2314740527098167103805692163243662870615249206395375) (16203183678321517766960950489464778195186607595806133) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G016082P00LogH4 = N3.frac (53189541388212949443122708) (478705872140686980392625891) := rfl
  have hInt19 : (4835412849905929094875009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (478705872140686980392625891 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2314740525474502538137278641352111170740943942258019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (4360858822166401 : Int) * (53189541388212949443122708 : Int) * (2314740525474502538137278641352111170740943942258019 : Int) = (231952080809773360270221671410615037733908 : Int) * 4835412849905929094875009 * 478705872140686980392625891 := rfl
  have hBridge23 : ((q11EdgeS004G016082P00LogY ^ 2) * q11EdgeS004G016082P00LogH4) = N3.frac (231952080809773360270221671410615037733908) (2314740525474502538137278641352111170740943942258019) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2314740525474502538137278641352111170740943942258019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (16203183678321517766960950489464778195186607595806133 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2314740525474502538137278641352111170740943942258019 + (231952080809773360270221671410615037733908 : Int) * 7) * (16203183678321517766960950489464778195186607595806133 : Int) = (2314740527098167103805692163243662870615249206395375 : Int) * 7 * 2314740525474502538137278641352111170740943942258019 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G016082P00LogY ^ 2) * q11EdgeS004G016082P00LogH4)) = N3.frac (2314740527098167103805692163243662870615249206395375) (16203183678321517766960950489464778195186607595806133) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (16203183678321517766960950489464778195186607595806133 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (16203183678321517766960950489464778195186607595806133 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2314740527098167103805692163243662870615249206395375 : Int) * 16203183678321517766960950489464778195186607595806133 = (2314740527098167103805692163243662870615249206395375 : Int) * 16203183678321517766960950489464778195186607595806133 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G016082P00LogY ^ 2) * q11EdgeS004G016082P00LogH4)) = q11EdgeS004G016082P00LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G016082P00LogY ^ 2) 3 2 q11EdgeS004G016082P00LogH4 q11EdgeS004G016082P00LogH3 q11EdgeS004G016082P00LogH4_exact hBridge32
theorem q11EdgeS004G016082P00LogH2_exact : hsum (q11EdgeS004G016082P00LogY ^ 2) 2 4 = q11EdgeS004G016082P00LogH2 := by
  have hBridge1 : q11EdgeS004G016082P00LogY = N3.frac (-66036799) (2198957218753) := rfl
  have hInt2 : (2198957218753 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2198957218753 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4835412849905929094875009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-66036799 : Int) * (-66036799 : Int) * (4835412849905929094875009 : Int) = (4360858822166401 : Int) * 2198957218753 * 2198957218753 := rfl
  have hBridge6 : (q11EdgeS004G016082P00LogY * q11EdgeS004G016082P00LogY) = N3.frac (4360858822166401) (4835412849905929094875009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G016082P00LogY ^ 2) = (q11EdgeS004G016082P00LogY * q11EdgeS004G016082P00LogY) := pow_two q11EdgeS004G016082P00LogY
  have hBridge8 : (q11EdgeS004G016082P00LogY ^ 2) = N3.frac (4360858822166401) (4835412849905929094875009) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G016082P00LogH2 = N3.frac (78349082618013168530450835322077620308679581436455732779052213453840464607072) (391745412837709426436700496282615487839953848517972093525985617970661153150985) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G016082P00LogH3 = N3.frac (2314740527098167103805692163243662870615249206395375) (16203183678321517766960950489464778195186607595806133) := rfl
  have hInt19 : (4835412849905929094875009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (16203183678321517766960950489464778195186607595806133 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (78349082567541885287340099256523097567990769703594418705197123594132230630197 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (4360858822166401 : Int) * (2314740527098167103805692163243662870615249206395375 : Int) * (78349082567541885287340099256523097567990769703594418705197123594132230630197 : Int) = (10094256648622147213110904548137762346572262814771017971941646795375 : Int) * 4835412849905929094875009 * 16203183678321517766960950489464778195186607595806133 := rfl
  have hBridge23 : ((q11EdgeS004G016082P00LogY ^ 2) * q11EdgeS004G016082P00LogH3) = N3.frac (10094256648622147213110904548137762346572262814771017971941646795375) (78349082567541885287340099256523097567990769703594418705197123594132230630197) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (78349082567541885287340099256523097567990769703594418705197123594132230630197 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (391745412837709426436700496282615487839953848517972093525985617970661153150985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 78349082567541885287340099256523097567990769703594418705197123594132230630197 + (10094256648622147213110904548137762346572262814771017971941646795375 : Int) * 5) * (391745412837709426436700496282615487839953848517972093525985617970661153150985 : Int) = (78349082618013168530450835322077620308679581436455732779052213453840464607072 : Int) * 5 * 78349082567541885287340099256523097567990769703594418705197123594132230630197 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G016082P00LogY ^ 2) * q11EdgeS004G016082P00LogH3)) = N3.frac (78349082618013168530450835322077620308679581436455732779052213453840464607072) (391745412837709426436700496282615487839953848517972093525985617970661153150985) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (391745412837709426436700496282615487839953848517972093525985617970661153150985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (391745412837709426436700496282615487839953848517972093525985617970661153150985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (78349082618013168530450835322077620308679581436455732779052213453840464607072 : Int) * 391745412837709426436700496282615487839953848517972093525985617970661153150985 = (78349082618013168530450835322077620308679581436455732779052213453840464607072 : Int) * 391745412837709426436700496282615487839953848517972093525985617970661153150985 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G016082P00LogY ^ 2) * q11EdgeS004G016082P00LogH3)) = q11EdgeS004G016082P00LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G016082P00LogY ^ 2) 2 3 q11EdgeS004G016082P00LogH3 q11EdgeS004G016082P00LogH2 q11EdgeS004G016082P00LogH3_exact hBridge32
theorem q11EdgeS004G016082P00LogH1_exact : hsum (q11EdgeS004G016082P00LogY ^ 2) 1 5 = q11EdgeS004G016082P00LogH1 := by
  have hBridge1 : q11EdgeS004G016082P00LogY = N3.frac (-66036799) (2198957218753) := rfl
  have hInt2 : (2198957218753 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2198957218753 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4835412849905929094875009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-66036799 : Int) * (-66036799 : Int) * (4835412849905929094875009 : Int) = (4360858822166401 : Int) * 2198957218753 * 2198957218753 := rfl
  have hBridge6 : (q11EdgeS004G016082P00LogY * q11EdgeS004G016082P00LogY) = N3.frac (4360858822166401) (4835412849905929094875009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G016082P00LogY ^ 2) = (q11EdgeS004G016082P00LogY * q11EdgeS004G016082P00LogY) := pow_two q11EdgeS004G016082P00LogY
  have hBridge8 : (q11EdgeS004G016082P00LogY ^ 2) = N3.frac (4360858822166401) (4835412849905929094875009) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G016082P00LogH1 = N3.frac (631416934717390381341388513314378204005296010037558877591430156055172727195874358118668645678625465827) (1894250803127163279593944696558406681691327176091774370848030450967681904900700032656222331215080233865) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G016082P00LogH2 = N3.frac (78349082618013168530450835322077620308679581436455732779052213453840464607072) (391745412837709426436700496282615487839953848517972093525985617970661153150985) := rfl
  have hInt19 : (4835412849905929094875009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (391745412837709426436700496282615487839953848517972093525985617970661153150985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1894250803127163279593944696558406681691327176091774370848030450967681904900700032656222331215080233865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (4360858822166401 : Int) * (78349082618013168530450835322077620308679581436455732779052213453840464607072 : Int) * (1894250803127163279593944696558406681691327176091774370848030450967681904900700032656222331215080233865 : Int) = (341669288143406947794909310108186951340300753975420005732612092228974347233261201940265387872 : Int) * 4835412849905929094875009 * 391745412837709426436700496282615487839953848517972093525985617970661153150985 := rfl
  have hBridge23 : ((q11EdgeS004G016082P00LogY ^ 2) * q11EdgeS004G016082P00LogH2) = N3.frac (341669288143406947794909310108186951340300753975420005732612092228974347233261201940265387872) (1894250803127163279593944696558406681691327176091774370848030450967681904900700032656222331215080233865) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1894250803127163279593944696558406681691327176091774370848030450967681904900700032656222331215080233865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1894250803127163279593944696558406681691327176091774370848030450967681904900700032656222331215080233865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1894250803127163279593944696558406681691327176091774370848030450967681904900700032656222331215080233865 + (341669288143406947794909310108186951340300753975420005732612092228974347233261201940265387872 : Int) * 3) * (1894250803127163279593944696558406681691327176091774370848030450967681904900700032656222331215080233865 : Int) = (631416934717390381341388513314378204005296010037558877591430156055172727195874358118668645678625465827 : Int) * 3 * 1894250803127163279593944696558406681691327176091774370848030450967681904900700032656222331215080233865 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G016082P00LogY ^ 2) * q11EdgeS004G016082P00LogH2)) = N3.frac (631416934717390381341388513314378204005296010037558877591430156055172727195874358118668645678625465827) (1894250803127163279593944696558406681691327176091774370848030450967681904900700032656222331215080233865) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1894250803127163279593944696558406681691327176091774370848030450967681904900700032656222331215080233865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1894250803127163279593944696558406681691327176091774370848030450967681904900700032656222331215080233865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (631416934717390381341388513314378204005296010037558877591430156055172727195874358118668645678625465827 : Int) * 1894250803127163279593944696558406681691327176091774370848030450967681904900700032656222331215080233865 = (631416934717390381341388513314378204005296010037558877591430156055172727195874358118668645678625465827 : Int) * 1894250803127163279593944696558406681691327176091774370848030450967681904900700032656222331215080233865 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G016082P00LogY ^ 2) * q11EdgeS004G016082P00LogH2)) = q11EdgeS004G016082P00LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G016082P00LogY ^ 2) 1 4 q11EdgeS004G016082P00LogH2 q11EdgeS004G016082P00LogH1 q11EdgeS004G016082P00LogH2_exact hBridge32
theorem q11EdgeS004G016082P00LogH0_exact : hsum (q11EdgeS004G016082P00LogY ^ 2) 0 6 = q11EdgeS004G016082P00LogH0 := by
  have hBridge1 : q11EdgeS004G016082P00LogY = N3.frac (-66036799) (2198957218753) := rfl
  have hInt2 : (2198957218753 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2198957218753 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4835412849905929094875009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-66036799 : Int) * (-66036799 : Int) * (4835412849905929094875009 : Int) = (4360858822166401 : Int) * 2198957218753 * 2198957218753 := rfl
  have hBridge6 : (q11EdgeS004G016082P00LogY * q11EdgeS004G016082P00LogY) = N3.frac (4360858822166401) (4835412849905929094875009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G016082P00LogY ^ 2) = (q11EdgeS004G016082P00LogY * q11EdgeS004G016082P00LogY) := pow_two q11EdgeS004G016082P00LogY
  have hBridge8 : (q11EdgeS004G016082P00LogY ^ 2) = N3.frac (4360858822166401) (4835412849905929094875009) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G016082P00LogH0 = N3.frac (9159484677139231728840387916644479537433235757741133372060278030667323347712697050781947590216915465719210553396905140597058412) (9159484674385711618612789586000032768571176717356096684441903586612057205292568775258282776633411290251479932601803708663979785) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G016082P00LogH1 = N3.frac (631416934717390381341388513314378204005296010037558877591430156055172727195874358118668645678625465827) (1894250803127163279593944696558406681691327176091774370848030450967681904900700032656222331215080233865) := rfl
  have hInt19 : (4835412849905929094875009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1894250803127163279593944696558406681691327176091774370848030450967681904900700032656222331215080233865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (9159484674385711618612789586000032768571176717356096684441903586612057205292568775258282776633411290251479932601803708663979785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (4360858822166401 : Int) * (631416934717390381341388513314378204005296010037558877591430156055172727195874358118668645678625465827 : Int) * (9159484674385711618612789586000032768571176717356096684441903586612057205292568775258282776633411290251479932601803708663979785 : Int) = (2753520110227598330644446768862059040385036687618374444055266142420128275523664813583504175467730620795101431933078627 : Int) * 4835412849905929094875009 * 1894250803127163279593944696558406681691327176091774370848030450967681904900700032656222331215080233865 := rfl
  have hBridge23 : ((q11EdgeS004G016082P00LogY ^ 2) * q11EdgeS004G016082P00LogH1) = N3.frac (2753520110227598330644446768862059040385036687618374444055266142420128275523664813583504175467730620795101431933078627) (9159484674385711618612789586000032768571176717356096684441903586612057205292568775258282776633411290251479932601803708663979785) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (9159484674385711618612789586000032768571176717356096684441903586612057205292568775258282776633411290251479932601803708663979785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (9159484674385711618612789586000032768571176717356096684441903586612057205292568775258282776633411290251479932601803708663979785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 9159484674385711618612789586000032768571176717356096684441903586612057205292568775258282776633411290251479932601803708663979785 + (2753520110227598330644446768862059040385036687618374444055266142420128275523664813583504175467730620795101431933078627 : Int) * 1) * (9159484674385711618612789586000032768571176717356096684441903586612057205292568775258282776633411290251479932601803708663979785 : Int) = (9159484677139231728840387916644479537433235757741133372060278030667323347712697050781947590216915465719210553396905140597058412 : Int) * 1 * 9159484674385711618612789586000032768571176717356096684441903586612057205292568775258282776633411290251479932601803708663979785 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G016082P00LogY ^ 2) * q11EdgeS004G016082P00LogH1)) = N3.frac (9159484677139231728840387916644479537433235757741133372060278030667323347712697050781947590216915465719210553396905140597058412) (9159484674385711618612789586000032768571176717356096684441903586612057205292568775258282776633411290251479932601803708663979785) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (9159484674385711618612789586000032768571176717356096684441903586612057205292568775258282776633411290251479932601803708663979785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (9159484674385711618612789586000032768571176717356096684441903586612057205292568775258282776633411290251479932601803708663979785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (9159484677139231728840387916644479537433235757741133372060278030667323347712697050781947590216915465719210553396905140597058412 : Int) * 9159484674385711618612789586000032768571176717356096684441903586612057205292568775258282776633411290251479932601803708663979785 = (9159484677139231728840387916644479537433235757741133372060278030667323347712697050781947590216915465719210553396905140597058412 : Int) * 9159484674385711618612789586000032768571176717356096684441903586612057205292568775258282776633411290251479932601803708663979785 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G016082P00LogY ^ 2) * q11EdgeS004G016082P00LogH1)) = q11EdgeS004G016082P00LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G016082P00LogY ^ 2) 0 5 q11EdgeS004G016082P00LogH1 q11EdgeS004G016082P00LogH0 q11EdgeS004G016082P00LogH1_exact hBridge32
theorem q11EdgeS004G016082P00LogP0_exact : (q11EdgeS004G016082P00LogY ^ 2) ^ (0 : Nat) = q11EdgeS004G016082P00LogP0 := by
  have hBridge1 : q11EdgeS004G016082P00LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G016082P00LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS004G016082P00LogP1_exact : (q11EdgeS004G016082P00LogY ^ 2) ^ (1 : Nat) = q11EdgeS004G016082P00LogP1 := by
  have hBridge1 : q11EdgeS004G016082P00LogP1 = N3.frac (4360858822166401) (4835412849905929094875009) := rfl
  have hBridge2 : q11EdgeS004G016082P00LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G016082P00LogY = N3.frac (-66036799) (2198957218753) := rfl
  have hInt4 : (2198957218753 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2198957218753 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4835412849905929094875009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-66036799 : Int) * (-66036799 : Int) * (4835412849905929094875009 : Int) = (4360858822166401 : Int) * 2198957218753 * 2198957218753 := rfl
  have hBridge8 : (q11EdgeS004G016082P00LogY * q11EdgeS004G016082P00LogY) = N3.frac (4360858822166401) (4835412849905929094875009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G016082P00LogY ^ 2) = (q11EdgeS004G016082P00LogY * q11EdgeS004G016082P00LogY) := pow_two q11EdgeS004G016082P00LogY
  have hBridge10 : (q11EdgeS004G016082P00LogY ^ 2) = N3.frac (4360858822166401) (4835412849905929094875009) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4835412849905929094875009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4835412849905929094875009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (4360858822166401 : Int) * (4835412849905929094875009 : Int) = (4360858822166401 : Int) * 1 * 4835412849905929094875009 := rfl
  have hBridge15 : (q11EdgeS004G016082P00LogP0 * (q11EdgeS004G016082P00LogY ^ 2)) = N3.frac (4360858822166401) (4835412849905929094875009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4835412849905929094875009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4835412849905929094875009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (4360858822166401 : Int) * 4835412849905929094875009 = (4360858822166401 : Int) * 4835412849905929094875009 := rfl
  have hBridge19 : (q11EdgeS004G016082P00LogP0 * (q11EdgeS004G016082P00LogY ^ 2)) = q11EdgeS004G016082P00LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G016082P00LogY ^ 2) 0 q11EdgeS004G016082P00LogP0 q11EdgeS004G016082P00LogP1 q11EdgeS004G016082P00LogP0_exact hBridge19
theorem q11EdgeS004G016082P00LogP2_exact : (q11EdgeS004G016082P00LogY ^ 2) ^ (2 : Nat) = q11EdgeS004G016082P00LogP2 := by
  have hBridge1 : q11EdgeS004G016082P00LogP2 = N3.frac (19017089666866530221706933292801) (23381217429035379173103824660122335057989332750081) := rfl
  have hBridge2 : q11EdgeS004G016082P00LogP1 = N3.frac (4360858822166401) (4835412849905929094875009) := rfl
  have hBridge3 : q11EdgeS004G016082P00LogY = N3.frac (-66036799) (2198957218753) := rfl
  have hInt4 : (2198957218753 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2198957218753 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4835412849905929094875009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-66036799 : Int) * (-66036799 : Int) * (4835412849905929094875009 : Int) = (4360858822166401 : Int) * 2198957218753 * 2198957218753 := rfl
  have hBridge8 : (q11EdgeS004G016082P00LogY * q11EdgeS004G016082P00LogY) = N3.frac (4360858822166401) (4835412849905929094875009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G016082P00LogY ^ 2) = (q11EdgeS004G016082P00LogY * q11EdgeS004G016082P00LogY) := pow_two q11EdgeS004G016082P00LogY
  have hBridge10 : (q11EdgeS004G016082P00LogY ^ 2) = N3.frac (4360858822166401) (4835412849905929094875009) := hBridge9.trans hBridge8
  have hInt11 : (4835412849905929094875009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4835412849905929094875009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (23381217429035379173103824660122335057989332750081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (4360858822166401 : Int) * (4360858822166401 : Int) * (23381217429035379173103824660122335057989332750081 : Int) = (19017089666866530221706933292801 : Int) * 4835412849905929094875009 * 4835412849905929094875009 := rfl
  have hBridge15 : (q11EdgeS004G016082P00LogP1 * (q11EdgeS004G016082P00LogY ^ 2)) = N3.frac (19017089666866530221706933292801) (23381217429035379173103824660122335057989332750081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (23381217429035379173103824660122335057989332750081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (23381217429035379173103824660122335057989332750081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (19017089666866530221706933292801 : Int) * 23381217429035379173103824660122335057989332750081 = (19017089666866530221706933292801 : Int) * 23381217429035379173103824660122335057989332750081 := rfl
  have hBridge19 : (q11EdgeS004G016082P00LogP1 * (q11EdgeS004G016082P00LogY ^ 2)) = q11EdgeS004G016082P00LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G016082P00LogY ^ 2) 1 q11EdgeS004G016082P00LogP1 q11EdgeS004G016082P00LogP2 q11EdgeS004G016082P00LogP1_exact hBridge19
theorem q11EdgeS004G016082P00LogP3_exact : (q11EdgeS004G016082P00LogY ^ 2) ^ (3 : Nat) = q11EdgeS004G016082P00LogP3 := by
  have hBridge1 : q11EdgeS004G016082P00LogP3 = N3.frac (82930843245684412151516553443899005347277379201) (113057839202802143271775035002197831988442669124955871147470596816929625729) := rfl
  have hBridge2 : q11EdgeS004G016082P00LogP2 = N3.frac (19017089666866530221706933292801) (23381217429035379173103824660122335057989332750081) := rfl
  have hBridge3 : q11EdgeS004G016082P00LogY = N3.frac (-66036799) (2198957218753) := rfl
  have hInt4 : (2198957218753 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2198957218753 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4835412849905929094875009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-66036799 : Int) * (-66036799 : Int) * (4835412849905929094875009 : Int) = (4360858822166401 : Int) * 2198957218753 * 2198957218753 := rfl
  have hBridge8 : (q11EdgeS004G016082P00LogY * q11EdgeS004G016082P00LogY) = N3.frac (4360858822166401) (4835412849905929094875009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G016082P00LogY ^ 2) = (q11EdgeS004G016082P00LogY * q11EdgeS004G016082P00LogY) := pow_two q11EdgeS004G016082P00LogY
  have hBridge10 : (q11EdgeS004G016082P00LogY ^ 2) = N3.frac (4360858822166401) (4835412849905929094875009) := hBridge9.trans hBridge8
  have hInt11 : (23381217429035379173103824660122335057989332750081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4835412849905929094875009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (113057839202802143271775035002197831988442669124955871147470596816929625729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (19017089666866530221706933292801 : Int) * (4360858822166401 : Int) * (113057839202802143271775035002197831988442669124955871147470596816929625729 : Int) = (82930843245684412151516553443899005347277379201 : Int) * 23381217429035379173103824660122335057989332750081 * 4835412849905929094875009 := rfl
  have hBridge15 : (q11EdgeS004G016082P00LogP2 * (q11EdgeS004G016082P00LogY ^ 2)) = N3.frac (82930843245684412151516553443899005347277379201) (113057839202802143271775035002197831988442669124955871147470596816929625729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (113057839202802143271775035002197831988442669124955871147470596816929625729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (113057839202802143271775035002197831988442669124955871147470596816929625729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (82930843245684412151516553443899005347277379201 : Int) * 113057839202802143271775035002197831988442669124955871147470596816929625729 = (82930843245684412151516553443899005347277379201 : Int) * 113057839202802143271775035002197831988442669124955871147470596816929625729 := rfl
  have hBridge19 : (q11EdgeS004G016082P00LogP2 * (q11EdgeS004G016082P00LogY ^ 2)) = q11EdgeS004G016082P00LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G016082P00LogY ^ 2) 2 q11EdgeS004G016082P00LogP2 q11EdgeS004G016082P00LogP3 q11EdgeS004G016082P00LogP2_exact hBridge19
theorem q11EdgeS004G016082P00LogP4_exact : (q11EdgeS004G016082P00LogY ^ 2) ^ (4 : Nat) = q11EdgeS004G016082P00LogP4 := by
  have hBridge1 : q11EdgeS004G016082P00LogP4 = N3.frac (361649699397641757405750094631285965555317971158512464398425601) (546681328463827786318598758025514193850310873330959414386155974305247303001645031069616834405506561) := rfl
  have hBridge2 : q11EdgeS004G016082P00LogP3 = N3.frac (82930843245684412151516553443899005347277379201) (113057839202802143271775035002197831988442669124955871147470596816929625729) := rfl
  have hBridge3 : q11EdgeS004G016082P00LogY = N3.frac (-66036799) (2198957218753) := rfl
  have hInt4 : (2198957218753 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2198957218753 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4835412849905929094875009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-66036799 : Int) * (-66036799 : Int) * (4835412849905929094875009 : Int) = (4360858822166401 : Int) * 2198957218753 * 2198957218753 := rfl
  have hBridge8 : (q11EdgeS004G016082P00LogY * q11EdgeS004G016082P00LogY) = N3.frac (4360858822166401) (4835412849905929094875009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G016082P00LogY ^ 2) = (q11EdgeS004G016082P00LogY * q11EdgeS004G016082P00LogY) := pow_two q11EdgeS004G016082P00LogY
  have hBridge10 : (q11EdgeS004G016082P00LogY ^ 2) = N3.frac (4360858822166401) (4835412849905929094875009) := hBridge9.trans hBridge8
  have hInt11 : (113057839202802143271775035002197831988442669124955871147470596816929625729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4835412849905929094875009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (546681328463827786318598758025514193850310873330959414386155974305247303001645031069616834405506561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (82930843245684412151516553443899005347277379201 : Int) * (4360858822166401 : Int) * (546681328463827786318598758025514193850310873330959414386155974305247303001645031069616834405506561 : Int) = (361649699397641757405750094631285965555317971158512464398425601 : Int) * 113057839202802143271775035002197831988442669124955871147470596816929625729 * 4835412849905929094875009 := rfl
  have hBridge15 : (q11EdgeS004G016082P00LogP3 * (q11EdgeS004G016082P00LogY ^ 2)) = N3.frac (361649699397641757405750094631285965555317971158512464398425601) (546681328463827786318598758025514193850310873330959414386155974305247303001645031069616834405506561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (546681328463827786318598758025514193850310873330959414386155974305247303001645031069616834405506561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (546681328463827786318598758025514193850310873330959414386155974305247303001645031069616834405506561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (361649699397641757405750094631285965555317971158512464398425601 : Int) * 546681328463827786318598758025514193850310873330959414386155974305247303001645031069616834405506561 = (361649699397641757405750094631285965555317971158512464398425601 : Int) * 546681328463827786318598758025514193850310873330959414386155974305247303001645031069616834405506561 := rfl
  have hBridge19 : (q11EdgeS004G016082P00LogP3 * (q11EdgeS004G016082P00LogY ^ 2)) = q11EdgeS004G016082P00LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G016082P00LogY ^ 2) 3 q11EdgeS004G016082P00LogP3 q11EdgeS004G016082P00LogP4 q11EdgeS004G016082P00LogP3_exact hBridge19
theorem q11EdgeS004G016082P00LogP5_exact : (q11EdgeS004G016082P00LogY ^ 2) ^ (5 : Nat) = q11EdgeS004G016082P00LogP5 := by
  have hBridge1 : q11EdgeS004G016082P00LogP5 = N3.frac (1577103282152033015407916119774252461593437119496111106487582837619864440432001) (2643429920457636830768481843001452458462100062729032232162165537261776971224406572946113355449757948124525233074113624434049) := rfl
  have hBridge2 : q11EdgeS004G016082P00LogP4 = N3.frac (361649699397641757405750094631285965555317971158512464398425601) (546681328463827786318598758025514193850310873330959414386155974305247303001645031069616834405506561) := rfl
  have hBridge3 : q11EdgeS004G016082P00LogY = N3.frac (-66036799) (2198957218753) := rfl
  have hInt4 : (2198957218753 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2198957218753 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4835412849905929094875009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-66036799 : Int) * (-66036799 : Int) * (4835412849905929094875009 : Int) = (4360858822166401 : Int) * 2198957218753 * 2198957218753 := rfl
  have hBridge8 : (q11EdgeS004G016082P00LogY * q11EdgeS004G016082P00LogY) = N3.frac (4360858822166401) (4835412849905929094875009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G016082P00LogY ^ 2) = (q11EdgeS004G016082P00LogY * q11EdgeS004G016082P00LogY) := pow_two q11EdgeS004G016082P00LogY
  have hBridge10 : (q11EdgeS004G016082P00LogY ^ 2) = N3.frac (4360858822166401) (4835412849905929094875009) := hBridge9.trans hBridge8
  have hInt11 : (546681328463827786318598758025514193850310873330959414386155974305247303001645031069616834405506561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4835412849905929094875009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2643429920457636830768481843001452458462100062729032232162165537261776971224406572946113355449757948124525233074113624434049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (361649699397641757405750094631285965555317971158512464398425601 : Int) * (4360858822166401 : Int) * (2643429920457636830768481843001452458462100062729032232162165537261776971224406572946113355449757948124525233074113624434049 : Int) = (1577103282152033015407916119774252461593437119496111106487582837619864440432001 : Int) * 546681328463827786318598758025514193850310873330959414386155974305247303001645031069616834405506561 * 4835412849905929094875009 := rfl
  have hBridge15 : (q11EdgeS004G016082P00LogP4 * (q11EdgeS004G016082P00LogY ^ 2)) = N3.frac (1577103282152033015407916119774252461593437119496111106487582837619864440432001) (2643429920457636830768481843001452458462100062729032232162165537261776971224406572946113355449757948124525233074113624434049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2643429920457636830768481843001452458462100062729032232162165537261776971224406572946113355449757948124525233074113624434049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2643429920457636830768481843001452458462100062729032232162165537261776971224406572946113355449757948124525233074113624434049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1577103282152033015407916119774252461593437119496111106487582837619864440432001 : Int) * 2643429920457636830768481843001452458462100062729032232162165537261776971224406572946113355449757948124525233074113624434049 = (1577103282152033015407916119774252461593437119496111106487582837619864440432001 : Int) * 2643429920457636830768481843001452458462100062729032232162165537261776971224406572946113355449757948124525233074113624434049 := rfl
  have hBridge19 : (q11EdgeS004G016082P00LogP4 * (q11EdgeS004G016082P00LogY ^ 2)) = q11EdgeS004G016082P00LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G016082P00LogY ^ 2) 4 q11EdgeS004G016082P00LogP4 q11EdgeS004G016082P00LogP5 q11EdgeS004G016082P00LogP4_exact hBridge19
theorem q11EdgeS004G016082P00LogP6_exact : (q11EdgeS004G016082P00LogY ^ 2) ^ (6 : Nat) = q11EdgeS004G016082P00LogP6 := by
  have hBridge1 : q11EdgeS004G016082P00LogP6 = N3.frac (6877524761440279883730253385350450145841511823718493843539829435121019599264768114715147398401) (12782075005206665166879259618621262368749932018185169318124005341908520693912367962188973226683077910212109645533776184883824177999142361724018781441) := rfl
  have hBridge2 : q11EdgeS004G016082P00LogP5 = N3.frac (1577103282152033015407916119774252461593437119496111106487582837619864440432001) (2643429920457636830768481843001452458462100062729032232162165537261776971224406572946113355449757948124525233074113624434049) := rfl
  have hBridge3 : q11EdgeS004G016082P00LogY = N3.frac (-66036799) (2198957218753) := rfl
  have hInt4 : (2198957218753 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2198957218753 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4835412849905929094875009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-66036799 : Int) * (-66036799 : Int) * (4835412849905929094875009 : Int) = (4360858822166401 : Int) * 2198957218753 * 2198957218753 := rfl
  have hBridge8 : (q11EdgeS004G016082P00LogY * q11EdgeS004G016082P00LogY) = N3.frac (4360858822166401) (4835412849905929094875009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G016082P00LogY ^ 2) = (q11EdgeS004G016082P00LogY * q11EdgeS004G016082P00LogY) := pow_two q11EdgeS004G016082P00LogY
  have hBridge10 : (q11EdgeS004G016082P00LogY ^ 2) = N3.frac (4360858822166401) (4835412849905929094875009) := hBridge9.trans hBridge8
  have hInt11 : (2643429920457636830768481843001452458462100062729032232162165537261776971224406572946113355449757948124525233074113624434049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4835412849905929094875009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (12782075005206665166879259618621262368749932018185169318124005341908520693912367962188973226683077910212109645533776184883824177999142361724018781441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1577103282152033015407916119774252461593437119496111106487582837619864440432001 : Int) * (4360858822166401 : Int) * (12782075005206665166879259618621262368749932018185169318124005341908520693912367962188973226683077910212109645533776184883824177999142361724018781441 : Int) = (6877524761440279883730253385350450145841511823718493843539829435121019599264768114715147398401 : Int) * 2643429920457636830768481843001452458462100062729032232162165537261776971224406572946113355449757948124525233074113624434049 * 4835412849905929094875009 := rfl
  have hBridge15 : (q11EdgeS004G016082P00LogP5 * (q11EdgeS004G016082P00LogY ^ 2)) = N3.frac (6877524761440279883730253385350450145841511823718493843539829435121019599264768114715147398401) (12782075005206665166879259618621262368749932018185169318124005341908520693912367962188973226683077910212109645533776184883824177999142361724018781441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (12782075005206665166879259618621262368749932018185169318124005341908520693912367962188973226683077910212109645533776184883824177999142361724018781441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (12782075005206665166879259618621262368749932018185169318124005341908520693912367962188973226683077910212109645533776184883824177999142361724018781441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (6877524761440279883730253385350450145841511823718493843539829435121019599264768114715147398401 : Int) * 12782075005206665166879259618621262368749932018185169318124005341908520693912367962188973226683077910212109645533776184883824177999142361724018781441 = (6877524761440279883730253385350450145841511823718493843539829435121019599264768114715147398401 : Int) * 12782075005206665166879259618621262368749932018185169318124005341908520693912367962188973226683077910212109645533776184883824177999142361724018781441 := rfl
  have hBridge19 : (q11EdgeS004G016082P00LogP5 * (q11EdgeS004G016082P00LogY ^ 2)) = q11EdgeS004G016082P00LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G016082P00LogY ^ 2) 5 q11EdgeS004G016082P00LogP5 q11EdgeS004G016082P00LogP6 q11EdgeS004G016082P00LogP5_exact hBridge19
def q11EdgeS004G016082P00LogPositive : QI := ⟨((1524180730789 : Rat) / 1099511627776), ((1524180730791 : Rat) / 1099511627776)⟩
theorem q11EdgeS004G016082P00LogPositive_exact : logPos q11EdgeS004G016082P00LogArgument q11EdgeS004G016082P00LogK = q11EdgeS004G016082P00LogPositive := by
  refine q11LogPos082_exact q11EdgeS004G016082P00LogArgument q11EdgeS004G016082P00LogK q11EdgeS004G016082P00LogDown q11EdgeS004G016082P00LogUp q11EdgeS004G016082P00LogY q11EdgeS004G016082P00LogH0 q11EdgeS004G016082P00LogP6 q11EdgeS004G016082P00LogPositive
    q11EdgeS004G016082P00LogDown_exact q11EdgeS004G016082P00LogUp_exact q11EdgeS004G016082P00LogY_exact q11EdgeS004G016082P00LogH0_exact q11EdgeS004G016082P00LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G016082P00LogDown = N3.frac (1099445590977) (1099511627776) := rfl
  have hBridge5 : q11EdgeS004G016082P00LogUp = N3.frac (549722795489) (549755813888) := rfl
  have hBridge6 : q11EdgeS004G016082P00LogY = N3.frac (-66036799) (2198957218753) := rfl
  have hBridge7 : q11EdgeS004G016082P00LogH0 = N3.frac (9159484677139231728840387916644479537433235757741133372060278030667323347712697050781947590216915465719210553396905140597058412) (9159484674385711618612789586000032768571176717356096684441903586612057205292568775258282776633411290251479932601803708663979785) := rfl
  have hBridge8 : q11EdgeS004G016082P00LogP6 = N3.frac (6877524761440279883730253385350450145841511823718493843539829435121019599264768114715147398401) (12782075005206665166879259618621262368749932018185169318124005341908520693912367962188973226683077910212109645533776184883824177999142361724018781441) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1099445590977 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099445590976 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS004G016082P00LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (2198957218753 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2198957218752 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-66036799 : Int) * 1 < (0 : Int) * 2198957218753 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 66036798 rfl
  have hBridge16 : q11EdgeS004G016082P00LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS004G016082P00LogY) = N3.frac (66036799) (2198957218753) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-66036799) (2198957218753))
  have hInt18 : (2198957218753 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (9159484674385711618612789586000032768571176717356096684441903586612057205292568775258282776633411290251479932601803708663979785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (20141314944797932239627497656065434362944137264117830748728532996825424758125880985700925013732608427466143534536254174234985677455814908105 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-66036799 : Int) * (9159484677139231728840387916644479537433235757741133372060278030667323347712697050781947590216915465719210553396905140597058412 : Int) * (20141314944797932239627497656065434362944137264117830748728532996825424758125880985700925013732608427466143534536254174234985677455814908105 : Int) = (-604863048567823340691855199933480249673091565653563918522936796195293867780910484890380265843688813009690897753350191991674686344503188 : Int) * 2198957218753 * 9159484674385711618612789586000032768571176717356096684441903586612057205292568775258282776633411290251479932601803708663979785 := rfl
  have hBridge22 : (q11EdgeS004G016082P00LogY * q11EdgeS004G016082P00LogH0) = N3.frac (-604863048567823340691855199933480249673091565653563918522936796195293867780910484890380265843688813009690897753350191991674686344503188) (20141314944797932239627497656065434362944137264117830748728532996825424758125880985700925013732608427466143534536254174234985677455814908105) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (20141314944797932239627497656065434362944137264117830748728532996825424758125880985700925013732608427466143534536254174234985677455814908105 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (20141314944797932239627497656065434362944137264117830748728532996825424758125880985700925013732608427466143534536254174234985677455814908105 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-604863048567823340691855199933480249673091565653563918522936796195293867780910484890380265843688813009690897753350191991674686344503188 : Int) * (20141314944797932239627497656065434362944137264117830748728532996825424758125880985700925013732608427466143534536254174234985677455814908105 : Int) = (-1209726097135646681383710399866960499346183131307127837045873592390587735561820969780760531687377626019381795506700383983349372689006376 : Int) * 1 * 20141314944797932239627497656065434362944137264117830748728532996825424758125880985700925013732608427466143534536254174234985677455814908105 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS004G016082P00LogY * q11EdgeS004G016082P00LogH0)) = N3.frac (-1209726097135646681383710399866960499346183131307127837045873592390587735561820969780760531687377626019381795506700383983349372689006376) (20141314944797932239627497656065434362944137264117830748728532996825424758125880985700925013732608427466143534536254174234985677455814908105) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2198957218753 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (12782075005206665166879259618621262368749932018185169318124005341908520693912367962188973226683077910212109645533776184883824177999142361724018781441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (28107236103341486429338941343523234586856251212066284142334352262207675498038086272443406832351801208809632082443637167633721134871650500155952221795437533563073 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (66036799 : Int) * (6877524761440279883730253385350450145841511823718493843539829435121019599264768114715147398401 : Int) * (28107236103341486429338941343523234586856251212066284142334352262207675498038086272443406832351801208809632082443637167633721134871650500155952221795437533563073 : Int) = (454169720288754713185638113027457220840456602159021610528577164901370311951708039773053131003579758399 : Int) * 2198957218753 * 12782075005206665166879259618621262368749932018185169318124005341908520693912367962188973226683077910212109645533776184883824177999142361724018781441 := rfl
  have hBridge32 : ((-q11EdgeS004G016082P00LogY) * q11EdgeS004G016082P00LogP6) = N3.frac (454169720288754713185638113027457220840456602159021610528577164901370311951708039773053131003579758399) (28107236103341486429338941343523234586856251212066284142334352262207675498038086272443406832351801208809632082443637167633721134871650500155952221795437533563073) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (2198957218753 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (2198957218753 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (4835412849905929094875009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-66036799 : Int) * (-66036799 : Int) * (4835412849905929094875009 : Int) = (4360858822166401 : Int) * 2198957218753 * 2198957218753 := rfl
  have hBridge37 : (q11EdgeS004G016082P00LogY * q11EdgeS004G016082P00LogY) = N3.frac (4360858822166401) (4835412849905929094875009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS004G016082P00LogY ^ 2) = (q11EdgeS004G016082P00LogY * q11EdgeS004G016082P00LogY) := pow_two q11EdgeS004G016082P00LogY
  have hBridge39 : (q11EdgeS004G016082P00LogY ^ 2) = N3.frac (4360858822166401) (4835412849905929094875009) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (4835412849905929094875009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (4835412849905929094875009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 4835412849905929094875009 - (4360858822166401 : Int) * 1) * (4835412849905929094875009 : Int) = (4835412845545070272708608 : Int) * 1 * 4835412849905929094875009 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS004G016082P00LogY ^ 2)) = N3.frac (4835412845545070272708608) (4835412849905929094875009) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (28107236103341486429338941343523234586856251212066284142334352262207675498038086272443406832351801208809632082443637167633721134871650500155952221795437533563073 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (4835412849905929094875009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (28107236077992732903493619334095496673481496092766475996638694642299404341690776555394283661156176556111814987725773123235602968973431272616641165829165207781376 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (4835412845545070272708608 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (454169720288754713185638113027457220840456602159021610528577164901370311951708039773053131003579758399 : Int) * 4835412849905929094875009 * (28107236077992732903493619334095496673481496092766475996638694642299404341690776555394283661156176556111814987725773123235602968973431272616641165829165207781376 : Int) = (454169720288754713185638113027457220840456602159021610528577164901370311951708039773053131003579758399 : Int) * 28107236103341486429338941343523234586856251212066284142334352262207675498038086272443406832351801208809632082443637167633721134871650500155952221795437533563073 * (4835412845545070272708608 : Int) := rfl
  have hBridge50 : (((-q11EdgeS004G016082P00LogY) * q11EdgeS004G016082P00LogP6) / ((1 : Rat) - (q11EdgeS004G016082P00LogY ^ 2))) = N3.frac (454169720288754713185638113027457220840456602159021610528577164901370311951708039773053131003579758399) (28107236077992732903493619334095496673481496092766475996638694642299404341690776555394283661156176556111814987725773123235602968973431272616641165829165207781376) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (28107236077992732903493619334095496673481496092766475996638694642299404341690776555394283661156176556111814987725773123235602968973431272616641165829165207781376 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (14053618038996366451746809667047748336740748046383237998319347321149702170845388277697141830578088278055907493862886561617801484486715636308320582914582603890688 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (454169720288754713185638113027457220840456602159021610528577164901370311951708039773053131003579758399 : Int) * (14053618038996366451746809667047748336740748046383237998319347321149702170845388277697141830578088278055907493862886561617801484486715636308320582914582603890688 : Int) = (454169720288754713185638113027457220840456602159021610528577164901370311951708039773053131003579758399 : Int) * 1 * 28107236077992732903493619334095496673481496092766475996638694642299404341690776555394283661156176556111814987725773123235602968973431272616641165829165207781376 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS004G016082P00LogY) * q11EdgeS004G016082P00LogP6) / ((1 : Rat) - (q11EdgeS004G016082P00LogY ^ 2)))) = N3.frac (454169720288754713185638113027457220840456602159021610528577164901370311951708039773053131003579758399) (14053618038996366451746809667047748336740748046383237998319347321149702170845388277697141830578088278055907493862886561617801484486715636308320582914582603890688) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge61 : (q11EdgeS004G016082P00LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS004G016082P00LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS004G016082P00LogK : Rat) = N3.frac (2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS004G016082P00LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((549722795489 : Int) * 1099511627776 - (1099445590977 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS004G016082P00LogUp - q11EdgeS004G016082P00LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1099445590977 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1099445590977 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (1099445590977 : Int) = (1 : Int) * 1099511627776 * (1099445590977 : Int) := rfl
  have hBridge77 : ((q11EdgeS004G016082P00LogUp - q11EdgeS004G016082P00LogDown) / q11EdgeS004G016082P00LogDown) = N3.frac (1) (1099445590977) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (20141314944797932239627497656065434362944137264117830748728532996825424758125880985700925013732608427466143534536254174234985677455814908105 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (14053618038996366451746809667047748336740748046383237998319347321149702170845388277697141830578088278055907493862886561617801484486715636308320582914582603890688 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (16231928835040803251767565165440149328935563993572639888058846155927906007326423460740198814317691961154573155411633978668560714582156559936110273266342907493744640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-1209726097135646681383710399866960499346183131307127837045873592390587735561820969780760531687377626019381795506700383983349372689006376 : Int) * 14053618038996366451746809667047748336740748046383237998319347321149702170845388277697141830578088278055907493862886561617801484486715636308320582914582603890688 - (454169720288754713185638113027457220840456602159021610528577164901370311951708039773053131003579758399 : Int) * 20141314944797932239627497656065434362944137264117830748728532996825424758125880985700925013732608427466143534536254174234985677455814908105) * (16231928835040803251767565165440149328935563993572639888058846155927906007326423460740198814317691961154573155411633978668560714582156559936110273266342907493744640 : Int) = (-974920851613468234035477098172266629545468199510935765586694701079909932307820285661296712024872217884975569055721678402173956019861828026809537818878904631613 : Int) * 20141314944797932239627497656065434362944137264117830748728532996825424758125880985700925013732608427466143534536254174234985677455814908105 * 14053618038996366451746809667047748336740748046383237998319347321149702170845388277697141830578088278055907493862886561617801484486715636308320582914582603890688 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS004G016082P00LogY * q11EdgeS004G016082P00LogH0)) - ((2 : Rat) * (((-q11EdgeS004G016082P00LogY) * q11EdgeS004G016082P00LogP6) / ((1 : Rat) - (q11EdgeS004G016082P00LogY ^ 2))))) = N3.frac (-974920851613468234035477098172266629545468199510935765586694701079909932307820285661296712024872217884975569055721678402173956019861828026809537818878904631613) (16231928835040803251767565165440149328935563993572639888058846155927906007326423460740198814317691961154573155411633978668560714582156559936110273266342907493744640) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS004G016082P00LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (16231928835040803251767565165440149328935563993572639888058846155927906007326423460740198814317691961154573155411633978668560714582156559936110273266342907493744640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (1547997363571243596245533482116713459867054366452468861394772163002768135769502969812412148887414165606934848347819707743507453401771217340098407103189745664000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-974920851613468234035477098172266629545468199510935765586694701079909932307820285661296712024872217884975569055721678402173956019861828026809537818878904631613 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 16231928835040803251767565165440149328935563993572639888058846155927906007326423460740198814317691961154573155411633978668560714582156559936110273266342907493744640) * (1547997363571243596245533482116713459867054366452468861394772163002768135769502969812412148887414165606934848347819707743507453401771217340098407103189745664000000000000000000000 : Int) = (2145887040449600913763455772394789860066013538501771409476689830983992620773748056253884530271869267999121855529544635913585919033148722446624506022500440312486450375504198157651 : Int) * 16231928835040803251767565165440149328935563993572639888058846155927906007326423460740198814317691961154573155411633978668560714582156559936110273266342907493744640 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS004G016082P00LogY * q11EdgeS004G016082P00LogH0)) - ((2 : Rat) * (((-q11EdgeS004G016082P00LogY) * q11EdgeS004G016082P00LogP6) / ((1 : Rat) - (q11EdgeS004G016082P00LogY ^ 2))))) + ((q11EdgeS004G016082P00LogK : Rat) * L2.lo)) = N3.frac (2145887040449600913763455772394789860066013538501771409476689830983992620773748056253884530271869267999121855529544635913585919033148722446624506022500440312486450375504198157651) (1547997363571243596245533482116713459867054366452468861394772163002768135769502969812412148887414165606934848347819707743507453401771217340098407103189745664000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (20141314944797932239627497656065434362944137264117830748728532996825424758125880985700925013732608427466143534536254174234985677455814908105 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (14053618038996366451746809667047748336740748046383237998319347321149702170845388277697141830578088278055907493862886561617801484486715636308320582914582603890688 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (16231928835040803251767565165440149328935563993572639888058846155927906007326423460740198814317691961154573155411633978668560714582156559936110273266342907493744640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-1209726097135646681383710399866960499346183131307127837045873592390587735561820969780760531687377626019381795506700383983349372689006376 : Int) * 14053618038996366451746809667047748336740748046383237998319347321149702170845388277697141830578088278055907493862886561617801484486715636308320582914582603890688 + (454169720288754713185638113027457220840456602159021610528577164901370311951708039773053131003579758399 : Int) * 20141314944797932239627497656065434362944137264117830748728532996825424758125880985700925013732608427466143534536254174234985677455814908105) * (16231928835040803251767565165440149328935563993572639888058846155927906007326423460740198814317691961154573155411633978668560714582156559936110273266342907493744640 : Int) = (-974920851613468234035477098172266629545468199510935764537562647212886544848996244567870531883417466897635648734708427480008535411416256151056805200609662729923 : Int) * 20141314944797932239627497656065434362944137264117830748728532996825424758125880985700925013732608427466143534536254174234985677455814908105 * 14053618038996366451746809667047748336740748046383237998319347321149702170845388277697141830578088278055907493862886561617801484486715636308320582914582603890688 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS004G016082P00LogY * q11EdgeS004G016082P00LogH0)) + ((2 : Rat) * (((-q11EdgeS004G016082P00LogY) * q11EdgeS004G016082P00LogP6) / ((1 : Rat) - (q11EdgeS004G016082P00LogY ^ 2))))) = N3.frac (-974920851613468234035477098172266629545468199510935764537562647212886544848996244567870531883417466897635648734708427480008535411416256151056805200609662729923) (16231928835040803251767565165440149328935563993572639888058846155927906007326423460740198814317691961154573155411633978668560714582156559936110273266342907493744640) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (16231928835040803251767565165440149328935563993572639888058846155927906007326423460740198814317691961154573155411633978668560714582156559936110273266342907493744640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1099445590977 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (16231928835040803251767565165440149328935563993572639888058846155927906007326423460740198814317691961154573155411633978668560714582156559936110273266342907493744640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-974920851613468234035477098172266629545468199510935764537562647212886544848996244567870531883417466897635648734708427480008535411416256151056805200609662729923 : Int) * 1099445590977 + (1 : Int) * 16231928835040803251767565165440149328935563993572639888058846155927906007326423460740198814317691961154573155411633978668560714582156559936110273266342907493744640) * (16231928835040803251767565165440149328935563993572639888058846155927906007326423460740198814317691961154573155411633978668560714582156559936110273266342907493744640 : Int) = (-974920836849728247032910391377747136405381308864806471853445765079170439731629433694804874748703172125598684938898357621865268478893708319397367915878725713603 : Int) * 16231928835040803251767565165440149328935563993572639888058846155927906007326423460740198814317691961154573155411633978668560714582156559936110273266342907493744640 * 1099445590977 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS004G016082P00LogY * q11EdgeS004G016082P00LogH0)) + ((2 : Rat) * (((-q11EdgeS004G016082P00LogY) * q11EdgeS004G016082P00LogP6) / ((1 : Rat) - (q11EdgeS004G016082P00LogY ^ 2))))) + ((q11EdgeS004G016082P00LogUp - q11EdgeS004G016082P00LogDown) / q11EdgeS004G016082P00LogDown)) = N3.frac (-974920836849728247032910391377747136405381308864806471853445765079170439731629433694804874748703172125598684938898357621865268478893708319397367915878725713603) (16231928835040803251767565165440149328935563993572639888058846155927906007326423460740198814317691961154573155411633978668560714582156559936110273266342907493744640) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS004G016082P00LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (16231928835040803251767565165440149328935563993572639888058846155927906007326423460740198814317691961154573155411633978668560714582156559936110273266342907493744640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (1547997363571243596245533482116713459867054366452468861394772163002768135769502969812412148887414165606934848347819707743507453401771217340098407103189745664000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-974920836849728247032910391377747136405381308864806471853445765079170439731629433694804874748703172125598684938898357621865268478893708319397367915878725713603 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 16231928835040803251767565165440149328935563993572639888058846155927906007326423460740198814317691961154573155411633978668560714582156559936110273266342907493744640) * (1547997363571243596245533482116713459867054366452468861394772163002768135769502969812412148887414165606934848347819707743507453401771217340098407103189745664000000000000000000000 : Int) = (2145887040451008893730522196228338990123985036726175403841581300646005295035670309210639434432552806051417518839858071205170835624637010951896850001293328314766707652662237805229 : Int) * 16231928835040803251767565165440149328935563993572639888058846155927906007326423460740198814317691961154573155411633978668560714582156559936110273266342907493744640 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS004G016082P00LogY * q11EdgeS004G016082P00LogH0)) + ((2 : Rat) * (((-q11EdgeS004G016082P00LogY) * q11EdgeS004G016082P00LogP6) / ((1 : Rat) - (q11EdgeS004G016082P00LogY ^ 2))))) + ((q11EdgeS004G016082P00LogUp - q11EdgeS004G016082P00LogDown) / q11EdgeS004G016082P00LogDown)) + ((q11EdgeS004G016082P00LogK : Rat) * L2.hi)) = N3.frac (2145887040451008893730522196228338990123985036726175403841581300646005295035670309210639434432552806051417518839858071205170835624637010951896850001293328314766707652662237805229) (1547997363571243596245533482116713459867054366452468861394772163002768135769502969812412148887414165606934848347819707743507453401771217340098407103189745664000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (1547997363571243596245533482116713459867054366452468861394772163002768135769502969812412148887414165606934848347819707743507453401771217340098407103189745664000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1524180730789 : Int) * 1547997363571243596245533482116713459867054366452468861394772163002768135769502969812412148887414165606934848347819707743507453401771217340098407103189745664000000000000000000000 ≤ (2145887040449600913763455772394789860066013538501771409476689830983992620773748056253884530271869267999121855529544635913585919033148722446624506022500440312486450375504198157651 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 700464190580579078958580891562257489018936099222483163762680459431790552236441268287330460695431030776397690080530213390273847565601001736799330572143101418867353040511278514176 rfl
  have hInt115 : (2145887040449600913763455772394789860066013538501771409476689830983992620773748056253884530271869267999121855529544635913585919033148722446624506022500440312486450375504198157651 : Int) * 1099511627776 < ((1524180730789 : Int)+1) * 1547997363571243596245533482116713459867054366452468861394772163002768135769502969812412148887414165606934848347819707743507453401771217340098407103189745664000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 847533172990664517286952590554455970848118267229985697632091703570977583533061701525081688191983134830537158267289494353233605836170215603299076531046644245132646959488721485823 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS004G016082P00LogY * q11EdgeS004G016082P00LogH0)) - ((2 : Rat) * (((-q11EdgeS004G016082P00LogY) * q11EdgeS004G016082P00LogP6) / ((1 : Rat) - (q11EdgeS004G016082P00LogY ^ 2))))) + ((q11EdgeS004G016082P00LogK : Rat) * L2.lo))) = N3.frac (1524180730789) 1099511627776 := root129_rdn_cert (1524180730789 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (1547997363571243596245533482116713459867054366452468861394772163002768135769502969812412148887414165606934848347819707743507453401771217340098407103189745664000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1524180730791 : Int)-1) * 1547997363571243596245533482116713459867054366452468861394772163002768135769502969812412148887414165606934848347819707743507453401771217340098407103189745664000000000000000000000 < (2145887040451008893730522196228338990123985036726175403841581300646005295035670309210639434432552806051417518839858071205170835624637010951896850001293328314766707652662237805229 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 700557172474538023453773478754515286479811304348165416024384326498018139705751906858950296494458245117828687945687342083244115036134670714261634428179834310973109154143434440703 rfl
  have hInt119 : (2145887040451008893730522196228338990123985036726175403841581300646005295035670309210639434432552806051417518839858071205170835624637010951896850001293328314766707652662237805229 : Int) * 1099511627776 ≤ (1524180730791 : Int) * 1547997363571243596245533482116713459867054366452468861394772163002768135769502969812412148887414165606934848347819707743507453401771217340098407103189745664000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 847440191096705572791760003362198173387243062104303445370387836504749996063751062953461852392955920489106160402132365660263338365636546625836772675009911353026890845856565559296 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS004G016082P00LogY * q11EdgeS004G016082P00LogH0)) + ((2 : Rat) * (((-q11EdgeS004G016082P00LogY) * q11EdgeS004G016082P00LogP6) / ((1 : Rat) - (q11EdgeS004G016082P00LogY ^ 2))))) + ((q11EdgeS004G016082P00LogUp - q11EdgeS004G016082P00LogDown) / q11EdgeS004G016082P00LogDown)) + ((q11EdgeS004G016082P00LogK : Rat) * L2.hi))) = N3.frac (1524180730791) 1099511627776 := root129_rup_cert (1524180730791 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS004G016082P00LogPositive.lo = N3.frac (1524180730789) (1099511627776) := rfl
  have hBridge122 : q11EdgeS004G016082P00LogPositive.hi = N3.frac (1524180730791) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1524180730789 : Int) * 1099511627776 = (1524180730789 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS004G016082P00LogY * q11EdgeS004G016082P00LogH0)) - ((2 : Rat) * (((-q11EdgeS004G016082P00LogY) * q11EdgeS004G016082P00LogP6) / ((1 : Rat) - (q11EdgeS004G016082P00LogY ^ 2))))) + ((q11EdgeS004G016082P00LogK : Rat) * L2.lo))) = q11EdgeS004G016082P00LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1524180730791 : Int) * 1099511627776 = (1524180730791 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS004G016082P00LogY * q11EdgeS004G016082P00LogH0)) + ((2 : Rat) * (((-q11EdgeS004G016082P00LogY) * q11EdgeS004G016082P00LogP6) / ((1 : Rat) - (q11EdgeS004G016082P00LogY ^ 2))))) + ((q11EdgeS004G016082P00LogUp - q11EdgeS004G016082P00LogDown) / q11EdgeS004G016082P00LogDown)) + ((q11EdgeS004G016082P00LogK : Rat) * L2.hi))) = q11EdgeS004G016082P00LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS004G016082P00LogValue : QI := ⟨((1524180730789 : Rat) / 1099511627776), ((1524180730791 : Rat) / 1099511627776)⟩
theorem q11EdgeS004G016082P00LogValue_exact : logI q11EdgeS004G016082P00LogArgument = q11EdgeS004G016082P00LogValue := by
  refine q11LogI082_exact q11EdgeS004G016082P00LogArgument q11EdgeS004G016082P00LogK q11EdgeS004G016082P00LogPositive q11EdgeS004G016082P00LogValue q11EdgeS004G016082P00LogK_exact q11EdgeS004G016082P00LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G016082P00LogArgument = N3.frac (464930104112494040466816907311549) (116239507386683963857283256250000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (116239507386683963857283256250000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 116239507386683963857283256249999 rfl
  have hInt7 : (0 : Int) * 116239507386683963857283256250000 < (464930104112494040466816907311549 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 464930104112494040466816907311548 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS004G016082P00LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G016082P00LogPositive.lo = N3.frac (1524180730789) (1099511627776) := rfl
  have hBridge10 : q11EdgeS004G016082P00LogPositive.hi = N3.frac (1524180730791) (1099511627776) := rfl
  have hBridge11 : q11EdgeS004G016082P00LogValue.lo = N3.frac (1524180730789) (1099511627776) := rfl
  have hBridge12 : q11EdgeS004G016082P00LogValue.hi = N3.frac (1524180730791) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1524180730789 : Int) * 1099511627776 = (1524180730789 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS004G016082P00LogPositive.lo = q11EdgeS004G016082P00LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1524180730791 : Int) * 1099511627776 = (1524180730791 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS004G016082P00LogPositive.hi = q11EdgeS004G016082P00LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS004G016082P00AtanMagnitude : Rat := ((6688968063944919 : Rat) / 2629944238281250)
def q11EdgeS004G016082P00AtanReduced : Rat := ((2629944238281250 : Rat) / 6688968063944919)
def q11EdgeS004G016082P00AtanRatio : Rat := ((-1429079587382419 : Rat) / 16007880366171088)
def q11EdgeS004G016082P00AtanDown : Rat := ((-24539314191 : Rat) / 274877906944)
def q11EdgeS004G016082P00AtanUp : Rat := ((-98157256763 : Rat) / 1099511627776)
def q11EdgeS004G016082P00AtanIndex : Nat := 2
theorem q11EdgeS004G016082P00AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS004G016082P00AtanArgument = q11EdgeS004G016082P00AtanMagnitude := by
  have hBridge1 : q11EdgeS004G016082P00AtanArgument = N3.frac (6688968063944919) (2629944238281250) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (2629944238281250 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2629944238281249 rfl
  have hInt5 : (0 : Int) * 2629944238281250 ≤ (6688968063944919 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6688968063944919 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS004G016082P00AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G016082P00AtanMagnitude = N3.frac (6688968063944919) (2629944238281250) := rfl
  have hInt8 : (2629944238281250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (2629944238281250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (6688968063944919 : Int) * 2629944238281250 = (6688968063944919 : Int) * 2629944238281250 := rfl
  have hBridge11 : q11EdgeS004G016082P00AtanArgument = q11EdgeS004G016082P00AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G016082P00AtanReduced_exact : q11AtanPArg082 q11EdgeS004G016082P00AtanMagnitude = q11EdgeS004G016082P00AtanReduced := by
  have hBridge1 : q11EdgeS004G016082P00AtanMagnitude = N3.frac (6688968063944919) (2629944238281250) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (2629944238281250 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2629944238281249 rfl
  have hInt5 : (1 : Int) * 2629944238281250 < (6688968063944919 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4059023825663668 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS004G016082P00AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (2629944238281250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (6688968063944919 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (6688968063944919 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 2629944238281250 * (6688968063944919 : Int) = (2629944238281250 : Int) * 1 * (6688968063944919 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS004G016082P00AtanMagnitude) = N3.frac (2629944238281250) (6688968063944919) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS004G016082P00AtanReduced = N3.frac (2629944238281250) (6688968063944919) := rfl
  have hInt14 : (6688968063944919 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (6688968063944919 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2629944238281250 : Int) * 6688968063944919 = (2629944238281250 : Int) * 6688968063944919 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS004G016082P00AtanMagnitude) = q11EdgeS004G016082P00AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS004G016082P00AtanIndex_exact : atIdx q11EdgeS004G016082P00AtanReduced = q11EdgeS004G016082P00AtanIndex := by
  have hBridge1 : q11EdgeS004G016082P00AtanReduced = N3.frac (2629944238281250) (6688968063944919) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (6688968063944919 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6688968063944918 rfl
  have hInt12 : (1 : Int) * 6688968063944919 ≤ (2629944238281250 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 14350585842305081 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS004G016082P00AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt23 : 0 < (6688968063944919 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6688968063944918 rfl
  have hInt24 : (3 : Int) * 6688968063944919 ≤ (2629944238281250 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 972649714415243 rfl
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS004G016082P00AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := rfl
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (6688968063944919 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6688968063944918 rfl
  have hInt35 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt36 : (2629944238281250 : Int) * 8 < (5 : Int) * 6688968063944919 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12405286413474594 rfl
  have hBridge37 : q11EdgeS004G016082P00AtanReduced < ((5 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge33] using N3.lt hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_pos hBridge37, q11EdgeS004G016082P00AtanIndex]
theorem q11EdgeS004G016082P00AtanRatio_exact : (q11EdgeS004G016082P00AtanReduced - (q11EdgeS004G016082P00AtanIndex : Rat) / 4) / (1 + q11EdgeS004G016082P00AtanReduced * ((q11EdgeS004G016082P00AtanIndex : Rat) / 4)) = q11EdgeS004G016082P00AtanRatio := by
  have hBridge1 : q11EdgeS004G016082P00AtanReduced = N3.frac (2629944238281250) (6688968063944919) := rfl
  have hBridge2 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge3 : (q11EdgeS004G016082P00AtanIndex : Rat) = (2 : Rat) := by simp only [q11EdgeS004G016082P00AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS004G016082P00AtanIndex : Rat) = N3.frac (2) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2 : Int) * 1 * (2 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS004G016082P00AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (2) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (6688968063944919 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (13377936127889838 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((2629944238281250 : Int) * 2 - (1 : Int) * 6688968063944919) * (13377936127889838 : Int) = (-1429079587382419 : Int) * 6688968063944919 * 2 := rfl
  have hBridge16 : (q11EdgeS004G016082P00AtanReduced - ((q11EdgeS004G016082P00AtanIndex : Rat) / (4 : Rat))) = N3.frac (-1429079587382419) (13377936127889838) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (6688968063944919 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (6688968063944919 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2629944238281250 : Int) * (1 : Int) * (6688968063944919 : Int) = (1314972119140625 : Int) * 6688968063944919 * 2 := rfl
  have hBridge22 : (q11EdgeS004G016082P00AtanReduced * ((q11EdgeS004G016082P00AtanIndex : Rat) / (4 : Rat))) = N3.frac (1314972119140625) (6688968063944919) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (6688968063944919 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (6688968063944919 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 6688968063944919 + (1314972119140625 : Int) * 1) * (6688968063944919 : Int) = (8003940183085544 : Int) * 1 * 6688968063944919 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS004G016082P00AtanReduced * ((q11EdgeS004G016082P00AtanIndex : Rat) / (4 : Rat)))) = N3.frac (8003940183085544) (6688968063944919) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (13377936127889838 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (6688968063944919 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (16007880366171088 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8003940183085544 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-1429079587382419 : Int) * 6688968063944919 * (16007880366171088 : Int) = (-1429079587382419 : Int) * 13377936127889838 * (8003940183085544 : Int) := rfl
  have hBridge33 : ((q11EdgeS004G016082P00AtanReduced - ((q11EdgeS004G016082P00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G016082P00AtanReduced * ((q11EdgeS004G016082P00AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-1429079587382419) (16007880366171088) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS004G016082P00AtanRatio = N3.frac (-1429079587382419) (16007880366171088) := rfl
  have hInt35 : (16007880366171088 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (16007880366171088 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-1429079587382419 : Int) * 16007880366171088 = (-1429079587382419 : Int) * 16007880366171088 := rfl
  have hBridge38 : ((q11EdgeS004G016082P00AtanReduced - ((q11EdgeS004G016082P00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G016082P00AtanReduced * ((q11EdgeS004G016082P00AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS004G016082P00AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS004G016082P00AtanDown_exact : rdn q11EdgeS004G016082P00AtanRatio = q11EdgeS004G016082P00AtanDown := by
  have hBridge1 : q11EdgeS004G016082P00AtanRatio = N3.frac (-1429079587382419) (16007880366171088) := rfl
  have hInt2 : 0 < (16007880366171088 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-98157256764 : Int) * 16007880366171088 ≤ (-1429079587382419 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5351878674769088 rfl
  have hInt4 : (-1429079587382419 : Int) * 1099511627776 < ((-98157256764 : Int)+1) * 16007880366171088 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10656001691401999 rfl
  have hBridge5 : (rdn q11EdgeS004G016082P00AtanRatio) = N3.frac (-98157256764) 1099511627776 := root129_rdn_cert (-98157256764 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G016082P00AtanDown = N3.frac (-24539314191) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-98157256764 : Int) * 274877906944 = (-24539314191 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS004G016082P00AtanRatio) = q11EdgeS004G016082P00AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS004G016082P00AtanUp_exact : rup q11EdgeS004G016082P00AtanRatio = q11EdgeS004G016082P00AtanUp := by
  have hBridge1 : q11EdgeS004G016082P00AtanRatio = N3.frac (-1429079587382419) (16007880366171088) := rfl
  have hInt2 : 0 < (16007880366171088 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-98157256763 : Int)-1) * 16007880366171088 < (-1429079587382419 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5351878674769087 rfl
  have hInt4 : (-1429079587382419 : Int) * 1099511627776 ≤ (-98157256763 : Int) * 16007880366171088 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10656001691402000 rfl
  have hBridge5 : (rup q11EdgeS004G016082P00AtanRatio) = N3.frac (-98157256763) 1099511627776 := root129_rup_cert (-98157256763 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G016082P00AtanUp = N3.frac (-98157256763) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-98157256763 : Int) * 1099511627776 = (-98157256763 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS004G016082P00AtanRatio) = q11EdgeS004G016082P00AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS004G016082P00AtanH0 : Rat := ((135086287453250099613335858008780347401885573335748212102692512797528773502440577538432389298056466711399949496390171 : Rat) / (55 * 2 ^ 380))
def q11EdgeS004G016082P00AtanH1 : Rat := ((1784068242099388199146788418052312674715362606568148392607709502679369277301553874488699444367 : Rat) / (165 * 2 ^ 304))
def q11EdgeS004G016082P00AtanH2 : Rat := ((4718105449753553619150567610058020382312595874985897479273695175542491 : Rat) / (55 * 2 ^ 228))
def q11EdgeS004G016082P00AtanH3 : Rat := ((62412165199440768690461987765524011370101950535 : Rat) / (77 * 2 ^ 152))
def q11EdgeS004G016082P00AtanH4 : Rat := ((825716899516376031750167 : Rat) / (99 * 2 ^ 76))
def q11EdgeS004G016082P00AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G016082P00AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G016082P00AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G016082P00AtanP1 : Rat := ((602177940964613984481 : Rat) / (1 * 2 ^ 76))
def q11EdgeS004G016082P00AtanP2 : Rat := ((362618272584382125070401237336310908839361 : Rat) / (1 * 2 ^ 152))
def q11EdgeS004G016082P00AtanP3 : Rat := ((218360724741008361010954779028264610468785606693302377375956641 : Rat) / (1 * 2 ^ 228))
def q11EdgeS004G016082P00AtanP4 : Rat := ((131492011612081257102936018160907963595558974163321706755125524783470984804102888321 : Rat) / (1 * 2 ^ 304))
def q11EdgeS004G016082P00AtanP5 : Rat := ((79181588805858203763408000899140641289370704766818126195184257754828589509796042258328529080000370146401 : Rat) / (1 * 2 ^ 380))
def q11EdgeS004G016082P00AtanP6 : Rat := ((47681406109418420949904306047885240316907079495772140425071626960622672270966319491490740389075254036972286849814709912002881 : Rat) / (1 * 2 ^ 456))
theorem q11EdgeS004G016082P00AtanH6_exact : hsum (-q11EdgeS004G016082P00AtanDown ^ 2) 6 0 = q11EdgeS004G016082P00AtanH6 := by
  have hBridge1 : q11EdgeS004G016082P00AtanDown = N3.frac (-24539314191) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-24539314191 : Int) * (-24539314191 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (602177940964613984481 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS004G016082P00AtanDown * q11EdgeS004G016082P00AtanDown) = N3.frac (602177940964613984481) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G016082P00AtanDown ^ 2) = (q11EdgeS004G016082P00AtanDown * q11EdgeS004G016082P00AtanDown) := pow_two q11EdgeS004G016082P00AtanDown
  have hBridge8 : (q11EdgeS004G016082P00AtanDown ^ 2) = N3.frac (602177940964613984481) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G016082P00AtanDown ^ 2)) = N3.frac (-602177940964613984481) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (602177940964613984481) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G016082P00AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS004G016082P00AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS004G016082P00AtanH5_exact : hsum (-q11EdgeS004G016082P00AtanDown ^ 2) 5 1 = q11EdgeS004G016082P00AtanH5 := by
  have hBridge1 : q11EdgeS004G016082P00AtanDown = N3.frac (-24539314191) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-24539314191 : Int) * (-24539314191 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (602177940964613984481 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS004G016082P00AtanDown * q11EdgeS004G016082P00AtanDown) = N3.frac (602177940964613984481) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G016082P00AtanDown ^ 2) = (q11EdgeS004G016082P00AtanDown * q11EdgeS004G016082P00AtanDown) := pow_two q11EdgeS004G016082P00AtanDown
  have hBridge8 : (q11EdgeS004G016082P00AtanDown ^ 2) = N3.frac (602177940964613984481) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G016082P00AtanDown ^ 2)) = N3.frac (-602177940964613984481) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (602177940964613984481) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G016082P00AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G016082P00AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-602177940964613984481 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS004G016082P00AtanDown ^ 2)) * q11EdgeS004G016082P00AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G016082P00AtanDown ^ 2)) * q11EdgeS004G016082P00AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G016082P00AtanDown ^ 2)) * q11EdgeS004G016082P00AtanH6)) = q11EdgeS004G016082P00AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G016082P00AtanDown ^ 2) 5 0 q11EdgeS004G016082P00AtanH6 q11EdgeS004G016082P00AtanH5 q11EdgeS004G016082P00AtanH6_exact hBridge33
private theorem root158SharedFracBridge_d1143deafd8791a7 : q11EdgeS004G016082P00AtanH4 = N3.frac (825716899516376031750167) (((99 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS004G016082P00AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G016082P00AtanH4_exact : hsum (-q11EdgeS004G016082P00AtanDown ^ 2) 4 2 = q11EdgeS004G016082P00AtanH4 := by
  have hBridge1 : q11EdgeS004G016082P00AtanDown = N3.frac (-24539314191) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-24539314191 : Int) * (-24539314191 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (602177940964613984481 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS004G016082P00AtanDown * q11EdgeS004G016082P00AtanDown) = N3.frac (602177940964613984481) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G016082P00AtanDown ^ 2) = (q11EdgeS004G016082P00AtanDown * q11EdgeS004G016082P00AtanDown) := pow_two q11EdgeS004G016082P00AtanDown
  have hBridge8 : (q11EdgeS004G016082P00AtanDown ^ 2) = N3.frac (602177940964613984481) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G016082P00AtanDown ^ 2)) = N3.frac (-602177940964613984481) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (602177940964613984481) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G016082P00AtanH4 = N3.frac (825716899516376031750167) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_d1143deafd8791a7
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G016082P00AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-602177940964613984481 : Int) * (1 : Int) * (((11 * 2 ^ 76 : Nat) : Int) : Int) = (-602177940964613984481 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS004G016082P00AtanDown ^ 2)) * q11EdgeS004G016082P00AtanH5) = N3.frac (-602177940964613984481) (((11 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 76 : Nat) : Int) + (-602177940964613984481 : Int) * 9) * (((99 * 2 ^ 76 : Nat) : Int) : Int) = (825716899516376031750167 : Int) * 9 * ((11 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G016082P00AtanDown ^ 2)) * q11EdgeS004G016082P00AtanH5)) = N3.frac (825716899516376031750167) (((99 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (825716899516376031750167 : Int) * ((99 * 2 ^ 76 : Nat) : Int) = (825716899516376031750167 : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G016082P00AtanDown ^ 2)) * q11EdgeS004G016082P00AtanH5)) = q11EdgeS004G016082P00AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G016082P00AtanDown ^ 2) 4 1 q11EdgeS004G016082P00AtanH5 q11EdgeS004G016082P00AtanH4 q11EdgeS004G016082P00AtanH5_exact hBridge33
private theorem root158SharedFracBridge_76e9d0e962e866f5 : q11EdgeS004G016082P00AtanH3 = N3.frac (62412165199440768690461987765524011370101950535) (((77 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS004G016082P00AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G016082P00AtanH3_exact : hsum (-q11EdgeS004G016082P00AtanDown ^ 2) 3 3 = q11EdgeS004G016082P00AtanH3 := by
  have hBridge1 : q11EdgeS004G016082P00AtanDown = N3.frac (-24539314191) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-24539314191 : Int) * (-24539314191 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (602177940964613984481 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS004G016082P00AtanDown * q11EdgeS004G016082P00AtanDown) = N3.frac (602177940964613984481) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G016082P00AtanDown ^ 2) = (q11EdgeS004G016082P00AtanDown * q11EdgeS004G016082P00AtanDown) := pow_two q11EdgeS004G016082P00AtanDown
  have hBridge8 : (q11EdgeS004G016082P00AtanDown ^ 2) = N3.frac (602177940964613984481) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G016082P00AtanDown ^ 2)) = N3.frac (-602177940964613984481) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (602177940964613984481) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G016082P00AtanH3 = N3.frac (62412165199440768690461987765524011370101950535) (((77 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_76e9d0e962e866f5
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G016082P00AtanH4 = N3.frac (825716899516376031750167) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_d1143deafd8791a7
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-602177940964613984481 : Int) * (825716899516376031750167 : Int) * (((11 * 2 ^ 152 : Nat) : Int) : Int) = (-55247611374495153728942127179110661534128703 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G016082P00AtanDown ^ 2)) * q11EdgeS004G016082P00AtanH4) = N3.frac (-55247611374495153728942127179110661534128703) (((11 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 152 : Nat) : Int) + (-55247611374495153728942127179110661534128703 : Int) * 7) * (((77 * 2 ^ 152 : Nat) : Int) : Int) = (62412165199440768690461987765524011370101950535 : Int) * 7 * ((11 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G016082P00AtanDown ^ 2)) * q11EdgeS004G016082P00AtanH4)) = N3.frac (62412165199440768690461987765524011370101950535) (((77 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (62412165199440768690461987765524011370101950535 : Int) * ((77 * 2 ^ 152 : Nat) : Int) = (62412165199440768690461987765524011370101950535 : Int) * ((77 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G016082P00AtanDown ^ 2)) * q11EdgeS004G016082P00AtanH4)) = q11EdgeS004G016082P00AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G016082P00AtanDown ^ 2) 3 2 q11EdgeS004G016082P00AtanH4 q11EdgeS004G016082P00AtanH3 q11EdgeS004G016082P00AtanH4_exact hBridge33
private theorem root158SharedFracBridge_7d4bc11c107e0e62 : q11EdgeS004G016082P00AtanH2 = N3.frac (4718105449753553619150567610058020382312595874985897479273695175542491) (((55 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS004G016082P00AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G016082P00AtanH2_exact : hsum (-q11EdgeS004G016082P00AtanDown ^ 2) 2 4 = q11EdgeS004G016082P00AtanH2 := by
  have hBridge1 : q11EdgeS004G016082P00AtanDown = N3.frac (-24539314191) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-24539314191 : Int) * (-24539314191 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (602177940964613984481 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS004G016082P00AtanDown * q11EdgeS004G016082P00AtanDown) = N3.frac (602177940964613984481) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G016082P00AtanDown ^ 2) = (q11EdgeS004G016082P00AtanDown * q11EdgeS004G016082P00AtanDown) := pow_two q11EdgeS004G016082P00AtanDown
  have hBridge8 : (q11EdgeS004G016082P00AtanDown ^ 2) = N3.frac (602177940964613984481) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G016082P00AtanDown ^ 2)) = N3.frac (-602177940964613984481) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (602177940964613984481) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G016082P00AtanH2 = N3.frac (4718105449753553619150567610058020382312595874985897479273695175542491) (((55 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_7d4bc11c107e0e62
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G016082P00AtanH3 = N3.frac (62412165199440768690461987765524011370101950535) (((77 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_76e9d0e962e866f5
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((11 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-602177940964613984481 : Int) * (62412165199440768690461987765524011370101950535 : Int) * (((11 * 2 ^ 228 : Nat) : Int) : Int) = (-5369032732991796942165409051486923249508308676248655480108045663905 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((77 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G016082P00AtanDown ^ 2)) * q11EdgeS004G016082P00AtanH3) = N3.frac (-5369032732991796942165409051486923249508308676248655480108045663905) (((11 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((55 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 228 : Nat) : Int) + (-5369032732991796942165409051486923249508308676248655480108045663905 : Int) * 5) * (((55 * 2 ^ 228 : Nat) : Int) : Int) = (4718105449753553619150567610058020382312595874985897479273695175542491 : Int) * 5 * ((11 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G016082P00AtanDown ^ 2)) * q11EdgeS004G016082P00AtanH3)) = N3.frac (4718105449753553619150567610058020382312595874985897479273695175542491) (((55 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((55 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt31 : (((55 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt32 : (4718105449753553619150567610058020382312595874985897479273695175542491 : Int) * ((55 * 2 ^ 228 : Nat) : Int) = (4718105449753553619150567610058020382312595874985897479273695175542491 : Int) * ((55 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G016082P00AtanDown ^ 2)) * q11EdgeS004G016082P00AtanH3)) = q11EdgeS004G016082P00AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G016082P00AtanDown ^ 2) 2 3 q11EdgeS004G016082P00AtanH3 q11EdgeS004G016082P00AtanH2 q11EdgeS004G016082P00AtanH3_exact hBridge33
private theorem root158SharedFracBridge_aba25bc141e13be2 : q11EdgeS004G016082P00AtanH1 = N3.frac (1784068242099388199146788418052312674715362606568148392607709502679369277301553874488699444367) (((165 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS004G016082P00AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G016082P00AtanH1_exact : hsum (-q11EdgeS004G016082P00AtanDown ^ 2) 1 5 = q11EdgeS004G016082P00AtanH1 := by
  have hBridge1 : q11EdgeS004G016082P00AtanDown = N3.frac (-24539314191) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-24539314191 : Int) * (-24539314191 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (602177940964613984481 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS004G016082P00AtanDown * q11EdgeS004G016082P00AtanDown) = N3.frac (602177940964613984481) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G016082P00AtanDown ^ 2) = (q11EdgeS004G016082P00AtanDown * q11EdgeS004G016082P00AtanDown) := pow_two q11EdgeS004G016082P00AtanDown
  have hBridge8 : (q11EdgeS004G016082P00AtanDown ^ 2) = N3.frac (602177940964613984481) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G016082P00AtanDown ^ 2)) = N3.frac (-602177940964613984481) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (602177940964613984481) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G016082P00AtanH1 = N3.frac (1784068242099388199146788418052312674715362606568148392607709502679369277301553874488699444367) (((165 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_aba25bc141e13be2
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G016082P00AtanH2 = N3.frac (4718105449753553619150567610058020382312595874985897479273695175542491) (((55 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_7d4bc11c107e0e62
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((55 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt22 : (((55 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt23 : (-602177940964613984481 : Int) * (4718105449753553619150567610058020382312595874985897479273695175542491 : Int) * (((55 * 2 ^ 304 : Nat) : Int) : Int) = (-2841139024986518923147929249313369003309859952625169317364697584162088830060808984230082171 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((55 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G016082P00AtanDown ^ 2)) * q11EdgeS004G016082P00AtanH2) = N3.frac (-2841139024986518923147929249313369003309859952625169317364697584162088830060808984230082171) (((55 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((55 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt27 : (((165 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 165 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 164)
  have hInt28 : ((1 : Int) * ((55 * 2 ^ 304 : Nat) : Int) + (-2841139024986518923147929249313369003309859952625169317364697584162088830060808984230082171 : Int) * 3) * (((165 * 2 ^ 304 : Nat) : Int) : Int) = (1784068242099388199146788418052312674715362606568148392607709502679369277301553874488699444367 : Int) * 3 * ((55 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G016082P00AtanDown ^ 2)) * q11EdgeS004G016082P00AtanH2)) = N3.frac (1784068242099388199146788418052312674715362606568148392607709502679369277301553874488699444367) (((165 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((165 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 165 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 164)
  have hInt31 : (((165 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 165 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 164)
  have hInt32 : (1784068242099388199146788418052312674715362606568148392607709502679369277301553874488699444367 : Int) * ((165 * 2 ^ 304 : Nat) : Int) = (1784068242099388199146788418052312674715362606568148392607709502679369277301553874488699444367 : Int) * ((165 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G016082P00AtanDown ^ 2)) * q11EdgeS004G016082P00AtanH2)) = q11EdgeS004G016082P00AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G016082P00AtanDown ^ 2) 1 4 q11EdgeS004G016082P00AtanH2 q11EdgeS004G016082P00AtanH1 q11EdgeS004G016082P00AtanH2_exact hBridge33
private theorem root158SharedFracBridge_8fbdf25caa40a173 : q11EdgeS004G016082P00AtanH0 = N3.frac (135086287453250099613335858008780347401885573335748212102692512797528773502440577538432389298056466711399949496390171) (((55 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS004G016082P00AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G016082P00AtanH0_exact : hsum (-q11EdgeS004G016082P00AtanDown ^ 2) 0 6 = q11EdgeS004G016082P00AtanH0 := by
  have hBridge1 : q11EdgeS004G016082P00AtanDown = N3.frac (-24539314191) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-24539314191 : Int) * (-24539314191 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (602177940964613984481 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS004G016082P00AtanDown * q11EdgeS004G016082P00AtanDown) = N3.frac (602177940964613984481) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G016082P00AtanDown ^ 2) = (q11EdgeS004G016082P00AtanDown * q11EdgeS004G016082P00AtanDown) := pow_two q11EdgeS004G016082P00AtanDown
  have hBridge8 : (q11EdgeS004G016082P00AtanDown ^ 2) = N3.frac (602177940964613984481) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G016082P00AtanDown ^ 2)) = N3.frac (-602177940964613984481) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (602177940964613984481) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G016082P00AtanH0 = N3.frac (135086287453250099613335858008780347401885573335748212102692512797528773502440577538432389298056466711399949496390171) (((55 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_8fbdf25caa40a173
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G016082P00AtanH1 = N3.frac (1784068242099388199146788418052312674715362606568148392607709502679369277301553874488699444367) (((165 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_aba25bc141e13be2
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((165 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 165 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 164)
  have hInt22 : (((55 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt23 : (-602177940964613984481 : Int) * (1784068242099388199146788418052312674715362606568148392607709502679369277301553874488699444367 : Int) * (((55 * 2 ^ 380 : Nat) : Int) : Int) = (-358108846855922678873342335463325053076030406476760818379745779565895087081083938304150953110430803872834220289509 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((165 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G016082P00AtanDown ^ 2)) * q11EdgeS004G016082P00AtanH1) = N3.frac (-358108846855922678873342335463325053076030406476760818379745779565895087081083938304150953110430803872834220289509) (((55 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((55 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt27 : (((55 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt28 : ((1 : Int) * ((55 * 2 ^ 380 : Nat) : Int) + (-358108846855922678873342335463325053076030406476760818379745779565895087081083938304150953110430803872834220289509 : Int) * 1) * (((55 * 2 ^ 380 : Nat) : Int) : Int) = (135086287453250099613335858008780347401885573335748212102692512797528773502440577538432389298056466711399949496390171 : Int) * 1 * ((55 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G016082P00AtanDown ^ 2)) * q11EdgeS004G016082P00AtanH1)) = N3.frac (135086287453250099613335858008780347401885573335748212102692512797528773502440577538432389298056466711399949496390171) (((55 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((55 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt31 : (((55 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt32 : (135086287453250099613335858008780347401885573335748212102692512797528773502440577538432389298056466711399949496390171 : Int) * ((55 * 2 ^ 380 : Nat) : Int) = (135086287453250099613335858008780347401885573335748212102692512797528773502440577538432389298056466711399949496390171 : Int) * ((55 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G016082P00AtanDown ^ 2)) * q11EdgeS004G016082P00AtanH1)) = q11EdgeS004G016082P00AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G016082P00AtanDown ^ 2) 0 5 q11EdgeS004G016082P00AtanH1 q11EdgeS004G016082P00AtanH0 q11EdgeS004G016082P00AtanH1_exact hBridge33
theorem q11EdgeS004G016082P00AtanP0_exact : (q11EdgeS004G016082P00AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS004G016082P00AtanP0 := by
  have hBridge1 : q11EdgeS004G016082P00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G016082P00AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_55d713929acb4c71 : q11EdgeS004G016082P00AtanP1 = N3.frac (602177940964613984481) (((1 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS004G016082P00AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G016082P00AtanP1_exact : (q11EdgeS004G016082P00AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS004G016082P00AtanP1 := by
  have hBridge1 : q11EdgeS004G016082P00AtanP1 = N3.frac (602177940964613984481) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_55d713929acb4c71
  have hBridge2 : q11EdgeS004G016082P00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G016082P00AtanDown = N3.frac (-24539314191) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-24539314191 : Int) * (-24539314191 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (602177940964613984481 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS004G016082P00AtanDown * q11EdgeS004G016082P00AtanDown) = N3.frac (602177940964613984481) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G016082P00AtanDown ^ 2) = (q11EdgeS004G016082P00AtanDown * q11EdgeS004G016082P00AtanDown) := pow_two q11EdgeS004G016082P00AtanDown
  have hBridge10 : (q11EdgeS004G016082P00AtanDown ^ 2) = N3.frac (602177940964613984481) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (602177940964613984481 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (602177940964613984481 : Int) * 1 * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G016082P00AtanP0 * (q11EdgeS004G016082P00AtanDown ^ 2)) = N3.frac (602177940964613984481) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (602177940964613984481 : Int) * ((1 * 2 ^ 76 : Nat) : Int) = (602177940964613984481 : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G016082P00AtanP0 * (q11EdgeS004G016082P00AtanDown ^ 2)) = q11EdgeS004G016082P00AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G016082P00AtanDown ^ 2) 0 q11EdgeS004G016082P00AtanP0 q11EdgeS004G016082P00AtanP1 q11EdgeS004G016082P00AtanP0_exact hBridge19
private theorem root158SharedFracBridge_795c1c573e0b4cca : q11EdgeS004G016082P00AtanP2 = N3.frac (362618272584382125070401237336310908839361) (((1 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS004G016082P00AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G016082P00AtanP2_exact : (q11EdgeS004G016082P00AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS004G016082P00AtanP2 := by
  have hBridge1 : q11EdgeS004G016082P00AtanP2 = N3.frac (362618272584382125070401237336310908839361) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_795c1c573e0b4cca
  have hBridge2 : q11EdgeS004G016082P00AtanP1 = N3.frac (602177940964613984481) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_55d713929acb4c71
  have hBridge3 : q11EdgeS004G016082P00AtanDown = N3.frac (-24539314191) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-24539314191 : Int) * (-24539314191 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (602177940964613984481 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS004G016082P00AtanDown * q11EdgeS004G016082P00AtanDown) = N3.frac (602177940964613984481) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G016082P00AtanDown ^ 2) = (q11EdgeS004G016082P00AtanDown * q11EdgeS004G016082P00AtanDown) := pow_two q11EdgeS004G016082P00AtanDown
  have hBridge10 : (q11EdgeS004G016082P00AtanDown ^ 2) = N3.frac (602177940964613984481) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (602177940964613984481 : Int) * (602177940964613984481 : Int) * (((1 * 2 ^ 152 : Nat) : Int) : Int) = (362618272584382125070401237336310908839361 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G016082P00AtanP1 * (q11EdgeS004G016082P00AtanDown ^ 2)) = N3.frac (362618272584382125070401237336310908839361) (((1 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (362618272584382125070401237336310908839361 : Int) * ((1 * 2 ^ 152 : Nat) : Int) = (362618272584382125070401237336310908839361 : Int) * ((1 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G016082P00AtanP1 * (q11EdgeS004G016082P00AtanDown ^ 2)) = q11EdgeS004G016082P00AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G016082P00AtanDown ^ 2) 1 q11EdgeS004G016082P00AtanP1 q11EdgeS004G016082P00AtanP2 q11EdgeS004G016082P00AtanP1_exact hBridge19
private theorem root158SharedFracBridge_c8c4c82fc9457e60 : q11EdgeS004G016082P00AtanP3 = N3.frac (218360724741008361010954779028264610468785606693302377375956641) (((1 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS004G016082P00AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G016082P00AtanP3_exact : (q11EdgeS004G016082P00AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS004G016082P00AtanP3 := by
  have hBridge1 : q11EdgeS004G016082P00AtanP3 = N3.frac (218360724741008361010954779028264610468785606693302377375956641) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_c8c4c82fc9457e60
  have hBridge2 : q11EdgeS004G016082P00AtanP2 = N3.frac (362618272584382125070401237336310908839361) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_795c1c573e0b4cca
  have hBridge3 : q11EdgeS004G016082P00AtanDown = N3.frac (-24539314191) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-24539314191 : Int) * (-24539314191 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (602177940964613984481 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS004G016082P00AtanDown * q11EdgeS004G016082P00AtanDown) = N3.frac (602177940964613984481) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G016082P00AtanDown ^ 2) = (q11EdgeS004G016082P00AtanDown * q11EdgeS004G016082P00AtanDown) := pow_two q11EdgeS004G016082P00AtanDown
  have hBridge10 : (q11EdgeS004G016082P00AtanDown ^ 2) = N3.frac (602177940964613984481) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (362618272584382125070401237336310908839361 : Int) * (602177940964613984481 : Int) * (((1 * 2 ^ 228 : Nat) : Int) : Int) = (218360724741008361010954779028264610468785606693302377375956641 : Int) * ((1 * 2 ^ 152 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G016082P00AtanP2 * (q11EdgeS004G016082P00AtanDown ^ 2)) = N3.frac (218360724741008361010954779028264610468785606693302377375956641) (((1 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (218360724741008361010954779028264610468785606693302377375956641 : Int) * ((1 * 2 ^ 228 : Nat) : Int) = (218360724741008361010954779028264610468785606693302377375956641 : Int) * ((1 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G016082P00AtanP2 * (q11EdgeS004G016082P00AtanDown ^ 2)) = q11EdgeS004G016082P00AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G016082P00AtanDown ^ 2) 2 q11EdgeS004G016082P00AtanP2 q11EdgeS004G016082P00AtanP3 q11EdgeS004G016082P00AtanP2_exact hBridge19
private theorem root158SharedFracBridge_d7b72aac6894c874 : q11EdgeS004G016082P00AtanP4 = N3.frac (131492011612081257102936018160907963595558974163321706755125524783470984804102888321) (((1 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS004G016082P00AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G016082P00AtanP4_exact : (q11EdgeS004G016082P00AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS004G016082P00AtanP4 := by
  have hBridge1 : q11EdgeS004G016082P00AtanP4 = N3.frac (131492011612081257102936018160907963595558974163321706755125524783470984804102888321) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_d7b72aac6894c874
  have hBridge2 : q11EdgeS004G016082P00AtanP3 = N3.frac (218360724741008361010954779028264610468785606693302377375956641) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_c8c4c82fc9457e60
  have hBridge3 : q11EdgeS004G016082P00AtanDown = N3.frac (-24539314191) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-24539314191 : Int) * (-24539314191 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (602177940964613984481 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS004G016082P00AtanDown * q11EdgeS004G016082P00AtanDown) = N3.frac (602177940964613984481) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G016082P00AtanDown ^ 2) = (q11EdgeS004G016082P00AtanDown * q11EdgeS004G016082P00AtanDown) := pow_two q11EdgeS004G016082P00AtanDown
  have hBridge10 : (q11EdgeS004G016082P00AtanDown ^ 2) = N3.frac (602177940964613984481) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (218360724741008361010954779028264610468785606693302377375956641 : Int) * (602177940964613984481 : Int) * (((1 * 2 ^ 304 : Nat) : Int) : Int) = (131492011612081257102936018160907963595558974163321706755125524783470984804102888321 : Int) * ((1 * 2 ^ 228 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G016082P00AtanP3 * (q11EdgeS004G016082P00AtanDown ^ 2)) = N3.frac (131492011612081257102936018160907963595558974163321706755125524783470984804102888321) (((1 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (131492011612081257102936018160907963595558974163321706755125524783470984804102888321 : Int) * ((1 * 2 ^ 304 : Nat) : Int) = (131492011612081257102936018160907963595558974163321706755125524783470984804102888321 : Int) * ((1 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G016082P00AtanP3 * (q11EdgeS004G016082P00AtanDown ^ 2)) = q11EdgeS004G016082P00AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G016082P00AtanDown ^ 2) 3 q11EdgeS004G016082P00AtanP3 q11EdgeS004G016082P00AtanP4 q11EdgeS004G016082P00AtanP3_exact hBridge19
private theorem root158SharedFracBridge_4c0e4ef766a92c95 : q11EdgeS004G016082P00AtanP5 = N3.frac (79181588805858203763408000899140641289370704766818126195184257754828589509796042258328529080000370146401) (((1 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS004G016082P00AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G016082P00AtanP5_exact : (q11EdgeS004G016082P00AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS004G016082P00AtanP5 := by
  have hBridge1 : q11EdgeS004G016082P00AtanP5 = N3.frac (79181588805858203763408000899140641289370704766818126195184257754828589509796042258328529080000370146401) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_4c0e4ef766a92c95
  have hBridge2 : q11EdgeS004G016082P00AtanP4 = N3.frac (131492011612081257102936018160907963595558974163321706755125524783470984804102888321) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_d7b72aac6894c874
  have hBridge3 : q11EdgeS004G016082P00AtanDown = N3.frac (-24539314191) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-24539314191 : Int) * (-24539314191 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (602177940964613984481 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS004G016082P00AtanDown * q11EdgeS004G016082P00AtanDown) = N3.frac (602177940964613984481) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G016082P00AtanDown ^ 2) = (q11EdgeS004G016082P00AtanDown * q11EdgeS004G016082P00AtanDown) := pow_two q11EdgeS004G016082P00AtanDown
  have hBridge10 : (q11EdgeS004G016082P00AtanDown ^ 2) = N3.frac (602177940964613984481) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (131492011612081257102936018160907963595558974163321706755125524783470984804102888321 : Int) * (602177940964613984481 : Int) * (((1 * 2 ^ 380 : Nat) : Int) : Int) = (79181588805858203763408000899140641289370704766818126195184257754828589509796042258328529080000370146401 : Int) * ((1 * 2 ^ 304 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G016082P00AtanP4 * (q11EdgeS004G016082P00AtanDown ^ 2)) = N3.frac (79181588805858203763408000899140641289370704766818126195184257754828589509796042258328529080000370146401) (((1 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (79181588805858203763408000899140641289370704766818126195184257754828589509796042258328529080000370146401 : Int) * ((1 * 2 ^ 380 : Nat) : Int) = (79181588805858203763408000899140641289370704766818126195184257754828589509796042258328529080000370146401 : Int) * ((1 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G016082P00AtanP4 * (q11EdgeS004G016082P00AtanDown ^ 2)) = q11EdgeS004G016082P00AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G016082P00AtanDown ^ 2) 4 q11EdgeS004G016082P00AtanP4 q11EdgeS004G016082P00AtanP5 q11EdgeS004G016082P00AtanP4_exact hBridge19
private theorem root158SharedFracBridge_68e79ea734f98c1e : q11EdgeS004G016082P00AtanP6 = N3.frac (47681406109418420949904306047885240316907079495772140425071626960622672270966319491490740389075254036972286849814709912002881) (((1 * 2 ^ 456 : Nat) : Int)) := by simp only [q11EdgeS004G016082P00AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G016082P00AtanP6_exact : (q11EdgeS004G016082P00AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS004G016082P00AtanP6 := by
  have hBridge1 : q11EdgeS004G016082P00AtanP6 = N3.frac (47681406109418420949904306047885240316907079495772140425071626960622672270966319491490740389075254036972286849814709912002881) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_68e79ea734f98c1e
  have hBridge2 : q11EdgeS004G016082P00AtanP5 = N3.frac (79181588805858203763408000899140641289370704766818126195184257754828589509796042258328529080000370146401) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_4c0e4ef766a92c95
  have hBridge3 : q11EdgeS004G016082P00AtanDown = N3.frac (-24539314191) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-24539314191 : Int) * (-24539314191 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (602177940964613984481 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS004G016082P00AtanDown * q11EdgeS004G016082P00AtanDown) = N3.frac (602177940964613984481) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G016082P00AtanDown ^ 2) = (q11EdgeS004G016082P00AtanDown * q11EdgeS004G016082P00AtanDown) := pow_two q11EdgeS004G016082P00AtanDown
  have hBridge10 : (q11EdgeS004G016082P00AtanDown ^ 2) = N3.frac (602177940964613984481) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (79181588805858203763408000899140641289370704766818126195184257754828589509796042258328529080000370146401 : Int) * (602177940964613984481 : Int) * (((1 * 2 ^ 456 : Nat) : Int) : Int) = (47681406109418420949904306047885240316907079495772140425071626960622672270966319491490740389075254036972286849814709912002881 : Int) * ((1 * 2 ^ 380 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G016082P00AtanP5 * (q11EdgeS004G016082P00AtanDown ^ 2)) = N3.frac (47681406109418420949904306047885240316907079495772140425071626960622672270966319491490740389075254036972286849814709912002881) (((1 * 2 ^ 456 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (47681406109418420949904306047885240316907079495772140425071626960622672270966319491490740389075254036972286849814709912002881 : Int) * ((1 * 2 ^ 456 : Nat) : Int) = (47681406109418420949904306047885240316907079495772140425071626960622672270966319491490740389075254036972286849814709912002881 : Int) * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G016082P00AtanP5 * (q11EdgeS004G016082P00AtanDown ^ 2)) = q11EdgeS004G016082P00AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G016082P00AtanDown ^ 2) 5 q11EdgeS004G016082P00AtanP5 q11EdgeS004G016082P00AtanP6 q11EdgeS004G016082P00AtanP5_exact hBridge19
def q11EdgeS004G016082P00AtanSeries : QI := ⟨((-3256092321711801036399625425533953905742523168538423232706508316150124886573140800873520715286927837874054801164502907929672891690070226360195288658553 : Rat) / (715 * 2 ^ 494)), ((-3256092321678412188785243808811259840465443864532043310485815755406540000514391457774067547055391471744161759967739210492459739500198625317184701730183 : Rat) / (715 * 2 ^ 494))⟩
def q11EdgeS004G016082P00AtanShifted : QI := ⟨((1306482251605860676265591323649199826306911104919317255711270930562117558673850449589803753173737454839629440974199688848719932353587160421193572572281370484442886359 : Rat) / (68187713623046875 * 2 ^ 494)), ((261296450321808976982300537210237833899060995009792439722945768956236878634332124312270789449067956812513778328878236528115019459534822263134983091390012106828107733 : Rat) / (13637542724609375 * 2 ^ 494))⟩
def q11EdgeS004G016082P00AtanPositive : QI := ⟨((834358636099991862065896269955958144203615117203603761235174785571953016735594096178955249204625892863041149334217796598957728063328880634242625789654704205162393643 : Rat) / (13637542724609375 * 2 ^ 494)), ((4171793180503143518992830604474560802061452596923461513990349402016374530463782974945483790042045328056785969713861701469294401008792336373274513259588235481712725801 : Rat) / (68187713623046875 * 2 ^ 494))⟩
def q11EdgeS004G016082P00AtanValue : QI := ⟨((1315220622315 : Rat) / 1099511627776), ((1315220622317 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_76812d7634a87f09 : q11EdgeS004G016082P00AtanSeries.lo = N3.frac (-3256092321711801036399625425533953905742523168538423232706508316150124886573140800873520715286927837874054801164502907929672891690070226360195288658553) (((715 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS004G016082P00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_e3089ed7da9c8830 : q11EdgeS004G016082P00AtanSeries.hi = N3.frac (-3256092321678412188785243808811259840465443864532043310485815755406540000514391457774067547055391471744161759967739210492459739500198625317184701730183) (((715 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS004G016082P00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G016082P00AtanSeries_exact : atser q11EdgeS004G016082P00AtanRatio = q11EdgeS004G016082P00AtanSeries := by
  refine q11Atser082_exact q11EdgeS004G016082P00AtanRatio q11EdgeS004G016082P00AtanDown q11EdgeS004G016082P00AtanUp q11EdgeS004G016082P00AtanH0 q11EdgeS004G016082P00AtanP6 q11EdgeS004G016082P00AtanSeries
    q11EdgeS004G016082P00AtanDown_exact q11EdgeS004G016082P00AtanUp_exact q11EdgeS004G016082P00AtanH0_exact q11EdgeS004G016082P00AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G016082P00AtanDown = N3.frac (-24539314191) (274877906944) := rfl
  have hBridge5 : q11EdgeS004G016082P00AtanUp = N3.frac (-98157256763) (1099511627776) := rfl
  have hBridge6 : q11EdgeS004G016082P00AtanH0 = N3.frac (135086287453250099613335858008780347401885573335748212102692512797528773502440577538432389298056466711399949496390171) (((55 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_8fbdf25caa40a173
  have hBridge7 : q11EdgeS004G016082P00AtanP6 = N3.frac (47681406109418420949904306047885240316907079495772140425071626960622672270966319491490740389075254036972286849814709912002881) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_68e79ea734f98c1e
  have hInt8 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-24539314191 : Int) * 1 < (0 : Int) * 274877906944 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 24539314190 rfl
  have hBridge11 : q11EdgeS004G016082P00AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((55 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt14 : (((55 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt15 : (-24539314191 : Int) * (135086287453250099613335858008780347401885573335748212102692512797528773502440577538432389298056466711399949496390171 : Int) * (((55 * 2 ^ 418 : Nat) : Int) : Int) = (-3314924850711045418513696233284024581601000629916097308854480328601846941339264837523089778595833582290375882153450626493216661 : Int) * 274877906944 * ((55 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS004G016082P00AtanDown * q11EdgeS004G016082P00AtanH0) = N3.frac (-3314924850711045418513696233284024581601000629916097308854480328601846941339264837523089778595833582290375882153450626493216661) (((55 * 2 ^ 418 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS004G016082P00AtanDown) = N3.frac (24539314191) (274877906944) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-24539314191) (274877906944))
  have hInt18 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (24539314191 : Int) * (47681406109418420949904306047885240316907079495772140425071626960622672270966319491490740389075254036972286849814709912002881 : Int) * (((1 * 2 ^ 494 : Nat) : Int) : Int) = (1170069005587685555972798437492877403248123233098966410035404947666266139855266001180578629374731242756404077367380796664160658956184271 : Int) * 274877906944 * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS004G016082P00AtanDown) * q11EdgeS004G016082P00AtanP6) = N3.frac (1170069005587685555972798437492877403248123233098966410035404947666266139855266001180578629374731242756404077367380796664160658956184271) (((1 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1170069005587685555972798437492877403248123233098966410035404947666266139855266001180578629374731242756404077367380796664160658956184271 : Int) * 1 * (((13 * 2 ^ 494 : Nat) : Int) : Int) = (1170069005587685555972798437492877403248123233098966410035404947666266139855266001180578629374731242756404077367380796664160658956184271 : Int) * ((1 * 2 ^ 494 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS004G016082P00AtanDown) * q11EdgeS004G016082P00AtanP6) / (13 : Rat)) = N3.frac (1170069005587685555972798437492877403248123233098966410035404947666266139855266001180578629374731242756404077367380796664160658956184271) (((13 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((55 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt31 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((715 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt33 : ((-3314924850711045418513696233284024581601000629916097308854480328601846941339264837523089778595833582290375882153450626493216661 : Int) * ((13 * 2 ^ 494 : Nat) : Int) - (1170069005587685555972798437492877403248123233098966410035404947666266139855266001180578629374731242756404077367380796664160658956184271 : Int) * ((55 * 2 ^ 418 : Nat) : Int)) * (((715 * 2 ^ 494 : Nat) : Int) : Int) = (-3256092321711801036399625425533953905742523168538423232706508316150124886573140800873520715286927837874054801164502907929672891690070226360195288658553 : Int) * ((55 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS004G016082P00AtanDown * q11EdgeS004G016082P00AtanH0) - (((-q11EdgeS004G016082P00AtanDown) * q11EdgeS004G016082P00AtanP6) / (13 : Rat))) = N3.frac (-3256092321711801036399625425533953905742523168538423232706508316150124886573140800873520715286927837874054801164502907929672891690070226360195288658553) (((715 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((55 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt36 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((715 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt38 : ((-3314924850711045418513696233284024581601000629916097308854480328601846941339264837523089778595833582290375882153450626493216661 : Int) * ((13 * 2 ^ 494 : Nat) : Int) + (1170069005587685555972798437492877403248123233098966410035404947666266139855266001180578629374731242756404077367380796664160658956184271 : Int) * ((55 * 2 ^ 418 : Nat) : Int)) * (((715 * 2 ^ 494 : Nat) : Int) : Int) = (-3256092321711672328809010780122796897914398952024065939150867429845020992028897511598136636026797974224823580727799703481162479802437168687710108388743 : Int) * ((55 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS004G016082P00AtanDown * q11EdgeS004G016082P00AtanH0) + (((-q11EdgeS004G016082P00AtanDown) * q11EdgeS004G016082P00AtanP6) / (13 : Rat))) = N3.frac (-3256092321711672328809010780122796897914398952024065939150867429845020992028897511598136636026797974224823580727799703481162479802437168687710108388743) (((715 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-98157256763 : Int) * 274877906944 - (-24539314191 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge44 : (q11EdgeS004G016082P00AtanUp - q11EdgeS004G016082P00AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((715 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((715 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt48 : ((-3256092321711672328809010780122796897914398952024065939150867429845020992028897511598136636026797974224823580727799703481162479802437168687710108388743 : Int) * 1099511627776 + (1 : Int) * ((715 * 2 ^ 494 : Nat) : Int)) * (((715 * 2 ^ 494 : Nat) : Int) : Int) = (-3256092321678412188785243808811259840465443864532043310485815755406540000514391457774067547055391471744161759967739210492459739500198625317184701730183 : Int) * ((715 * 2 ^ 494 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS004G016082P00AtanDown * q11EdgeS004G016082P00AtanH0) + (((-q11EdgeS004G016082P00AtanDown) * q11EdgeS004G016082P00AtanP6) / (13 : Rat))) + (q11EdgeS004G016082P00AtanUp - q11EdgeS004G016082P00AtanDown)) = N3.frac (-3256092321678412188785243808811259840465443864532043310485815755406540000514391457774067547055391471744161759967739210492459739500198625317184701730183) (((715 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS004G016082P00AtanSeries.lo = N3.frac (-3256092321711801036399625425533953905742523168538423232706508316150124886573140800873520715286927837874054801164502907929672891690070226360195288658553) (((715 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_76812d7634a87f09
  have hBridge53 : q11EdgeS004G016082P00AtanSeries.hi = N3.frac (-3256092321678412188785243808811259840465443864532043310485815755406540000514391457774067547055391471744161759967739210492459739500198625317184701730183) (((715 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_e3089ed7da9c8830
  have hInt54 : (((715 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt55 : (((715 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt56 : (-3256092321711801036399625425533953905742523168538423232706508316150124886573140800873520715286927837874054801164502907929672891690070226360195288658553 : Int) * ((715 * 2 ^ 494 : Nat) : Int) = (-3256092321711801036399625425533953905742523168538423232706508316150124886573140800873520715286927837874054801164502907929672891690070226360195288658553 : Int) * ((715 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS004G016082P00AtanDown * q11EdgeS004G016082P00AtanH0) - (((-q11EdgeS004G016082P00AtanDown) * q11EdgeS004G016082P00AtanP6) / (13 : Rat))) = q11EdgeS004G016082P00AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((715 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt59 : (((715 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt60 : (-3256092321678412188785243808811259840465443864532043310485815755406540000514391457774067547055391471744161759967739210492459739500198625317184701730183 : Int) * ((715 * 2 ^ 494 : Nat) : Int) = (-3256092321678412188785243808811259840465443864532043310485815755406540000514391457774067547055391471744161759967739210492459739500198625317184701730183 : Int) * ((715 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS004G016082P00AtanDown * q11EdgeS004G016082P00AtanH0) + (((-q11EdgeS004G016082P00AtanDown) * q11EdgeS004G016082P00AtanP6) / (13 : Rat))) + (q11EdgeS004G016082P00AtanUp - q11EdgeS004G016082P00AtanDown)) = q11EdgeS004G016082P00AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_a39cda7922e7158e : q11EdgeS004G016082P00AtanShifted.lo = N3.frac (1306482251605860676265591323649199826306911104919317255711270930562117558673850449589803753173737454839629440974199688848719932353587160421193572572281370484442886359) (((68187713623046875 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS004G016082P00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_09ea312e60f58953 : q11EdgeS004G016082P00AtanShifted.hi = N3.frac (261296450321808976982300537210237833899060995009792439722945768956236878634332124312270789449067956812513778328878236528115019459534822263134983091390012106828107733) (((13637542724609375 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS004G016082P00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G016082P00AtanShifted_exact : atanS q11EdgeS004G016082P00AtanReduced = q11EdgeS004G016082P00AtanShifted := by
  refine q11AtanS082_exact q11EdgeS004G016082P00AtanReduced q11EdgeS004G016082P00AtanRatio q11EdgeS004G016082P00AtanIndex q11EdgeS004G016082P00AtanSeries q11EdgeS004G016082P00AtanShifted
    q11EdgeS004G016082P00AtanIndex_exact q11EdgeS004G016082P00AtanRatio_exact q11EdgeS004G016082P00AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 2).lo = N3.frac (463647609000806116214) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 2).hi = N3.frac (463647609000806116215) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS004G016082P00AtanSeries.lo = N3.frac (-3256092321711801036399625425533953905742523168538423232706508316150124886573140800873520715286927837874054801164502907929672891690070226360195288658553) (((715 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_76812d7634a87f09
  have hBridge9 : q11EdgeS004G016082P00AtanSeries.hi = N3.frac (-3256092321678412188785243808811259840465443864532043310485815755406540000514391457774067547055391471744161759967739210492459739500198625317184701730183) (((715 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_e3089ed7da9c8830
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((715 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt12 : (((68187713623046875 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 68187713623046875 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt13 : ((463647609000806116214 : Int) * ((715 * 2 ^ 494 : Nat) : Int) + (-3256092321711801036399625425533953905742523168538423232706508316150124886573140800873520715286927837874054801164502907929672891690070226360195288658553 : Int) * 1000000000000000000000) * (((68187713623046875 * 2 ^ 494 : Nat) : Int) : Int) = (1306482251605860676265591323649199826306911104919317255711270930562117558673850449589803753173737454839629440974199688848719932353587160421193572572281370484442886359 : Int) * 1000000000000000000000 * ((715 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 2).lo + q11EdgeS004G016082P00AtanSeries.lo) = N3.frac (1306482251605860676265591323649199826306911104919317255711270930562117558673850449589803753173737454839629440974199688848719932353587160421193572572281370484442886359) (((68187713623046875 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((715 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt17 : (((13637542724609375 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13637542724609375 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt18 : ((463647609000806116215 : Int) * ((715 * 2 ^ 494 : Nat) : Int) + (-3256092321678412188785243808811259840465443864532043310485815755406540000514391457774067547055391471744161759967739210492459739500198625317184701730183 : Int) * 1000000000000000000000) * (((13637542724609375 * 2 ^ 494 : Nat) : Int) : Int) = (261296450321808976982300537210237833899060995009792439722945768956236878634332124312270789449067956812513778328878236528115019459534822263134983091390012106828107733 : Int) * 1000000000000000000000 * ((715 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 2).hi + q11EdgeS004G016082P00AtanSeries.hi) = N3.frac (261296450321808976982300537210237833899060995009792439722945768956236878634332124312270789449067956812513778328878236528115019459534822263134983091390012106828107733) (((13637542724609375 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS004G016082P00AtanShifted.lo = N3.frac (1306482251605860676265591323649199826306911104919317255711270930562117558673850449589803753173737454839629440974199688848719932353587160421193572572281370484442886359) (((68187713623046875 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_a39cda7922e7158e
  have hBridge21 : q11EdgeS004G016082P00AtanShifted.hi = N3.frac (261296450321808976982300537210237833899060995009792439722945768956236878634332124312270789449067956812513778328878236528115019459534822263134983091390012106828107733) (((13637542724609375 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_09ea312e60f58953
  have hInt22 : (((68187713623046875 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 68187713623046875 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt23 : (((68187713623046875 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 68187713623046875 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt24 : (1306482251605860676265591323649199826306911104919317255711270930562117558673850449589803753173737454839629440974199688848719932353587160421193572572281370484442886359 : Int) * ((68187713623046875 * 2 ^ 494 : Nat) : Int) = (1306482251605860676265591323649199826306911104919317255711270930562117558673850449589803753173737454839629440974199688848719932353587160421193572572281370484442886359 : Int) * ((68187713623046875 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 2).lo + q11EdgeS004G016082P00AtanSeries.lo) = q11EdgeS004G016082P00AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((13637542724609375 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13637542724609375 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt27 : (((13637542724609375 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13637542724609375 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt28 : (261296450321808976982300537210237833899060995009792439722945768956236878634332124312270789449067956812513778328878236528115019459534822263134983091390012106828107733 : Int) * ((13637542724609375 * 2 ^ 494 : Nat) : Int) = (261296450321808976982300537210237833899060995009792439722945768956236878634332124312270789449067956812513778328878236528115019459534822263134983091390012106828107733 : Int) * ((13637542724609375 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 2).hi + q11EdgeS004G016082P00AtanSeries.hi) = q11EdgeS004G016082P00AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS004G016082P00AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_16802c3ff90c443a : q11EdgeS004G016082P00AtanPositive.lo = N3.frac (834358636099991862065896269955958144203615117203603761235174785571953016735594096178955249204625892863041149334217796598957728063328880634242625789654704205162393643) (((13637542724609375 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS004G016082P00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_45c0c7a9fbbe1c01 : q11EdgeS004G016082P00AtanPositive.hi = N3.frac (4171793180503143518992830604474560802061452596923461513990349402016374530463782974945483790042045328056785969713861701469294401008792336373274513259588235481712725801) (((68187713623046875 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS004G016082P00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G016082P00AtanPositive_exact : atanP q11EdgeS004G016082P00AtanMagnitude = q11EdgeS004G016082P00AtanPositive := by
  refine q11AtanP082_exact q11EdgeS004G016082P00AtanMagnitude q11EdgeS004G016082P00AtanReduced q11EdgeS004G016082P00AtanShifted q11EdgeS004G016082P00AtanPositive
    q11EdgeS004G016082P00AtanReduced_exact q11EdgeS004G016082P00AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G016082P00AtanMagnitude = N3.frac (6688968063944919) (2629944238281250) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (2629944238281250 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2629944238281249 rfl
  have hInt7 : (1 : Int) * 2629944238281250 < (6688968063944919 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4059023825663668 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS004G016082P00AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS004G016082P00AtanShifted.lo = N3.frac (1306482251605860676265591323649199826306911104919317255711270930562117558673850449589803753173737454839629440974199688848719932353587160421193572572281370484442886359) (((68187713623046875 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_a39cda7922e7158e
  have hBridge24 : q11EdgeS004G016082P00AtanShifted.hi = N3.frac (261296450321808976982300537210237833899060995009792439722945768956236878634332124312270789449067956812513778328878236528115019459534822263134983091390012106828107733) (((13637542724609375 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_09ea312e60f58953
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((13637542724609375 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13637542724609375 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt32 : (((13637542724609375 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13637542724609375 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt33 : ((157079632679489661923 : Int) * ((13637542724609375 * 2 ^ 494 : Nat) : Int) - (261296450321808976982300537210237833899060995009792439722945768956236878634332124312270789449067956812513778328878236528115019459534822263134983091390012106828107733 : Int) * 100000000000000000000) * (((13637542724609375 * 2 ^ 494 : Nat) : Int) : Int) = (834358636099991862065896269955958144203615117203603761235174785571953016735594096178955249204625892863041149334217796598957728063328880634242625789654704205162393643 : Int) * 100000000000000000000 * ((13637542724609375 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G016082P00AtanShifted.hi) = N3.frac (834358636099991862065896269955958144203615117203603761235174785571953016735594096178955249204625892863041149334217796598957728063328880634242625789654704205162393643) (((13637542724609375 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((68187713623046875 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 68187713623046875 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt42 : (((68187713623046875 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 68187713623046875 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt43 : ((314159265358979323847 : Int) * ((68187713623046875 * 2 ^ 494 : Nat) : Int) - (1306482251605860676265591323649199826306911104919317255711270930562117558673850449589803753173737454839629440974199688848719932353587160421193572572281370484442886359 : Int) * 200000000000000000000) * (((68187713623046875 * 2 ^ 494 : Nat) : Int) : Int) = (4171793180503143518992830604474560802061452596923461513990349402016374530463782974945483790042045328056785969713861701469294401008792336373274513259588235481712725801 : Int) * 200000000000000000000 * ((68187713623046875 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G016082P00AtanShifted.lo) = N3.frac (4171793180503143518992830604474560802061452596923461513990349402016374530463782974945483790042045328056785969713861701469294401008792336373274513259588235481712725801) (((68187713623046875 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS004G016082P00AtanPositive.lo = N3.frac (834358636099991862065896269955958144203615117203603761235174785571953016735594096178955249204625892863041149334217796598957728063328880634242625789654704205162393643) (((13637542724609375 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_16802c3ff90c443a
  have hBridge46 : q11EdgeS004G016082P00AtanPositive.hi = N3.frac (4171793180503143518992830604474560802061452596923461513990349402016374530463782974945483790042045328056785969713861701469294401008792336373274513259588235481712725801) (((68187713623046875 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_45c0c7a9fbbe1c01
  have hInt47 : (((13637542724609375 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13637542724609375 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt48 : (((13637542724609375 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13637542724609375 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt49 : (834358636099991862065896269955958144203615117203603761235174785571953016735594096178955249204625892863041149334217796598957728063328880634242625789654704205162393643 : Int) * ((13637542724609375 * 2 ^ 494 : Nat) : Int) = (834358636099991862065896269955958144203615117203603761235174785571953016735594096178955249204625892863041149334217796598957728063328880634242625789654704205162393643 : Int) * ((13637542724609375 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G016082P00AtanShifted.hi) = q11EdgeS004G016082P00AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((68187713623046875 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 68187713623046875 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt52 : (((68187713623046875 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 68187713623046875 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt53 : (4171793180503143518992830604474560802061452596923461513990349402016374530463782974945483790042045328056785969713861701469294401008792336373274513259588235481712725801 : Int) * ((68187713623046875 * 2 ^ 494 : Nat) : Int) = (4171793180503143518992830604474560802061452596923461513990349402016374530463782974945483790042045328056785969713861701469294401008792336373274513259588235481712725801 : Int) * ((68187713623046875 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G016082P00AtanShifted.lo) = q11EdgeS004G016082P00AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS004G016082P00AtanValue_exact : atanI q11EdgeS004G016082P00AtanArgument = q11EdgeS004G016082P00AtanValue := by
  refine q11AtanI082_exact q11EdgeS004G016082P00AtanArgument q11EdgeS004G016082P00AtanMagnitude q11EdgeS004G016082P00AtanPositive q11EdgeS004G016082P00AtanValue
    q11EdgeS004G016082P00AtanMagnitude_exact q11EdgeS004G016082P00AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G016082P00AtanArgument = N3.frac (6688968063944919) (2629944238281250) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (2629944238281250 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2629944238281249 rfl
  have hInt7 : (0 : Int) * 2629944238281250 ≤ (6688968063944919 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6688968063944919 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS004G016082P00AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G016082P00AtanPositive.lo = N3.frac (834358636099991862065896269955958144203615117203603761235174785571953016735594096178955249204625892863041149334217796598957728063328880634242625789654704205162393643) (((13637542724609375 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_16802c3ff90c443a
  have hBridge10 : q11EdgeS004G016082P00AtanPositive.hi = N3.frac (4171793180503143518992830604474560802061452596923461513990349402016374530463782974945483790042045328056785969713861701469294401008792336373274513259588235481712725801) (((68187713623046875 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_45c0c7a9fbbe1c01
  have hInt11 : 0 < ((13637542724609375 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 13637542724609375 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt12 : (1315220622315 : Int) * ((13637542724609375 * 2 ^ 494 : Nat) : Int) ≤ (834358636099991862065896269955958144203615117203603761235174785571953016735594096178955249204625892863041149334217796598957728063328880634242625789654704205162393643 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 344319621394688556522732688857565462431110118715874707514041061869261206980563536096449970937558195325383988403015174850907849503053861025188273593895696835404627968 rfl
  have hInt13 : (834358636099991862065896269955958144203615117203603761235174785571953016735594096178955249204625892863041149334217796598957728063328880634242625789654704205162393643 : Int) * 1099511627776 < ((1315220622315 : Int)+1) * ((13637542724609375 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 353196070316540957676592942174345134009592278785829784006051821297032790911977844649180923965690791980639841519424117452293807562787115222935937606104303164595372031 rfl
  have hBridge14 : (rdn q11EdgeS004G016082P00AtanPositive.lo) = N3.frac (1315220622315) 1099511627776 := root129_rdn_cert (1315220622315 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((68187713623046875 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 68187713623046875 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt16 : ((1315220622317 : Int)-1) * ((68187713623046875 * 2 ^ 494 : Nat) : Int) < (4171793180503143518992830604474560802061452596923461513990349402016374530463782974945483790042045328056785969713861701469294401008792336373274513259588235481712725801 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1735094099034875433060097131195172054652653893073935085532814478082382601851878385515449657465434892344976154711295908451221418978693006690870737997558625871463448575 rfl
  have hInt17 : (4171793180503143518992830604474560802061452596923461513990349402016374530463782974945483790042045328056785969713861701469294401008792336373274513259588235481712725801 : Int) * 1099511627776 ≤ (1315220622317 : Int) * ((68187713623046875 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1752484359521272137936531023964380927550858094434587372067649937749087387610828518212704817050810044185142994900900553064786866350511874549750318002441374128536551424 rfl
  have hBridge18 : (rup q11EdgeS004G016082P00AtanPositive.hi) = N3.frac (1315220622317) 1099511627776 := root129_rup_cert (1315220622317 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS004G016082P00AtanValue.lo = N3.frac (1315220622315) (1099511627776) := rfl
  have hBridge20 : q11EdgeS004G016082P00AtanValue.hi = N3.frac (1315220622317) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1315220622315 : Int) * 1099511627776 = (1315220622315 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS004G016082P00AtanPositive.lo) = q11EdgeS004G016082P00AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1315220622317 : Int) * 1099511627776 = (1315220622317 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS004G016082P00AtanPositive.hi) = q11EdgeS004G016082P00AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS004G016082P00 : EV := ⟨⟨((334451579279 : Rat) / 1099511627776), ((334451579283 : Rat) / 1099511627776)⟩, ⟨((1524180730789 : Rat) / 2199023255552), ((1524180730791 : Rat) / 2199023255552)⟩, ⟨((1315220622315 : Rat) / 1099511627776), ((1315220622317 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS004G016082P00AtU_exact : edge q11EdgeS004G016082P00U q11EdgeS004G016082Y = q11EdgeS004G016082P00 := by
  refine q11Edge082_exact q11EdgeS004G016082P00U q11EdgeS004G016082Y q11EdgeS004G016082P00LogArgument q11EdgeS004G016082P00AtanArgument q11EdgeS004G016082P00LogValue q11EdgeS004G016082P00AtanValue q11EdgeS004G016082P00
    q11EdgeS004G016082P00LogArgument_exact q11EdgeS004G016082P00AtanArgument_exact q11EdgeS004G016082P00LogValue_exact q11EdgeS004G016082P00AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G016082P00U = N3.frac (20066904191834757) (10781442732152500) := rfl
  have hBridge5 : q11EdgeS004G016082Y = N3.frac (6311866171875) (8625154185722) := rfl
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
  have hInt17 : 0 < (10781442732152500 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10781442732152499 rfl
  have hInt18 : (0 : Int) * 10781442732152500 ≤ (20066904191834757 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 20066904191834757 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS004G016082P00U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (8625154185722 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8625154185721 rfl
  have hInt22 : (0 : Int) * 8625154185722 ≤ (6311866171875 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6311866171875 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS004G016082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS004G016082P00LogValue.lo = N3.frac (1524180730789) (1099511627776) := rfl
  have hBridge25 : q11EdgeS004G016082P00LogValue.hi = N3.frac (1524180730791) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1524180730789 : Int) * (2199023255552 : Int) = (1524180730789 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G016082P00LogValue.lo) = N3.frac (1524180730789) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1524180730791 : Int) * (2199023255552 : Int) = (1524180730791 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G016082P00LogValue.hi) = N3.frac (1524180730791) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS004G016082P00AtanValue.lo = N3.frac (1315220622315) (1099511627776) := rfl
  have hBridge37 : q11EdgeS004G016082P00AtanValue.hi = N3.frac (1315220622317) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1524180730789 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-674842524763 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G016082P00LogValue.lo) - (1 : Rat)) = N3.frac (-674842524763) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (10781442732152500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (23708643296405440094535680000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (20066904191834757 : Int) * (-674842524763 : Int) * (23708643296405440094535680000 : Int) = (-13542000288994995503176587591 : Int) * 10781442732152500 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS004G016082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G016082P00LogValue.lo) - (1 : Rat))) = N3.frac (-13542000288994995503176587591) (23708643296405440094535680000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (8625154185722 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (9483457318562176037814272 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (6311866171875 : Int) * (1315220622315 : Int) * (9483457318562176037814272 : Int) = (8301496554542434250390625 : Int) * 8625154185722 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS004G016082Y * q11EdgeS004G016082P00AtanValue.lo) = N3.frac (8301496554542434250390625) (9483457318562176037814272) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (23708643296405440094535680000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (9483457318562176037814272 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (23708643296405440094535680000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-13542000288994995503176587591 : Int) * 9483457318562176037814272 + (8301496554542434250390625 : Int) * 23708643296405440094535680000) * (23708643296405440094535680000 : Int) = (7211741097361090122799974909 : Int) * 23708643296405440094535680000 * 9483457318562176037814272 := rfl
  have hBridge57 : ((q11EdgeS004G016082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G016082P00LogValue.lo) - (1 : Rat))) + (q11EdgeS004G016082Y * q11EdgeS004G016082P00AtanValue.lo)) = N3.frac (7211741097361090122799974909) (23708643296405440094535680000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1524180730791 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-674842524761 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G016082P00LogValue.hi) - (1 : Rat)) = N3.frac (-674842524761) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (10781442732152500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (23708643296405440094535680000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (20066904191834757 : Int) * (-674842524761 : Int) * (23708643296405440094535680000 : Int) = (-13542000288954861694792918077 : Int) * 10781442732152500 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS004G016082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G016082P00LogValue.hi) - (1 : Rat))) = N3.frac (-13542000288954861694792918077) (23708643296405440094535680000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (8625154185722 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (9483457318562176037814272 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (6311866171875 : Int) * (1315220622317 : Int) * (9483457318562176037814272 : Int) = (8301496554555057982734375 : Int) * 8625154185722 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS004G016082Y * q11EdgeS004G016082P00AtanValue.hi) = N3.frac (8301496554555057982734375) (9483457318562176037814272) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (23708643296405440094535680000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (9483457318562176037814272 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (23708643296405440094535680000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-13542000288954861694792918077 : Int) * 9483457318562176037814272 + (8301496554555057982734375 : Int) * 23708643296405440094535680000) * (23708643296405440094535680000 : Int) = (7211741097432783262043019423 : Int) * 23708643296405440094535680000 * 9483457318562176037814272 := rfl
  have hBridge77 : ((q11EdgeS004G016082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G016082P00LogValue.hi) - (1 : Rat))) + (q11EdgeS004G016082Y * q11EdgeS004G016082P00AtanValue.hi)) = N3.frac (7211741097432783262043019423) (23708643296405440094535680000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (23708643296405440094535680000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (334451579279 : Int) * 23708643296405440094535680000 ≤ (7211741097361090122799974909 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 13292755461150908832372752384 rfl
  have hInt80 : (7211741097361090122799974909 : Int) * 1099511627776 < ((334451579279 : Int)+1) * 23708643296405440094535680000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10415887835254531262162927615 rfl
  have hBridge81 : (rdn ((q11EdgeS004G016082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G016082P00LogValue.lo) - (1 : Rat))) + (q11EdgeS004G016082Y * q11EdgeS004G016082P00AtanValue.lo))) = N3.frac (334451579279) 1099511627776 := root129_rdn_cert (334451579279 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (23708643296405440094535680000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((334451579283 : Int)-1) * 23708643296405440094535680000 < (7211741097432783262043019423 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 20994265801425886622932533247 rfl
  have hInt84 : (7211741097432783262043019423 : Int) * 1099511627776 ≤ (334451579283 : Int) * 23708643296405440094535680000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2714377494979553471603146752 rfl
  have hBridge85 : (rup ((q11EdgeS004G016082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G016082P00LogValue.hi) - (1 : Rat))) + (q11EdgeS004G016082Y * q11EdgeS004G016082P00AtanValue.hi))) = N3.frac (334451579283) 1099511627776 := root129_rup_cert (334451579283 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS004G016082P00.g.lo = N3.frac (334451579279) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (334451579279 : Int) * 1099511627776 = (334451579279 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS004G016082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G016082P00LogValue.lo) - (1 : Rat))) + (q11EdgeS004G016082Y * q11EdgeS004G016082P00AtanValue.lo))) = q11EdgeS004G016082P00.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS004G016082P00.g.hi = N3.frac (334451579283) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (334451579283 : Int) * 1099511627776 = (334451579283 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS004G016082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G016082P00LogValue.hi) - (1 : Rat))) + (q11EdgeS004G016082Y * q11EdgeS004G016082P00AtanValue.hi))) = q11EdgeS004G016082P00.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS004G016082P00.l.lo = N3.frac (1524180730789) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1524180730789 : Int) * 2199023255552 = (1524180730789 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G016082P00LogValue.lo) = q11EdgeS004G016082P00.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS004G016082P00.l.hi = N3.frac (1524180730791) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1524180730791 : Int) * 2199023255552 = (1524180730791 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G016082P00LogValue.hi) = q11EdgeS004G016082P00.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS004G016082P00.a.lo = N3.frac (1315220622315) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1315220622315 : Int) * 1099511627776 = (1315220622315 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS004G016082P00AtanValue.lo = q11EdgeS004G016082P00.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS004G016082P00.a.hi = N3.frac (1315220622317) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1315220622317 : Int) * 1099511627776 = (1315220622317 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS004G016082P00AtanValue.hi = q11EdgeS004G016082P00.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS004G016082P00_exact : edge (q11EdgeS004G016082X - pinnedEdge 0) q11EdgeS004G016082Y = q11EdgeS004G016082P00 := by
  rw [q11EdgeS004G016082P00U_exact]
  exact q11EdgeS004G016082P00AtU_exact

end Li2Lean.P0.Q11Data
end
